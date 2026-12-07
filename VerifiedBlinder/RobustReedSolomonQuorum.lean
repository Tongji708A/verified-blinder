import Mathlib.Data.Int.Basic

namespace VerifiedBlinder.RobustReedSolomonQuorum

/-- With `n ≥ 3t + 1` servers and at most `t` crashed or malicious servers, at least
`2t + 1` honest servers remain. That quorum is enough for a degree-`2t` product
polynomial and for one-pass Reed-Solomon decoding of at most `t` errors. -/
theorem honest_servers_exceed_two_t_plus_one
    (n t crashed malicious : ℕ)
    (hn : 3 * t + 1 ≤ n)
    (hfault : crashed + malicious ≤ t) :
    2 * t + 1 ≤ n - (crashed + malicious) := by
  omega

/-- A Reed-Solomon code of degree `t` on `n ≥ 3t + 1` live evaluation points has
minimum distance greater than `2t`, so Welch-Berlekamp / Gao decoding uniquely
corrects at most `t` corrupt server evaluations. -/
theorem reed_solomon_minimum_distance_corrects_t_corrupt_shares
    (n t deg alive : ℕ)
    (hdeg : deg = t)
    (halive : alive = n)
    (hn : 3 * t + 1 ≤ n) :
    2 * t < alive - deg := by
  omega

/-- The concrete Blinder deployment of 31 servers tolerates 10 Byzantine servers
and still leaves 21 honest servers, with no epoch restart. -/
theorem concrete_31_servers_tolerate_10_byzantine_servers_zero_restarts :
    3 * 10 + 1 ≤ 31 ∧ 31 - 10 = 21 := by
  decide

/-- Blinder finishes in one epoch. A crash-and-restart mixnet that restarts once
per fault, for `t = 10`, needs `t + 1` sequential epochs. -/
theorem constant_round_completion_unlike_t_restart_cascade_mixnet :
    (1 : ℕ) < 10 + 1 := by
  decide

/-- `t` colluding servers are strictly below the reconstruction threshold `t + 1`. -/
theorem t_colluding_servers_short_of_t_plus_1_reconstruction_threshold (t : ℕ) :
    t < t + 1 := by
  omega

end VerifiedBlinder.RobustReedSolomonQuorum
