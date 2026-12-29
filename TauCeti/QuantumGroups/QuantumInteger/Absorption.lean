/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Binomial
import Mathlib.Tactic.LinearCombination

/-!
# The shifted absorption identity for quantum binomial coefficients

* `TauCeti.quantumInteger_add_add_one_mul_quantumBinomial`: for every integer `r`,
  `[n + r + 1] [n choose k] = [k + r + 1] [n + 1 choose k + 1] - [n choose k + 1] [r]`.
* `TauCeti.quantumBinomial_succ_succ_mul`: the case `r = 0`, which is the absorption identity
  `[n + 1 choose k + 1] [k + 1] = [n choose k] [n + 1]`.
* `TauCeti.quantumBinomial_succ_mul_quantumInteger_sub`:
  `[n + 1 choose k] [n + 1 - k] = [n choose k] [n + 1]`.

For `r = -(k + 1)` it is `[n - k] [n choose k] = [n choose k + 1] [k + 1]`
(`TauCeti.quantumBinomial_succ_right_eq`).
-/

public section

namespace TauCeti

/-- **The shifted absorption identity**: for every integer `r`,
`[n + r + 1] [n choose k] = [k + r + 1] [n + 1 choose k + 1] - [n choose k + 1] [r]`. -/
theorem quantumInteger_add_add_one_mul_quantumBinomial {K : Type*} [Field K] (q : K) (n k : ℕ)
    (r : ℤ) :
    quantumInteger q (n + r + 1) * quantumBinomial q n k =
      quantumInteger q (k + r + 1) * quantumBinomial q (n + 1) (k + 1) -
        quantumBinomial q n (k + 1) * quantumInteger q r := by
  -- Expand `[n + r + 1]` and `[r]` around `[k + r + 1]`.
  have hn := quantumInteger_add q ((n : ℤ) - k) (k + r + 1)
  have hr := quantumInteger_add q (-((k : ℤ) + 1)) (k + r + 1)
  rw [show (n : ℤ) - k + (k + r + 1) = n + r + 1 by ring] at hn
  rw [show -((k : ℤ) + 1) + (k + r + 1) = r by ring, quantumInteger_neg] at hr
  rw [quantumBinomial_succ_succ_zpow, hn, hr]
  linear_combination -q ^ (-((k : ℤ) + r + 1)) * quantumBinomial_succ_right_eq q n k

/-- **The absorption identity** `[n + 1 choose k + 1] [k + 1] = [n choose k] [n + 1]`, for every
parameter `q`. -/
theorem quantumBinomial_succ_succ_mul {K : Type*} [Field K] (q : K) (n k : ℕ) :
    quantumBinomial q (n + 1) (k + 1) * quantumInteger q (k + 1) =
      quantumBinomial q n k * quantumInteger q (n + 1) := by
  simpa [mul_comm] using (quantumInteger_add_add_one_mul_quantumBinomial q n k 0).symm

/-- `[n + 1 choose k] [n + 1 - k] = [n choose k] [n + 1]`, for every parameter `q`. -/
theorem quantumBinomial_succ_mul_quantumInteger_sub {K : Type*} [Field K] (q : K) (n k : ℕ) :
    quantumBinomial q (n + 1) k * quantumInteger q (n + 1 - k) =
      quantumBinomial q n k * quantumInteger q (n + 1) := by
  rw [← quantumBinomial_succ_succ_mul, quantumBinomial_succ_right_eq, Nat.cast_succ]

end TauCeti
