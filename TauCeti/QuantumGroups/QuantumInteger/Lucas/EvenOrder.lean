/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Lucas

import Mathlib.Tactic

/-!
# The quantum Lucas theorem at a primitive root of unity of even order

If `q` is a primitive `2l`-th root of unity in a field, with `l > 0`, then `q²` is a primitive
`l`-th root of unity and `q ^ l = -1`. The power of `q` in the quantum Lucas theorem
`TauCeti.quantumBinomial_mul_add_mul_add` is then an explicit power of `-1`: for `n₀, k₀ < l`,

`[n₁ l + n₀ choose k₁ l + k₀]_q = (-1)^(k₁ n₀ + n₁ k₀ + (n₁ + 1) k₁ l) [n₀ choose k₀]_q (n₁ choose k₁)`.

In particular the middle entry of row `2l` is `[2l choose l]_q = 2 (-1)^l`.

## Main results

* `TauCeti.quantumBinomial_mul_add_mul_add_of_isPrimitiveRoot_two_mul`: the quantum Lucas theorem
  at a primitive `2l`-th root of unity, with an explicit sign.
* `TauCeti.quantumBinomial_two_mul_self_of_isPrimitiveRoot_two_mul`: the value `2 (-1)^l` of
  `[2l choose l]_q`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Chapter 34.
-/

public section

namespace TauCeti

variable {K : Type*} [Field K]

/-- **The quantum Lucas theorem at a primitive `2l`-th root of unity.** If `q` is a primitive
`2l`-th root of unity in a field, `n₀ < l` and `k₀ < l`, then `[n₁ l + n₀ choose k₁ l + k₀]_q`
equals `(-1)^(k₁ n₀ + n₁ k₀ + (n₁ + 1) k₁ l) [n₀ choose k₀]_q (n₁ choose k₁)`. -/
theorem quantumBinomial_mul_add_mul_add_of_isPrimitiveRoot_two_mul {q : K} {l : ℕ}
    (hq : IsPrimitiveRoot q (2 * l)) (n₁ k₁ : ℕ) {n₀ k₀ : ℕ} (hn₀ : n₀ < l) (hk₀ : k₀ < l) :
    quantumBinomial q (n₁ * l + n₀) (k₁ * l + k₀) =
      (-1) ^ (k₁ * n₀ + n₁ * k₀ + (n₁ + 1) * k₁ * l) *
        quantumBinomial q n₀ k₀ * n₁.choose k₁ := by
  have hl : 0 < 2 * l := by omega
  have hql : q ^ l = -1 := (hq.pow hl (mul_comm 2 l)).eq_neg_one_of_two_right
  rw [quantumBinomial_mul_add_mul_add (hq.pow hl rfl) n₁ k₁ hn₀ hk₀,
    show (l : ℤ) * (k₁ * n₀ - n₁ * k₀) + (n₁ + 1) * k₁ * l ^ 2 =
      l * (((k₁ * n₀ + n₁ * k₀ + (n₁ + 1) * k₁ * l : ℕ) : ℤ) - 2 * (n₁ * k₀ : ℕ)) by
      push_cast; ring,
    zpow_mul, zpow_natCast, hql, zpow_sub₀ (neg_ne_zero.mpr one_ne_zero), zpow_natCast,
    zpow_mul]
  simp

/-- At a primitive `2l`-th root of unity `q` in a field, with `l > 0`, the middle entry of row
`2l` is `[2l choose l]_q = 2 (-1)^l`. -/
theorem quantumBinomial_two_mul_self_of_isPrimitiveRoot_two_mul {q : K} {l : ℕ}
    (hq : IsPrimitiveRoot q (2 * l)) (hl : 0 < l) :
    quantumBinomial q (2 * l) l = 2 * (-1) ^ l := by
  have h := quantumBinomial_mul_add_mul_add_of_isPrimitiveRoot_two_mul hq 2 1 hl hl
  have h' : quantumBinomial q (2 * l) l = 2 * (-1) ^ (l * 3) := by simpa [mul_comm] using h
  rw [h', mul_comm l, pow_mul]
  norm_num

end TauCeti
