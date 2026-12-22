/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Lucas
public import TauCeti.QuantumGroups.QuantumInteger.Lucas

import Mathlib.Tactic

/-!
# The quantum Lucas theorem at a primitive root of unity of even order

If `q` is a primitive `2l`-th root of unity in a field, with `l > 0`, then `q²` is a primitive
`l`-th root of unity and `q ^ l = -1`. The power of `q` in the quantum Lucas theorem
`TauCeti.quantumBinomial_mul_add_mul_add` is then an explicit power of `-1`: for `n₀, k₀ < l`,

`[n₁ l + n₀ choose k₁ l + k₀]_q`
`  = (-1)^(k₁ n₀ + n₁ k₀ + (n₁ + 1) k₁ l) [n₀ choose k₀]_q (n₁ choose k₁)`.

The same formula holds for the signed Gaussian binomials `[m choose r]` with `m` an integer, which
are the values at `q` of `TauCeti.signedLaurentQuantumBinomial`; it is the case of a primitive
`2l`-th root of unity of `TauCeti.laurentEval_signedLaurentQuantumBinomial_mul_add_mul_add`.

In particular the middle entry of row `2l` is `[2l choose l]_q = 2 (-1)^l`.

## Main results

* `TauCeti.quantumBinomial_mul_add_mul_add_of_isPrimitiveRoot_two_mul`: the quantum Lucas theorem
  at a primitive `2l`-th root of unity, with an explicit sign.
* `TauCeti.laurentEval_signedLaurentQuantumBinomial_of_isPrimitiveRoot_two_mul`: the same for signed
  Gaussian binomials, with an integer as upper argument.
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

/-- **The quantum Lucas theorem for signed Gaussian binomials at a primitive `2l`-th root of
unity.** If `ζ` is a primitive `2l`-th root of unity in a field, `m₀ < l` and `r₀ < l`, then for
every integer `m₁` and natural number `r₁`, `[m₁ l + m₀ choose r₁ l + r₀]_ζ` equals
`(-1)^(r₁ m₀ + m₁ r₀ + (m₁ + 1) r₁ l) [m₀ choose r₀]_ζ binom(m₁, r₁)`, with
`binom(m₁, r₁) = Ring.choose m₁ r₁`. -/
theorem laurentEval_signedLaurentQuantumBinomial_of_isPrimitiveRoot_two_mul {ζ : Kˣ} {l : ℕ}
    (hζ : IsPrimitiveRoot (ζ : K) (2 * l)) (m₁ : ℤ) (r₁ : ℕ) {m₀ r₀ : ℕ} (hm₀ : m₀ < l)
    (hr₀ : r₀ < l) :
    laurentEval ζ (signedLaurentQuantumBinomial (m₁ * l + m₀) (r₁ * l + r₀)) =
      (-1) ^ (r₁ * m₀ + m₁ * r₀ + (m₁ + 1) * r₁ * l) *
        quantumBinomial (ζ : K) m₀ r₀ * (Ring.choose m₁ r₁ : ℤ) := by
  have hl : 0 < 2 * l := by omega
  have hζl : (ζ : K) ^ l = -1 := (hζ.pow hl (mul_comm 2 l)).eq_neg_one_of_two_right
  rw [laurentEval_signedLaurentQuantumBinomial_mul_add_mul_add (hζ.pow hl rfl) m₁ r₁ hm₀ hr₀,
    show (l : ℤ) * (r₁ * m₀ - m₁ * r₀) + (m₁ + 1) * r₁ * l ^ 2 =
      l * ((r₁ * m₀ + m₁ * r₀ + (m₁ + 1) * r₁ * l) - 2 * (m₁ * r₀)) by ring,
    zpow_mul, zpow_natCast, hζl, zpow_sub₀ (neg_ne_zero.mpr one_ne_zero),
    zpow_mul _ 2 (m₁ * r₀)]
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
