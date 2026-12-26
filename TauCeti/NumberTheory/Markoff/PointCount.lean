/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Markoff.Conic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# The number of nonzero points of a Markoff surface over a finite field

Let `K` be a finite field with `q` elements and odd characteristic, and let `c ≠ 0`. The nonzero
points of the level-zero surface `x₀² + x₁² + x₂² = c x₀ x₁ x₂` number
`q² + 3 q χ(-1)`, where `χ` is the quadratic character of `K`. This is `q (q + 3)` when
`q ≡ 1 (mod 4)` and `q (q - 3)` when `q ≡ 3 (mod 4)`. Both the coefficient-one surface of
trace coordinates (`c = 1`) and the Markoff surface `markoffSet` (`c = 3`, where `3 ≠ 0`)
are covered. In every characteristic, the surface has a nonzero point exactly when `q ≠ 3`.

The count adds up the conic slices `x₀ = a`. With `t = c a`, a slice with `t ≠ 0` and `t² ≠ 4`
has `q - χ(t² - 4)` points (`TauCeti.ncard_markoffHurwitzConic_of_sq_ne`). The slice `a = 0` and
the two parabolic slices `t = ±2` consist of lines when `-1` is a square, and are empty
otherwise (`TauCeti.ncard_markoffHurwitzConic_of_zero_or_sq_eq_four`). The remaining character
sum is `∑_t χ(t² - 4) = -1` (from `TauCeti.sum_quadraticChar_sub_sq`).

## Main results

* `TauCeti.natCast_ncard_markoffHurwitzSet_diff_singleton_zero`: the count `q² + 3 q χ(-1)`.
* `TauCeti.ncard_markoffHurwitzSet_diff_singleton_zero`: the count `q (q ± 3)`, split by
  `q mod 4`.
* `TauCeti.nonempty_markoffHurwitzSet_diff_singleton_zero_iff`: a nonzero point exists exactly
  when `q ≠ 3`, in every characteristic.
* `TauCeti.natCard_markoffSetNonzero`, `TauCeti.natCard_markoffSetNonzero_zmod`: the same count
  for the Markoff surface `x₀² + x₁² + x₂² = 3 x₀ x₁ x₂`, over a field where `3 ≠ 0`, and over
  `𝔽_p` for a prime `p ≠ 2, 3`.

## References

* William Y. Chen, *Nonabelian level structures, Nielsen equivalence, and Markoff triples*,
  Ann. of Math. 199 (2024), Proposition 5.3.3 and Theorem 5.5.3.
* Amit Ghosh and Peter Sarnak, *Integral points on Markoff type cubic surfaces*, Invent. Math.
  229 (2022), Lemma 6.4.
-/

public section

open Finset

namespace TauCeti

variable {K : Type*} [Field K]

section Fintype

variable [Fintype K] [DecidableEq K]

/-- The slice sizes of the level-zero surface in one formula: with `t = c a`, the slice has
`q - χ(t² - 4)` points, corrected at `t = 0` and at `t = ±2`. -/
private theorem natCast_ncard_markoffHurwitzConic_zero (hK : ringChar K ≠ 2) {c : K}
    (hc : c ≠ 0) (i : Fin 3) (a : K) :
    ((markoffHurwitzConic c 0 i a).ncard : ℤ) =
      Fintype.card K - quadraticChar K ((c * a) ^ 2 - 4) +
        (if c * a = 0 then quadraticChar K (-1) * Fintype.card K - 1 else 0) +
        (if (c * a) ^ 2 = 4 then quadraticChar K (-1) * Fintype.card K else 0) := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have h4 : (4 : K) ≠ 0 := by simpa [show (4 : K) = 2 ^ 2 by norm_num] using h2
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  by_cases hex : a = 0 ∨ (c * a) ^ 2 = 4
  · -- The zero and parabolic slices: two lines each if `-1` is a square, empty otherwise.
    have hχ : quadraticChar K (-1) = if Fintype.card K % 4 = 3 then -1 else 1 := by
      split_ifs with h
      · exact quadraticChar_neg_one_iff_not_isSquare.mpr
          (FiniteField.isSquare_neg_one_iff.not.mpr (not_not.mpr h))
      · exact (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
          (FiniteField.isSquare_neg_one_iff.mpr h)
    rw [ncard_markoffHurwitzConic_of_zero_or_sq_eq_four hK hex i, Nat.card_eq_fintype_card, hχ]
    rcases hex with rfl | ht
    · have hm4 : quadraticChar K (-4) = quadraticChar K (-1) := by
        rw [show (-4 : K) = -1 * 2 ^ 2 by ring, map_mul, quadraticChar_sq_one' h2, mul_one]
      simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub,
        hm4, hχ, h4.symm, ↓reduceIte, add_zero]
      split_ifs <;> push_cast [Nat.cast_sub hq] <;> ring
    · have ha : a ≠ 0 := by
        rintro rfl
        exact h4 (by simpa using ht.symm)
      have hca : c * a ≠ 0 := mul_ne_zero hc ha
      simp only [ht, sub_self, quadraticChar_zero, hca, ha, ↓reduceIte]
      split_ifs <;> push_cast <;> ring
  · -- A nondegenerate slice has `q - 1` or `q + 1` points, as `t² - 4` is a square or not.
    obtain ⟨ha, hd⟩ := not_or.mp hex
    have : NeZero (2 : K) := ⟨h2⟩
    rw [ncard_markoffHurwitzConic_of_sq_ne hd (by simpa using ha) i, Nat.card_eq_fintype_card]
    have hne : (c * a) ^ 2 - 4 ≠ 0 := sub_ne_zero.mpr hd
    simp only [mul_ne_zero hc ha, hd, ↓reduceIte, add_zero]
    split_ifs with hs
    · rw [(quadraticChar_one_iff_isSquare hne).mpr hs]
      push_cast [Nat.cast_sub hq]
      ring
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hs]
      push_cast
      ring

omit [DecidableEq K] in
/-- The nonzero points of a level surface are the disjoint union of its conic slices
`x i = a`. -/
private theorem ncard_markoffHurwitzSet_diff_singleton_zero_eq_sum (c k : K) (i : Fin 3) :
    (markoffHurwitzSet 3 c k \ {0}).ncard = ∑ a : K, (markoffHurwitzConic c k i a).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card', card_eq_sum_card_fiberwise (f := fun x ↦ x i)
    (t := univ) fun _ _ ↦ mem_univ _]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp +contextual [and_assoc]

/-- **The number of nonzero points of a Markoff surface**: over a finite field `K` with `q`
elements and odd characteristic, the level-zero surface `x₀² + x₁² + x₂² = c x₀ x₁ x₂` with
`c ≠ 0` has `q² + 3 q χ(-1)` points other than the origin, where `χ` is the quadratic
character of `K`. -/
theorem natCast_ncard_markoffHurwitzSet_diff_singleton_zero (hK : ringChar K ≠ 2) {c : K}
    (hc : c ≠ 0) :
    ((markoffHurwitzSet 3 c 0 \ {0}).ncard : ℤ) =
      Fintype.card K ^ 2 + 3 * Fintype.card K * quadraticChar K (-1) := by
  have h4 : (4 : K) ≠ 0 := by
    simpa [show (4 : K) = 2 ^ 2 by norm_num] using Ring.two_ne_zero hK
  -- Sum the slice sizes over `t = c a`.
  rw [ncard_markoffHurwitzSet_diff_singleton_zero_eq_sum c 0 0, Nat.cast_sum,
    Fintype.sum_bijective (c * ·) (mulLeft_bijective₀ c hc) _
      (fun t : K ↦ (Fintype.card K - quadraticChar K (t ^ 2 - 4) +
        (if t = 0 then quadraticChar K (-1) * Fintype.card K - 1 else 0) +
        (if t ^ 2 = 4 then quadraticChar K (-1) * Fintype.card K else 0) : ℤ))
      fun a ↦ natCast_ncard_markoffHurwitzConic_zero hK hc 0 a]
  -- `∑ₜ χ(t² - 4) = χ(-1) ∑ₜ χ(4 - t²) = -χ(-1)² = -1`.
  have hsum : ∑ t : K, quadraticChar K (t ^ 2 - 4) = -1 := by
    have h := sum_quadraticChar_sub_sq hK h4
    calc ∑ t : K, quadraticChar K (t ^ 2 - 4)
        = ∑ t : K, quadraticChar K (-1) * quadraticChar K (4 - t ^ 2) := by
          refine sum_congr rfl fun t _ ↦ ?_
          rw [← map_mul]
          ring_nf
      _ = -1 := by
          rw [← mul_sum, h, mul_neg, ← sq, quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)]
  -- The value `4` has the two square roots `±2`.
  have hsqrt : #{t : K | t ^ 2 = 4} = 2 := by
    have h := quadraticChar_card_sqrts hK 4
    rw [show (4 : K) = 2 ^ 2 by norm_num, quadraticChar_sq_one' (Ring.two_ne_zero hK)] at h
    norm_num at h
    exact_mod_cast h
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, hsum, sum_ite_eq',
    mem_univ, ↓reduceIte, ← sum_filter, hsqrt]
  ring

end Fintype

/-- Over a finite field with `q` elements and odd characteristic, the level-zero surface
`x₀² + x₁² + x₂² = c x₀ x₁ x₂` with `c ≠ 0` has `q (q - 3)` points other than the origin when
`q ≡ 3 (mod 4)`, and `q (q + 3)` otherwise. -/
theorem ncard_markoffHurwitzSet_diff_singleton_zero [Finite K] (hK : ringChar K ≠ 2) {c : K}
    (hc : c ≠ 0) :
    (markoffHurwitzSet 3 c 0 \ {0}).ncard =
      if Nat.card K % 4 = 3 then Nat.card K * (Nat.card K - 3)
      else Nat.card K * (Nat.card K + 3) := by
  classical
  let := Fintype.ofFinite K
  have h := natCast_ncard_markoffHurwitzSet_diff_singleton_zero hK hc
  rw [Nat.card_eq_fintype_card]
  split_ifs with hq
  · rw [quadraticChar_neg_one_iff_not_isSquare.mpr
      (FiniteField.isSquare_neg_one_iff.not.mpr (not_not.mpr hq))] at h
    have h3 : 3 ≤ Fintype.card K := by omega
    zify [h3]
    linear_combination h
  · rw [(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr hq)] at h
    zify
    linear_combination h


/-- Over a finite field with `q` elements, the level-zero surface `x₀² + x₁² + x₂² = c x₀ x₁ x₂`
with `c ≠ 0` has a point other than the origin exactly when `q ≠ 3`. -/
theorem nonempty_markoffHurwitzSet_diff_singleton_zero_iff [Finite K] {c : K} (hc : c ≠ 0) :
    (markoffHurwitzSet 3 c 0 \ {0}).Nonempty ↔ Nat.card K ≠ 3 := by
  have := Fintype.ofFinite K
  by_cases hK : ringChar K = 2
  · -- In characteristic two `q` is even, and `(1, 1, 0)` is a nonzero point.
    have h2 : (2 : K) = 0 := by exact_mod_cast (ringChar.spec K 2).mpr hK.dvd
    have heven := FiniteField.even_card_of_char_two hK
    rw [← Nat.card_eq_fintype_card] at heven
    refine iff_of_true ⟨![1, 1, 0], ?_, ?_⟩ (by omega)
    · simp [mem_markoffHurwitzSet, Fin.sum_univ_three, Fin.prod_univ_three, one_add_one_eq_two,
        h2]
    · simp [funext_iff, Fin.forall_fin_succ]
  have hq : 1 < Nat.card K := Finite.one_lt_card
  -- In odd characteristic `q` is odd, and the count is `q (q ± 3)`.
  have hodd := FiniteField.odd_card_of_char_ne_two hK
  rw [← Nat.card_eq_fintype_card] at hodd
  rw [← Set.ncard_pos (Set.toFinite _), ncard_markoffHurwitzSet_diff_singleton_zero hK hc]
  split_ifs with h4
  · rw [Nat.pos_iff_ne_zero, mul_ne_zero_iff]
    omega
  · constructor
    · omega
    · intro _
      positivity

/-- **The number of nonzero Markoff points**: over a finite field with `q` elements, odd
characteristic and `3 ≠ 0`, the Markoff surface `x₀² + x₁² + x₂² = 3 x₀ x₁ x₂` has `q (q - 3)`
nonzero points when `q ≡ 3 (mod 4)`, and `q (q + 3)` otherwise. -/
theorem natCard_markoffSetNonzero [Finite K] (hK : ringChar K ≠ 2) (h3 : (3 : K) ≠ 0) :
    Nat.card (markoffSetNonzero K) =
      if Nat.card K % 4 = 3 then Nat.card K * (Nat.card K - 3)
      else Nat.card K * (Nat.card K + 3) := by
  rw [Nat.card_coe_set_eq, ← ncard_markoffHurwitzSet_diff_singleton_zero hK h3,
    markoffHurwitzSet_three]
  congr 1
  ext x
  simp [mem_markoffSetNonzero]

/-- **The number of nonzero Markoff points modulo a prime**: for a prime `p ≠ 2, 3`, the
Markoff surface `x₀² + x₁² + x₂² = 3 x₀ x₁ x₂` over `𝔽_p` has `p (p - 3)` nonzero points when
`p ≡ 3 (mod 4)`, and `p (p + 3)` when `p ≡ 1 (mod 4)`. -/
theorem natCard_markoffSetNonzero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    Nat.card (markoffSetNonzero (ZMod p)) = if p % 4 = 3 then p * (p - 3) else p * (p + 3) := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    rw [ne_eq, show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_cast,
      ZMod.natCast_eq_zero_iff, Nat.dvd_prime Nat.prime_three]
    exact fun h ↦ h.elim (Fact.out : p.Prime).one_lt.ne' hp3
  rw [natCard_markoffSetNonzero (by rwa [ZMod.ringChar_zmod_n]) h3, Nat.card_zmod]

end TauCeti
