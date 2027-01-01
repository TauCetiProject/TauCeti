/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.Redei.ConicField.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Total reality of conic fields

Let `F = ℚ(√a, √b, √β)`, with `β = x + y √a`, be the conic field of `(a, b)` at a point `(x, y, z)`
with `z ≠ 0` (`TauCeti.IsConicFieldOf`), and let `a ≥ 0`. The two real numbers `x + y √a` and
`x - y √a` have product `b z²`, so they have the same sign if `b > 0` and opposite signs if
`b < 0`. In the first case `F` is totally real exactly when they are positive.

## Main results

* `TauCeti.add_mul_pos_iff_sub_mul_pos`, `TauCeti.add_mul_pos_iff_not_sub_mul_pos`: the signs of
  `x + y s` and `x - y s`, for `s² = a`, at a point of the conic.
* `TauCeti.IsConicFieldOf.isTotallyReal_iff`: for `b > 0`, a conic field is totally real exactly
  when `x + y √a > 0`.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Lemma 8.1;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

open IntermediateField NumberField NumberField.InfinitePlace

namespace TauCeti

section Sign

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b x y z s : R}

/-- At a point of `x² - a y² - b z² = 0` with `b > 0` and `z ≠ 0`, the numbers `x + y s` and
`x - y s`, for `s² = a`, have the same sign. -/
theorem add_mul_pos_iff_sub_mul_pos (hs : s ^ 2 = a) (hb : 0 < b) (hz : z ≠ 0)
    (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0) : 0 < x + y * s ↔ 0 < x - y * s :=
  pos_iff_pos_of_mul_pos <| by
    rw [add_mul_mul_sub_mul_eq_of_sq_eq hs hpt]
    positivity

/-- At a point of `x² - a y² - b z² = 0` with `b < 0` and `z ≠ 0`, the numbers `x + y s` and
`x - y s`, for `s² = a`, have opposite signs. -/
theorem add_mul_pos_iff_not_sub_mul_pos (hs : s ^ 2 = a) (hb : b < 0) (hz : z ≠ 0)
    (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0) : 0 < x + y * s ↔ ¬0 < x - y * s := by
  have h : (x + y * s) * (x - y * s) < 0 := by
    rw [add_mul_mul_sub_mul_eq_of_sq_eq hs hpt]
    exact mul_neg_of_neg_of_pos hb (by positivity)
  rcases mul_neg_iff.mp h with h | h
  · exact iff_of_true h.1 h.2.not_gt
  · exact iff_of_false h.1.not_gt (not_not.mpr h.2)

end Sign

/-- **Total reality of a conic field.** Let `a` and `b > 0` be rational numbers, and `s` a real
square root of `a`. A conic field of `(a, b)` at a point `(x, y, z)` with `z ≠ 0` is totally real
exactly when the real number `x + y s` is positive. -/
theorem IsConicFieldOf.isTotallyReal_iff {F : Type*} [Field F] [Algebra ℚ F] {a b x y z : ℚ}
    (h : IsConicFieldOf a b x y z F) (hz : z ≠ 0) (hb : 0 < b) {s : ℝ} (hs : s ^ 2 = a) :
    IsTotallyReal F ↔ 0 < (x : ℝ) + y * s := by
  have := h.numberField
  obtain rfl : ‹Algebra ℚ F› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨-, hpt, sa, sb, r, hsa, hsb, hr, htop⟩ := isConicFieldOf_iff.mp h
  have hprod : 0 < ((x : ℝ) + y * s) * (x - y * s) := by
    rw [add_mul_mul_sub_mul_eq_of_sq_eq (b := (b : ℝ)) (z := (z : ℝ)) hs (by exact_mod_cast hpt)]
    have : (0 : ℝ) < b := Rat.cast_pos.mpr hb
    have : (z : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hz
    positivity
  have hsign := pos_iff_pos_of_mul_pos hprod
  refine ⟨fun _ ↦ ?_, fun hpos ↦ ?_⟩
  · -- A real embedding `ψ` sends `r` to a real square root of `x + y s` or `x - y s`.
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    let ψ := embedding_of_isReal (IsTotallyReal.isReal w)
    have hψa : ψ sa ^ 2 = s ^ 2 := by rw [← map_pow, hsa, hs]; simp
    have hψr : ψ r ^ 2 = x + y * ψ sa := by rw [← map_pow, hr]; simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hψa with h1 | h1 <;> rw [h1] at hψr
    · exact lt_of_le_of_ne (hψr ▸ sq_nonneg _) (left_ne_zero_of_mul hprod.ne').symm
    · refine hsign.mpr (lt_of_le_of_ne ?_ (right_ne_zero_of_mul hprod.ne').symm)
      rw [sub_eq_add_neg, ← mul_neg, ← hψr]
      exact sq_nonneg _
  · refine isTotallyReal_of_adjoin_eq_top htop fun w hw φ ↦ Complex.sq_nonneg_iff.mp ?_
    have hφa : φ sa ^ 2 = (s : ℂ) ^ 2 := by
      rw [← map_pow, hsa, ← Complex.ofReal_pow, hs]; simp
    rw [← map_pow]
    rcases hw with rfl | rfl | rfl
    · rw [map_pow, hφa]
      exact_mod_cast sq_nonneg s
    · rw [hsb, eq_ratCast, map_ratCast, ← Complex.ofReal_ratCast, Complex.zero_le_real]
      exact_mod_cast hb.le
    · rw [hr]
      simp only [map_add, map_mul, eq_ratCast, map_ratCast]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hφa with h1 | h1 <;> rw [h1]
      · exact_mod_cast hpos.le
      · have := (hsign.mp hpos).le
        rw [sub_eq_add_neg, ← mul_neg] at this
        exact_mod_cast this

end TauCeti
