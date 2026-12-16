/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Arcsine.Basic
public import TauCeti.Probability.FreeProbability.Law.Cumulant
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.SqrtOneAddFour
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The free convolution of two symmetric Bernoulli laws is the arcsine law

Let `β = (δ₋₁ + δ₁) / 2` be the symmetric Bernoulli law. Its classical self-convolution is
`¼ δ₋₂ + ½ δ₀ + ¼ δ₂`, while its free self-convolution `β ⊞ β` is the absolutely continuous
arcsine law on `[-2, 2]`: the image of the arcsine law on `[0, 1]` under `t ↦ 4 t - 2`, of
density `π⁻¹ (4 - x²)^(-1/2)` on `(-2, 2)`
(`TauCeti.Probability.arcsineMeasure_map_four_mul_sub_two_eq_withDensity`).

The proof is algebraic, through the moment–cumulant functional equation `C(z M(z)) = M(z)`
relating the moment series `M` and the free cumulant series `C` of a law. The moment series of
`β` is `M_β = (1 - z²)⁻¹`, and substituting it shows that `C_β² = C_β + z²`, so that `2 C_β - 1`
is the square root `√(1 + 4 z²) = 1 + 2 ∑ₙ (-1)ⁿ Cₙ z^(2n+2)` with constant coefficient `1`, built
from the Catalan numbers `Cₙ` (`TauCeti.sqrtOneAddFour`). On the other side, the moments `a_n` of
the arcsine law on `[-2, 2]` satisfy `(n + 2) a_{n+2} = 4 (n + 1) a_n`
(`TauCeti.Probability.mul_integral_pow_add_two_map_arcsineMeasure_four_mul_sub_two`), which is
the differential equation `(1 - 4 z²) M' = 4 z M` for their moment series `M`; hence
`M² (1 - 4 z²) = 1`. Substituting `z M` into `√(1 + 4 z²)` therefore gives a square root of
`1 + 4 z² M² = M²` with constant coefficient `1`, that is `M` itself, so `√(1 + 4 z²)` is also
the free cumulant series of the arcsine law. Free cumulants add under `⊞`, so `β ⊞ β` and the
arcsine law have the same free cumulants, and compactly supported laws with the same free
cumulants coincide. Reading off coefficients gives `κ_{2n+2}(β) = (-1)ⁿ Cₙ` and
`κ_{2n+2} = 2 (-1)ⁿ Cₙ` for the arcsine law, and all odd free cumulants vanish.

## Main results

* `MeasureTheory.Measure.freeCumulant_half_smul_dirac_neg_one_add_dirac_one_two_mul_add_two`
  and `MeasureTheory.Measure.freeCumulant_half_smul_dirac_neg_one_add_dirac_one_two_mul_add_one`:
  the free cumulants of `β`.
* `MeasureTheory.Measure.freeCumulant_map_arcsineMeasure_two_mul_add_two` and
  `MeasureTheory.Measure.freeCumulant_map_arcsineMeasure_two_mul_add_one`: the free cumulants of
  the arcsine law on `[-2, 2]`.
* `MeasureTheory.Measure.freeConv_self_half_smul_dirac_neg_one_add_dirac_one`: `β ⊞ β` is the
  arcsine law on `[-2, 2]`.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Example 12.8.
* D. V. Voiculescu, K. J. Dykema, A. Nica, *Free Random Variables*, Example 3.4.4.
-/

public section

noncomputable section

open MeasureTheory PowerSeries Real Set TauCeti
open scoped ENNReal

namespace MeasureTheory.Measure

/-- The symmetric Bernoulli law `(δ₋₁ + δ₁) / 2` has moments `1` in even degree and `0` in odd
degree. -/
private theorem integral_pow_half_smul_dirac_neg_one_add_dirac_one (n : ℕ) :
    ∫ x, x ^ n ∂((2⁻¹ : ℝ≥0∞) • (dirac (-1 : ℝ) + dirac 1)) = if Even n then 1 else 0 := by
  rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  split_ifs with h
  · rw [h.neg_one_pow]
    norm_num
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]
    norm_num

private instance isProbabilityMeasure_half_smul_dirac_neg_one_add_dirac_one :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (dirac (-1 : ℝ) + dirac 1)) := by
  constructor
  rw [smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul, one_add_one_eq_two,
    ENNReal.inv_mul_cancel] <;> norm_num

private theorem isCompact_support_half_smul_dirac_neg_one_add_dirac_one :
    IsCompact ((2⁻¹ : ℝ≥0∞) • (dirac (-1 : ℝ) + dirac 1)).support := by
  have h : ∀ᵐ x ∂((2⁻¹ : ℝ≥0∞) • (dirac (-1 : ℝ) + dirac 1)), x ∈ Icc (-1 : ℝ) 1 :=
    ae_smul_measure (ae_add_measure_iff.2 ⟨(ae_dirac_iff measurableSet_Icc).2 (by norm_num),
      (ae_dirac_iff measurableSet_Icc).2 (by norm_num)⟩) _
  exact isCompact_Icc.of_isClosed_subset isClosed_support
    (support_subset_of_isClosed isClosed_Icc h)

private theorem isCompact_support_map_arcsineMeasure :
    IsCompact (TauCeti.Probability.arcsineMeasure.map (fun t ↦ 4 * t - 2)).support := by
  have h : ∀ᵐ x ∂TauCeti.Probability.arcsineMeasure.map (fun t ↦ 4 * t - 2),
      x ∈ Icc (-2 : ℝ) 2 := by
    refine (ae_map_iff (by fun_prop) measurableSet_Icc).2 ?_
    filter_upwards [TauCeti.Probability.ae_mem_Icc_arcsineMeasure] with t ht
    constructor <;> linarith [ht.1, ht.2]
  exact isCompact_Icc.of_isClosed_subset isClosed_support
    (support_subset_of_isClosed isClosed_Icc h)

/-- The free cumulant series `C` of the symmetric Bernoulli law satisfies `C² = C + z²`: its
moment series is `M = (1 - z²)⁻¹`, and `C(z M) = M` then forces the quadratic equation. -/
private theorem freeCumulantSeries_half_smul_dirac_neg_one_add_dirac_one_sq :
    freeCumulantSeries (fun p : Polynomial ℝ ↦
        ∫ x, p.eval x ∂((2⁻¹ : ℝ≥0∞) • (dirac (-1 : ℝ) + dirac 1))) Polynomial.X ^ 2 =
      freeCumulantSeries (fun p : Polynomial ℝ ↦
        ∫ x, p.eval x ∂((2⁻¹ : ℝ≥0∞) • (dirac (-1 : ℝ) + dirac 1))) Polynomial.X +
        PowerSeries.X ^ 2 := by
  set β : Measure ℝ := (2⁻¹ : ℝ≥0∞) • (dirac (-1 : ℝ) + dirac 1)
  set φ : Polynomial ℝ → ℝ := fun p ↦ ∫ x, p.eval x ∂β
  set M := momentSeries φ Polynomial.X
  set C := freeCumulantSeries φ Polynomial.X
  have hφ : φ 1 = 1 := by simp [φ]
  -- The moment series of `β` is `(1 - z²)⁻¹`.
  have hc (n : ℕ) : coeff n M = if Even n then 1 else 0 := by
    simp only [M, φ, coeff_momentSeries, Polynomial.eval_pow, Polynomial.eval_X]
    exact integral_pow_half_smul_dirac_neg_one_add_dirac_one n
  have hc0 : constantCoeff M = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hc]
    simp
  have hM : M * (1 - PowerSeries.X ^ 2) = 1 := by
    ext (_ | _ | n) <;>
      simp [mul_sub, PowerSeries.coeff_mul_X_pow', hc, hc0, PowerSeries.coeff_one,
        Nat.even_add_one]
  have hs : HasSubst (PowerSeries.X * M) := .of_constantCoeff_zero' (by simp)
  have hsub := freeCumulantSeries_subst_X_mul_momentSeries Polynomial.X hφ
  -- `C + (C² - C - z²)` also solves the moment–cumulant functional equation.
  have key : (C + (C ^ 2 - C - PowerSeries.X ^ 2)).subst (PowerSeries.X * M) = M := by
    rw [subst_add hs, subst_sub hs, subst_sub hs, subst_pow hs, subst_pow hs, subst_X hs, hsub]
    linear_combination M * hM
  have := eq_freeCumulantSeries_of_subst_eq Polynomial.X hφ key
  linear_combination this

/-- The moment series `M` of the arcsine law on `[-2, 2]` satisfies `M² (1 - 4 z²) = 1`, since
`(1 - 4 z²) M' = 4 z M` by the moment recursion. -/
private theorem momentSeries_map_arcsineMeasure_sq_mul :
    momentSeries (fun p : Polynomial ℝ ↦
        ∫ x, p.eval x ∂TauCeti.Probability.arcsineMeasure.map (fun t ↦ 4 * t - 2))
        Polynomial.X ^ 2 * (1 - 4 * PowerSeries.X ^ 2) = 1 := by
  set α : Measure ℝ := TauCeti.Probability.arcsineMeasure.map (fun t ↦ 4 * t - 2)
  set M := momentSeries (fun p : Polynomial ℝ ↦ ∫ x, p.eval x ∂α) Polynomial.X
  have hc (n : ℕ) : coeff n M = ∫ x, x ^ n ∂α := by simp [M, coeff_momentSeries]
  -- The moment recursion is the differential equation `(1 - 4 z²) M' = 4 z M`.
  have hode : d⁄dX M * (1 - 4 * PowerSeries.X ^ 2) = 4 * PowerSeries.X * M := by
    rw [show d⁄dX M * (1 - 4 * PowerSeries.X ^ 2) =
        d⁄dX M - PowerSeries.C (4 : ℝ) * (d⁄dX M * PowerSeries.X ^ 2) by rw [map_ofNat]; ring,
      show (4 : ℝ⟦X⟧) * PowerSeries.X * M = PowerSeries.C (4 : ℝ) * (M * PowerSeries.X) by
        rw [map_ofNat]; ring]
    ext (_ | _ | n)
    · have h1 : coeff 1 M = 0 := by
        rw [hc]
        simpa using TauCeti.Probability.integral_pow_map_arcsineMeasure_four_mul_sub_two 1
      have h0 : constantCoeff (d⁄dX M) = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, h1, zero_mul]
      simp [h0]
    · have h := TauCeti.Probability.mul_integral_pow_add_two_map_arcsineMeasure_four_mul_sub_two 0
      simp only [map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_succ_mul_X, coeff_derivative, hc]
      norm_num at h ⊢
      linarith
    · have h :=
        TauCeti.Probability.mul_integral_pow_add_two_map_arcsineMeasure_four_mul_sub_two (n + 1)
      simp only [map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_succ_mul_X, coeff_derivative, hc,
        le_add_iff_nonneg_left, zero_le, ite_true]
      push_cast at h ⊢
      linear_combination h
  have hc0 : constantCoeff M = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hc]
    simp
  have h4 : d⁄dX (4 : ℝ⟦X⟧) = 0 := by
    rw [← map_ofNat (algebraMap ℝ ℝ⟦X⟧) 4, Derivation.map_algebraMap]
  refine derivative.ext ?_ (by simp [hc0])
  rw [Derivation.map_one_eq_zero, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
    Derivation.map_one_eq_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, h4]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  linear_combination (2 * M) * hode

/-- The series `√(1 + 4 z²) = 1 + 2 ∑ₙ (-1)ⁿ Cₙ z^(2n+2)`, with `Cₙ` the Catalan numbers, squares
to `1 + 4 z²`. -/
private theorem expand_map_sqrtOneAddFour_sq :
    expand 2 two_ne_zero (sqrtOneAddFour.map (Int.castRingHom ℝ)) ^ 2 =
      1 + 4 * PowerSeries.X ^ 2 := by
  have h := congrArg (fun f ↦ expand 2 two_ne_zero (f.map (Int.castRingHom ℝ)))
    sqrtOneAddFour_sq
  simpa only [map_pow, map_add, map_one, map_mul, map_ofNat, map_X, expand_X] using h

/-- The real image of `√(1 + 4 z)` has constant coefficient `1`. -/
private theorem constantCoeff_map_sqrtOneAddFour :
    constantCoeff (sqrtOneAddFour.map (Int.castRingHom ℝ)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_sqrtOneAddFour, map_one]

/-- A power series over `ℝ` with constant coefficient `1` and square `1 + 4 z²` is
`√(1 + 4 z²)`. -/
private theorem eq_expand_map_sqrtOneAddFour {f : ℝ⟦X⟧} (hf : constantCoeff f = 1)
    (hsq : f ^ 2 = 1 + 4 * PowerSeries.X ^ 2) :
    f = expand 2 two_ne_zero (sqrtOneAddFour.map (Int.castRingHom ℝ)) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hsq.trans expand_map_sqrtOneAddFour_sq.symm) with h | h
  · exact h
  · have hc := congrArg constantCoeff h
    simp [hf, constantCoeff_map_sqrtOneAddFour] at hc
    norm_num at hc

/-- The free cumulant series `C` of the symmetric Bernoulli law satisfies
`2 C - 1 = √(1 + 4 z²)`. -/
private theorem freeCumulantSeries_half_smul_dirac_neg_one_add_dirac_one :
    freeCumulantSeries (fun p : Polynomial ℝ ↦
        ∫ x, p.eval x ∂((2⁻¹ : ℝ≥0∞) • (dirac (-1 : ℝ) + dirac 1))) Polynomial.X +
      freeCumulantSeries (fun p : Polynomial ℝ ↦
        ∫ x, p.eval x ∂((2⁻¹ : ℝ≥0∞) • (dirac (-1 : ℝ) + dirac 1))) Polynomial.X - 1 =
      expand 2 two_ne_zero (sqrtOneAddFour.map (Int.castRingHom ℝ)) := by
  refine eq_expand_map_sqrtOneAddFour (by simp) ?_
  linear_combination 4 * freeCumulantSeries_half_smul_dirac_neg_one_add_dirac_one_sq

/-- The free cumulant series of the arcsine law on `[-2, 2]` is `√(1 + 4 z²)`: substituting
`z M(z)` into it squares to `1 + 4 z² M(z)² = M(z)²`. -/
private theorem freeCumulantSeries_map_arcsineMeasure :
    freeCumulantSeries (fun p : Polynomial ℝ ↦
        ∫ x, p.eval x ∂TauCeti.Probability.arcsineMeasure.map (fun t ↦ 4 * t - 2)) Polynomial.X =
      expand 2 two_ne_zero (sqrtOneAddFour.map (Int.castRingHom ℝ)) := by
  have hMα := momentSeries_map_arcsineMeasure_sq_mul
  set α : Measure ℝ := TauCeti.Probability.arcsineMeasure.map (fun t ↦ 4 * t - 2)
  set Mα := momentSeries (fun p : Polynomial ℝ ↦ ∫ x, p.eval x ∂α) Polynomial.X
  set T : ℝ⟦X⟧ := expand 2 two_ne_zero (sqrtOneAddFour.map (Int.castRingHom ℝ))
  have hs : HasSubst (PowerSeries.X * Mα) := .of_constantCoeff_zero' (by simp)
  have hT : T ^ 2 = 1 + 4 * PowerSeries.X ^ 2 := expand_map_sqrtOneAddFour_sq
  have hS : (T.subst (PowerSeries.X * Mα) : ℝ⟦X⟧) ^ 2 = 1 + 4 * (PowerSeries.X * Mα) ^ 2 := by
    have h := congrArg (subst (PowerSeries.X * Mα)) hT
    rwa [subst_pow hs, subst_add hs, subst_one, subst_mul hs, subst_pow hs, subst_X hs,
      show (4 : ℝ⟦X⟧) = PowerSeries.C (4 : ℝ) by rw [map_ofNat], subst_C] at h
  refine (eq_freeCumulantSeries_of_subst_eq Polynomial.X (by simp) ?_).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hS.trans (show 1 + 4 * (PowerSeries.X * Mα) ^ 2 = Mα ^ 2 by
    linear_combination (-1 : ℝ⟦X⟧) * hMα)) with h | h
  · exact h
  · have hc := congrArg constantCoeff h
    rw [constantCoeff_subst_of_constantCoeff_zero' (by simp)] at hc
    have hMα0 : constantCoeff Mα = 1 := by simp [Mα]
    simp [T, constantCoeff_map_sqrtOneAddFour, hMα0] at hc
    norm_num at hc

/-- **The free cumulants of the symmetric Bernoulli law** `(δ₋₁ + δ₁) / 2` in even degree are the
signed Catalan numbers: `κ_{2n+2} = (-1)ⁿ Cₙ`. -/
theorem freeCumulant_half_smul_dirac_neg_one_add_dirac_one_two_mul_add_two (n : ℕ) :
    ((2⁻¹ : ℝ≥0∞) • (dirac (-1 : ℝ) + dirac 1)).freeCumulant (2 * n + 2) =
      (-1 : ℝ) ^ n * catalan n := by
  have h := congrArg (coeff (2 * n + 2))
    freeCumulantSeries_half_smul_dirac_neg_one_add_dirac_one
  rw [show 2 * n + 2 = 2 * (n + 1) by ring, coeff_expand_mul, coeff_map, coeff_succ_sqrtOneAddFour,
    map_sub, map_add, coeff_freeCumulantSeries_eq_freeCumulant, PowerSeries.coeff_one,
    ite_eq_right (by omega), eq_intCast] at h
  push_cast at h
  linear_combination h / 2

/-- The free cumulants of the symmetric Bernoulli law `(δ₋₁ + δ₁) / 2` in odd degree vanish. -/
theorem freeCumulant_half_smul_dirac_neg_one_add_dirac_one_two_mul_add_one (n : ℕ) :
    ((2⁻¹ : ℝ≥0∞) • (dirac (-1 : ℝ) + dirac 1)).freeCumulant (2 * n + 1) = 0 := by
  have h := congrArg (coeff (2 * n + 1))
    freeCumulantSeries_half_smul_dirac_neg_one_add_dirac_one
  rw [coeff_expand_of_not_dvd _ _ _ (by omega), map_sub, map_add,
    coeff_freeCumulantSeries_eq_freeCumulant, PowerSeries.coeff_one, ite_eq_right (by omega)] at h
  linear_combination h / 2

/-- **The free cumulants of the arcsine law** on `[-2, 2]` in even degree are twice the signed
Catalan numbers, `κ_{2n+2} = 2 (-1)ⁿ Cₙ`: its R-transform is `(√(1 + 4 w²) - 1) / w`. -/
theorem freeCumulant_map_arcsineMeasure_two_mul_add_two (n : ℕ) :
    (TauCeti.Probability.arcsineMeasure.map (fun t ↦ 4 * t - 2)).freeCumulant (2 * n + 2) =
      2 * (-1 : ℝ) ^ n * catalan n := by
  rw [← coeff_freeCumulantSeries_eq_freeCumulant, freeCumulantSeries_map_arcsineMeasure,
    show 2 * n + 2 = 2 * (n + 1) by ring, coeff_expand_mul, coeff_map, coeff_succ_sqrtOneAddFour,
    eq_intCast]
  push_cast
  ring

/-- The free cumulants of the arcsine law on `[-2, 2]` in odd degree vanish. -/
theorem freeCumulant_map_arcsineMeasure_two_mul_add_one (n : ℕ) :
    (TauCeti.Probability.arcsineMeasure.map (fun t ↦ 4 * t - 2)).freeCumulant (2 * n + 1) = 0 := by
  rw [← coeff_freeCumulantSeries_eq_freeCumulant, freeCumulantSeries_map_arcsineMeasure,
    coeff_expand_of_not_dvd _ _ _ (by omega)]

/-- **The free convolution of two symmetric Bernoulli laws is the arcsine law.** For the
symmetric Bernoulli law `β = (δ₋₁ + δ₁) / 2`, the free convolution `β ⊞ β` is the arcsine law on
`[-2, 2]`, the image of the arcsine law on `[0, 1]` under `t ↦ 4 t - 2`, of density
`π⁻¹ (4 - x²)^(-1/2)` on `(-2, 2)`
(`TauCeti.Probability.arcsineMeasure_map_four_mul_sub_two_eq_withDensity`); the classical
convolution `β ∗ β` is instead the atomic law `¼ δ₋₂ + ½ δ₀ + ¼ δ₂`. Both laws have free cumulant
series `√(1 + 4 z²)`. -/
theorem freeConv_self_half_smul_dirac_neg_one_add_dirac_one :
    ((2⁻¹ : ℝ≥0∞) • (dirac (-1 : ℝ) + dirac 1)).freeConv
        ((2⁻¹ : ℝ≥0∞) • (dirac (-1 : ℝ) + dirac 1)) =
      TauCeti.Probability.arcsineMeasure.map (fun t ↦ 4 * t - 2) := by
  have hβ := isCompact_support_half_smul_dirac_neg_one_add_dirac_one
  have := isProbabilityMeasure_freeConv hβ hβ
  refine ext_of_forall_freeCumulant_eq (isCompact_support_freeConv _ _)
    isCompact_support_map_arcsineMeasure fun n hn ↦ ?_
  have h := congrArg (coeff n) freeCumulantSeries_half_smul_dirac_neg_one_add_dirac_one
  rw [map_sub, map_add, coeff_freeCumulantSeries_eq_freeCumulant, PowerSeries.coeff_one,
    ite_eq_right hn, sub_zero, ← freeCumulantSeries_map_arcsineMeasure,
    coeff_freeCumulantSeries_eq_freeCumulant] at h
  rw [freeCumulant_freeConv hβ hβ hn, h]

end MeasureTheory.Measure
