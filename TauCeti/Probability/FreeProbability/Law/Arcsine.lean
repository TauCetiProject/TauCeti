/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Arcsine.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.FreeProbability.Law.Cumulant
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.PowerSeries.SqrtOneAddFour
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.PowOf
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The free convolution of two symmetric Bernoulli laws is the arcsine law

Let `β = (δ₋₁ + δ₁) / 2` be the symmetric Bernoulli law, the Rademacher law
`TauCeti.Probability.rademacherMeasure`. Its classical self-convolution is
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

* `MeasureTheory.Measure.freeCumulantSeries_rademacherMeasure` and
  `MeasureTheory.Measure.freeCumulantSeries_map_arcsineMeasure`: the free cumulant series `C` of
  `β` satisfies `2 C - 1 = √(1 + 4 z²)`, and `√(1 + 4 z²)` is that of the arcsine law on `[-2, 2]`.
* `MeasureTheory.Measure.freeCumulant_rademacherMeasure_two_mul_add_two` and
  `MeasureTheory.Measure.freeCumulant_rademacherMeasure_two_mul_add_one`: the free cumulants of `β`.
* `MeasureTheory.Measure.freeCumulant_map_arcsineMeasure_two_mul_add_two` and
  `MeasureTheory.Measure.freeCumulant_map_arcsineMeasure_two_mul_add_one`: the free cumulants of
  the arcsine law on `[-2, 2]`.
* `MeasureTheory.Measure.rademacherMeasure_freeConv_rademacherMeasure`: `β ⊞ β` is the arcsine
  law on `[-2, 2]`.
* `MeasureTheory.Measure.rademacherMeasure_conv_rademacherMeasure`: the classical convolution
  `β ∗ β` is `¼ δ₋₂ + ½ δ₀ + ¼ δ₂`.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Example 12.8.
* D. V. Voiculescu, K. J. Dykema, A. Nica, *Free Random Variables*, Example 3.4.4.
-/

public section

noncomputable section

open MeasureTheory PowerSeries Real Set TauCeti TauCeti.Probability
open scoped NNReal

namespace MeasureTheory.Measure

/-- The free cumulant series `C` of the symmetric Bernoulli law satisfies `C² = C + z²`: its
moment series is `M = (1 - z²)⁻¹`, and `C(z M) = M` then forces the quadratic equation. -/
private theorem freeCumulantSeries_rademacherMeasure_sq :
    freeCumulantSeries (fun p : Polynomial ℝ ↦ ∫ x, p.eval x ∂rademacherMeasure)
        Polynomial.X ^ 2 =
      freeCumulantSeries (fun p : Polynomial ℝ ↦ ∫ x, p.eval x ∂rademacherMeasure)
        Polynomial.X + PowerSeries.X ^ 2 := by
  set φ : Polynomial ℝ → ℝ := fun p ↦ ∫ x, p.eval x ∂rademacherMeasure
  set M := momentSeries φ Polynomial.X
  set C := freeCumulantSeries φ Polynomial.X
  have hφ : φ 1 = 1 := by simp [φ]
  -- The moment series of `β` is the expanded geometric series `(1 - z²)⁻¹`.
  have hM : M * (1 - PowerSeries.X ^ 2) = 1 := by
    have hMe : M = expand 2 two_ne_zero (PowerSeries.mk 1) := by
      ext n
      simp [M, φ, coeff_expand, even_iff_two_dvd]
    rw [hMe]
    exact expand_mk_one_mul_one_sub_X_pow 2 two_ne_zero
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
        ∫ x, p.eval x ∂arcsineMeasure.map (fun t ↦ 4 * t - 2))
        Polynomial.X ^ 2 * (1 - 4 * PowerSeries.X ^ 2) = 1 := by
  set α : Measure ℝ := arcsineMeasure.map (fun t ↦ 4 * t - 2)
  set M := momentSeries (fun p : Polynomial ℝ ↦ ∫ x, p.eval x ∂α) Polynomial.X
  have hc (n : ℕ) : coeff n M = ∫ x, x ^ n ∂α := by simp [M, coeff_momentSeries]
  -- The moment recursion is the differential equation `(1 - 4 z²) M' = 4 z M`.
  have hode : d⁄dX M * (1 - 4 * PowerSeries.X ^ 2) = 4 * PowerSeries.X * M := by
    -- Write the scalar `4` as `C 4` and put the powers of `X` on the right, the forms read by
    -- `coeff_C_mul`, `coeff_mul_X_pow'` and `coeff_succ_mul_X`.
    rw [show d⁄dX M * (1 - 4 * PowerSeries.X ^ 2) =
        d⁄dX M - PowerSeries.C (4 : ℝ) * (d⁄dX M * PowerSeries.X ^ 2) by rw [map_ofNat]; ring,
      show (4 : ℝ⟦X⟧) * PowerSeries.X * M = PowerSeries.C (4 : ℝ) * (M * PowerSeries.X) by
        rw [map_ofNat]; ring]
    ext (_ | _ | n)
    · have h1 : coeff 1 M = 0 := by
        rw [hc]
        simpa using integral_pow_map_arcsineMeasure_four_mul_sub_two 1
      have h0 : constantCoeff (d⁄dX M) = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, h1, zero_mul]
      simp [h0]
    · have h := mul_integral_pow_add_two_map_arcsineMeasure_four_mul_sub_two 0
      simp only [map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_succ_mul_X, coeff_derivative, hc]
      -- Keep the recursion `h` itself rather than its evaluated moments.
      norm_num [-integral_pow_map_arcsineMeasure_four_mul_sub_two] at h ⊢
      linarith
    · have h :=
        mul_integral_pow_add_two_map_arcsineMeasure_four_mul_sub_two (n + 1)
      simp only [map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_succ_mul_X, coeff_derivative, hc,
        le_add_iff_nonneg_left, zero_le, ite_true]
      push_cast at h ⊢
      linear_combination h
  have hc0 : constantCoeff M = 1 := by
    simp [M, constantCoeff_momentSeries]
  have h4 : d⁄dX (4 : ℝ⟦X⟧) = 0 := by
    rw [← map_ofNat (algebraMap ℝ ℝ⟦X⟧) 4, Derivation.map_algebraMap]
  refine derivative.ext ?_ (by simp [hc0])
  rw [Derivation.map_one_eq_zero, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
    Derivation.map_one_eq_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, h4]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  linear_combination (2 * M) * hode

/-- The free cumulant series `C` of the symmetric Bernoulli law satisfies
`2 C - 1 = √(1 + 4 z²) = 1 + 2 ∑ₙ (-1)ⁿ Cₙ z^(2n+2)`, with `Cₙ` the Catalan numbers. -/
theorem freeCumulantSeries_rademacherMeasure :
    freeCumulantSeries (fun p : Polynomial ℝ ↦ ∫ x, p.eval x ∂rademacherMeasure) Polynomial.X +
      freeCumulantSeries (fun p : Polynomial ℝ ↦ ∫ x, p.eval x ∂rademacherMeasure)
        Polynomial.X - 1 =
      expand 2 two_ne_zero (sqrtOneAddFour.map (Int.castRingHom ℝ)) := by
  refine eq_expand_map_sqrtOneAddFour (by simp) ?_
  linear_combination 4 * freeCumulantSeries_rademacherMeasure_sq

/-- The free cumulant series of the arcsine law on `[-2, 2]` is
`√(1 + 4 z²) = 1 + 2 ∑ₙ (-1)ⁿ Cₙ z^(2n+2)`: substituting `z M(z)` into it squares to
`1 + 4 z² M(z)² = M(z)²`. -/
theorem freeCumulantSeries_map_arcsineMeasure :
    freeCumulantSeries (fun p : Polynomial ℝ ↦
        ∫ x, p.eval x ∂arcsineMeasure.map (fun t ↦ 4 * t - 2)) Polynomial.X =
      expand 2 two_ne_zero (sqrtOneAddFour.map (Int.castRingHom ℝ)) := by
  have hMα := momentSeries_map_arcsineMeasure_sq_mul
  set α : Measure ℝ := arcsineMeasure.map (fun t ↦ 4 * t - 2)
  set Mα := momentSeries (fun p : Polynomial ℝ ↦ ∫ x, p.eval x ∂α) Polynomial.X
  set T : ℝ⟦X⟧ := expand 2 two_ne_zero (sqrtOneAddFour.map (Int.castRingHom ℝ))
  have hs : HasSubst (PowerSeries.X * Mα) := .of_constantCoeff_zero' (by simp)
  have hT : T ^ 2 = 1 + 4 * PowerSeries.X ^ 2 := expand_map_sqrtOneAddFour_sq
  have hS : (T.subst (PowerSeries.X * Mα) : ℝ⟦X⟧) ^ 2 = 1 + 4 * (PowerSeries.X * Mα) ^ 2 := by
    have h := congrArg (substAlgHom hs) hT
    rwa [map_pow, map_add, map_one, map_mul, map_pow, map_ofNat, coe_substAlgHom,
      subst_X hs] at h
  have hMα0 : constantCoeff Mα = 1 := by simp [Mα, constantCoeff_momentSeries]
  refine (eq_freeCumulantSeries_of_subst_eq Polynomial.X (by simp) ?_).symm
  refine (existsUnique_pow_eq (f := Mα ^ 2) (by simp [hMα0]) two_ne_zero).unique ⟨?_, ?_⟩
    ⟨hMα0, rfl⟩
  · rw [constantCoeff_subst_of_constantCoeff_zero' (by simp)]
    simp [T]
  · rw [hS]
    linear_combination (-1 : ℝ⟦X⟧) * hMα

/-- **The free cumulants of the arcsine law** on `[-2, 2]` in even degree are twice the signed
Catalan numbers, `κ_{2n+2} = 2 (-1)ⁿ Cₙ`; they are the coefficients of its free cumulant series
`√(1 + 4 z²)` (`MeasureTheory.Measure.freeCumulantSeries_map_arcsineMeasure`). -/
@[simp]
theorem freeCumulant_map_arcsineMeasure_two_mul_add_two (n : ℕ) :
    (arcsineMeasure.map (fun t ↦ 4 * t - 2)).freeCumulant (2 * n + 2) =
      2 * (-1 : ℝ) ^ n * catalan n := by
  rw [← coeff_freeCumulantSeries_eq_freeCumulant, freeCumulantSeries_map_arcsineMeasure,
    ← mul_add_one 2 n, coeff_expand_mul, coeff_map, coeff_succ_sqrtOneAddFour, eq_intCast]
  push_cast
  ring

/-- The free cumulants of the arcsine law on `[-2, 2]` in odd degree vanish. -/
@[simp]
theorem freeCumulant_map_arcsineMeasure_two_mul_add_one (n : ℕ) :
    (arcsineMeasure.map (fun t ↦ 4 * t - 2)).freeCumulant (2 * n + 1) = 0 := by
  rw [← coeff_freeCumulantSeries_eq_freeCumulant, freeCumulantSeries_map_arcsineMeasure,
    coeff_expand_of_not_dvd _ _ _ (by omega)]

/-- In every positive degree, twice the free cumulant of the symmetric Bernoulli law is the free
cumulant of the arcsine law on `[-2, 2]`: the coefficients of
`2 C_β - 1 = √(1 + 4 z²) = C_α`. -/
private theorem freeCumulant_rademacherMeasure_add_freeCumulant_rademacherMeasure {n : ℕ}
    (hn : n ≠ 0) :
    rademacherMeasure.freeCumulant n + rademacherMeasure.freeCumulant n =
      (arcsineMeasure.map (fun t ↦ 4 * t - 2)).freeCumulant n := by
  have h := congrArg (coeff n) freeCumulantSeries_rademacherMeasure
  rwa [map_sub, map_add, coeff_freeCumulantSeries_eq_freeCumulant, PowerSeries.coeff_one,
    ite_eq_right hn, sub_zero, ← freeCumulantSeries_map_arcsineMeasure,
    coeff_freeCumulantSeries_eq_freeCumulant] at h

/-- **The free cumulants of the symmetric Bernoulli law** `(δ₋₁ + δ₁) / 2` in even degree are the
signed Catalan numbers: `κ_{2n+2} = (-1)ⁿ Cₙ`. -/
@[simp]
theorem freeCumulant_rademacherMeasure_two_mul_add_two (n : ℕ) :
    rademacherMeasure.freeCumulant (2 * n + 2) = (-1 : ℝ) ^ n * catalan n := by
  have h := freeCumulant_rademacherMeasure_add_freeCumulant_rademacherMeasure
    (n := 2 * n + 2) (by omega)
  rw [freeCumulant_map_arcsineMeasure_two_mul_add_two] at h
  linear_combination h / 2

/-- The free cumulants of the symmetric Bernoulli law `(δ₋₁ + δ₁) / 2` in odd degree vanish. -/
@[simp]
theorem freeCumulant_rademacherMeasure_two_mul_add_one (n : ℕ) :
    rademacherMeasure.freeCumulant (2 * n + 1) = 0 := by
  have h := freeCumulant_rademacherMeasure_add_freeCumulant_rademacherMeasure
    (n := 2 * n + 1) (by omega)
  rw [freeCumulant_map_arcsineMeasure_two_mul_add_one] at h
  linear_combination h / 2

/-- **The free convolution of two symmetric Bernoulli laws is the arcsine law.** For the
symmetric Bernoulli law `β = (δ₋₁ + δ₁) / 2`, the free convolution `β ⊞ β` is the arcsine law on
`[-2, 2]`, the image of the arcsine law on `[0, 1]` under `t ↦ 4 t - 2`, of density
`π⁻¹ (4 - x²)^(-1/2)` on `(-2, 2)`
(`TauCeti.Probability.arcsineMeasure_map_four_mul_sub_two_eq_withDensity`). -/
@[simp]
theorem rademacherMeasure_freeConv_rademacherMeasure :
    rademacherMeasure.freeConv rademacherMeasure = arcsineMeasure.map (fun t ↦ 4 * t - 2) := by
  have hβ : IsCompact rademacherMeasure.support := by
    rw [support_rademacherMeasure]
    exact isCompact_singleton.insert _
  have hα : IsCompact (arcsineMeasure.map (fun t ↦ 4 * t - 2)).support := by
    rw [support_map_eq_closure_image _ support_mem_ae (by fun_prop), support_arcsineMeasure]
    exact (isCompact_Icc.image (by fun_prop)).closure
  have := isProbabilityMeasure_freeConv hβ hβ
  refine ext_of_forall_freeCumulant_eq (isCompact_support_freeConv _ _) hα fun n hn ↦ ?_
  rw [freeCumulant_freeConv hβ hβ hn,
    freeCumulant_rademacherMeasure_add_freeCumulant_rademacherMeasure hn]

/-- The classical convolution of two symmetric Bernoulli laws `β = (δ₋₁ + δ₁) / 2` is the atomic
law `β ∗ β = ¼ δ₋₂ + ½ δ₀ + ¼ δ₂`, unlike their free convolution
(`MeasureTheory.Measure.rademacherMeasure_freeConv_rademacherMeasure`). -/
theorem rademacherMeasure_conv_rademacherMeasure :
    rademacherMeasure ∗ rademacherMeasure =
      (1 / 4 : ℝ≥0) • dirac (-2 : ℝ) + (1 / 2 : ℝ≥0) • dirac 0 + (1 / 4 : ℝ≥0) • dirac 2 := by
  -- Split the middle atom so that both sides are sums of quarter-weighted Dirac masses.
  have h0 : (1 / 2 : ℝ≥0) • dirac (0 : ℝ) = (1 / 4 : ℝ≥0) • dirac 0 + (1 / 4 : ℝ≥0) • dirac 0 := by
    rw [← add_smul]
    norm_num
  rw [h0, rademacherMeasure_eq]
  simp only [ENNReal.smul_def, conv_add, add_conv, conv_smul_left, conv_smul_right,
    dirac_conv_dirac, smul_add, smul_smul, ← ENNReal.coe_mul]
  norm_num
  abel

end MeasureTheory.Measure
