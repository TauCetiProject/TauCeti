/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
public import TauCeti.NumberTheory.LSeries.RiemannZeta.FirstRieszSum
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth

/-!
# The reciprocal square sum of the nontrivial zeta zeros

At the left endpoint of the first Riesz formula the prime side vanishes.
The pole at one, the constant term at zero and the negative even poles then
give the full sum of `1 / (ρ * (1 - ρ))`, with multiplicities and absolute
convergence. On the critical line this gives the inverse square norm sum.
The same identity at a variable argument controls the absolute weight of
a geometric prime window under the Riemann hypothesis.
-/

public section

open Complex Filter Set
open scoped ComplexConjugate

namespace TauCeti.LFunctions

open PrimitiveDirichletCharacter

/-- The gamma correction at one is `log 2 - 1`. Subtracting it from the
endpoint of the Riesz formula combines the two logarithms into `log (4π)`. -/
theorem rieszZeroSeries_zetaEntireCompletion_one :
    rieszZeroSeries zetaEntireCompletion 1 =
      ((2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) : ℝ) : ℂ) := by
  have h := rieszRemainder_one_eq_riemannZetaRieszZeroSide (le_refl 1)
  rw [rieszRemainder_one, rieszSum_eq_zero_of_le_one _ le_rfl,
    riemannZetaRieszZeroSide_def, rieszGammaCorrection_two le_rfl,
    Real.log_one, sub_self, zero_mul, show (1 : ℝ) + 1 = 2 by norm_num] at h
  rw [show 4 * Real.pi = 2 * (2 * Real.pi) by ring, Real.log_mul (by norm_num) (by positivity)]
  push_cast at h ⊢
  linear_combination -h

/-- The sum over nontrivial zeros with multiplicity. This form does not
use the Riemann hypothesis and needs no convention for symmetric truncation. -/
theorem hasSum_zetaZeroMult_div_mul_one_sub :
    HasSum (fun ρ : ℂ ↦ (zetaZeroMult ρ : ℂ) / (ρ * (1 - ρ)))
      ((2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) : ℝ) : ℂ) := by
  rw [← rieszZeroSeries_zetaEntireCompletion_one, rieszZeroSeries_def]
  refine (Function.Injective.hasSum_iff
    (g := fun ρ : (MeromorphicOn.divisor zetaEntireCompletion univ).support ↦ (ρ : ℂ))
    Subtype.val_injective fun ρ hρ ↦ ?_).mp ?_
  · have hz : MeromorphicOn.divisor zetaEntireCompletion univ ρ = 0 := by
      simpa using fun h ↦ hρ ⟨⟨ρ, h⟩, rfl⟩
    simp [zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion, hz]
  · simp only [Function.comp_def, zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion,
      ofReal_one, one_cpow, mul_one]
    exact (orderLE_zetaEntireCompletion.summable_norm_divisor_div_mul_one_sub
      differentiable_zetaEntireCompletion one_lt_two).of_norm.hasSum

/-- Under RH the inverse squares of the absolute values of the nontrivial
zeros sum to `2 + γ - log (4π)`, counting both signs of the ordinate. -/
theorem hasSum_zetaZeroMult_div_norm_sq_of_riemannHypothesis (h : RiemannHypothesis) :
    HasSum (fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) / ‖ρ‖ ^ 2)
      (2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) := by
  apply Complex.hasSum_ofReal.mp
  refine hasSum_zetaZeroMult_div_mul_one_sub.congr_fun fun ρ ↦ ?_
  by_cases hρ : zetaZeroMult ρ = 0
  · simp [hρ]
  have he : 1 - ρ = conj ρ := sub_eq_iff_eq_add.mpr
    ((sub_eq_iff_eq_add.mp (one_sub_conj_eq_of_riemannHypothesis h hρ)).trans (add_comm ..))
  rw [he, Complex.mul_conj']
  simp

/-- For `‖z‖² = r`, the two linear factors of the geometric difference
are conjugate up to a factor of `-z`. -/
private theorem norm_geometric_polynomial {z : ℂ} {r : ℝ} (hz : ‖z‖ ^ 2 = r) :
    ‖z * z - (1 + r : ℂ) * z + r‖ = Real.sqrt r * (r + 1 - 2 * z.re) := by
  have hr : (r : ℂ) = z * conj z := by rw [← hz, Complex.mul_conj']; simp
  have hs : ‖z - 1‖ ^ 2 = r + 1 - 2 * z.re := by
    rw [← hz, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, one_re, one_im, sub_zero]
    ring
  have h : z * z - (1 + r : ℂ) * z + r = -z * (z - 1) * conj (z - 1) := by
    rw [map_sub, map_one, hr]
    ring
  rw [h, norm_mul, norm_mul, norm_neg, Complex.norm_conj, mul_assoc, ← sq, hs, ← hz,
    Real.sqrt_sq (norm_nonneg _)]

private theorem norm_critical_geometric_term {x r : ℝ} {ρ : ℂ} (m : ℕ)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hρ : ρ.re = 1 / 2) :
    let g (y : ℝ) := (m : ℂ) / (ρ * (1 - ρ)) * (y : ℂ) ^ ρ
    ‖g (x * r * r) - (1 + r : ℂ) * g (x * r) + (r : ℂ) * g x‖ =
      Real.sqrt (x * r) * ((r + 1) * (g 1).re - 2 * (g r).re) := by
  intro g
  have hne : ρ.re ≠ 0 := by rw [hρ]; norm_num
  have hc : 1 - ρ = conj ρ := by
    apply Complex.ext <;> norm_num [hρ]
  let a := (m : ℝ) / ‖ρ‖ ^ 2
  have ha : (m : ℂ) / (ρ * (1 - ρ)) = a := by
    rw [hc, Complex.mul_conj']
    simp [a]
  let z := (r : ℂ) ^ ρ
  have hz : ‖z‖ ^ 2 = r := by
    unfold z
    rw [norm_cpow_eq_rpow_re_of_nonneg hr hne, hρ, ← Real.sqrt_eq_rpow, Real.sq_sqrt hr]
  have he : g (x * r * r) - (1 + r : ℂ) * g (x * r) + (r : ℂ) * g x =
      (a : ℂ) * (x : ℂ) ^ ρ * (z * z - (1 + r : ℂ) * z + r) := by
    unfold g z
    rw [ha, ofReal_mul (x * r) r, ofReal_mul_cpow (mul_nonneg hx hr),
      ofReal_mul x r, ofReal_mul_cpow hx]
    ring
  rw [he, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg
      (by unfold a; positivity : 0 ≤ a), norm_cpow_eq_rpow_re_of_nonneg hx hne, hρ,
    ← Real.sqrt_eq_rpow, norm_geometric_polynomial hz, Real.sqrt_mul hx]
  simp only [g, ha, ofReal_one, one_cpow, mul_one, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero]
  unfold z
  ring

/-- On RH the total absolute cost of a geometric prime window is controlled
by the same zero series evaluated just at `1` and `r`. This avoids cutting the
zero sum at a height depending on the width of the window. -/
theorem norm_rieszZeroSeries_zeta_geometric_le_of_riemannHypothesis (h : RiemannHypothesis)
    {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) :
    let Z := rieszZeroSeries zetaEntireCompletion
    ‖Z (x * r * r) - (1 + r : ℂ) * Z (x * r) + (r : ℂ) * Z x‖ ≤
      Real.sqrt (x * r) * ((r + 1) * (Z 1).re - 2 * (Z r).re) := by
  have hxr := mul_nonneg hx hr
  have hz (ρ : ℂ) (hρ : zetaEntireCompletion ρ = 0) : ρ.re = 1 / 2 :=
    riemannHypothesis_iff_forall_re_eq_of_zetaZeroMult_ne_zero.mp h ρ
      (zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero.mpr hρ)
  have hs (y : ℝ) (hy : 0 ≤ y) :
      Summable (fun ρ : (MeromorphicOn.divisor zetaEntireCompletion univ).support ↦
        ((MeromorphicOn.divisor zetaEntireCompletion univ ρ).toNat : ℂ) /
          (ρ * (1 - ρ)) * (y : ℂ) ^ (ρ : ℂ)) := by
    refine Summable.of_norm ?_
    refine ((orderLE_zetaEntireCompletion.summable_norm_divisor_div_mul_one_sub
      differentiable_zetaEntireCompletion one_lt_two).mul_right (y ^ (1 / 2 : ℝ))).congr
        fun ρ ↦ ?_
    have he := hz ρ
      ((differentiable_zetaEntireCompletion.analyticAt _).apply_eq_zero_of_divisor_ne_zero ρ.prop)
    rw [norm_mul, norm_cpow_eq_rpow_re_of_nonneg hy (by rw [he]; norm_num), he]
  have hw := ((hs (x * r * r) (mul_nonneg hxr hr)).hasSum.sub
    ((hs (x * r) hxr).hasSum.mul_left (1 + r : ℂ))).add ((hs x hx).hasSum.mul_left (r : ℂ))
  have hb := (((Complex.hasSum_re (hs 1 zero_le_one).hasSum).mul_left (r + 1)).sub
    ((Complex.hasSum_re (hs r hr).hasSum).mul_left 2)).mul_left (Real.sqrt (x * r))
  intro Z
  simp only [Z, rieszZeroSeries_def]
  refine le_of_tendsto_of_tendsto hw.norm hb (Eventually.of_forall fun S ↦ ?_)
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun ρ _ ↦ le_of_eq ?_)
  have hρ := (differentiable_zetaEntireCompletion.analyticAt _).apply_eq_zero_of_divisor_ne_zero
    ρ.prop
  exact norm_critical_geometric_term _ hx hr (hz _ hρ)

end TauCeti.LFunctions
