/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FokkerPlanck.Generator.Basic
public import TauCeti.Analysis.PDE.Kinetic.Langevin.Transport
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.FokkerPlanck.Generator.EllipticEstimate
import TauCeti.Analysis.PDE.Kinetic.Langevin.MicroscopicCoercivity
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Moments

/-!
# Macroscopic estimates for the Langevin dynamics

Let `L = S - A` be the generator of the Langevin dynamics with potential `Φ`, friction `α` and
inverse temperature `β`, with symmetric part `S` and transport part `A`, let `μ_{Φ,β}` be its
invariant measure, and let `P f = f_S` be the average over the velocity, a function of the position.
The method of Dolbeault, Mouhot and Schmeiser recovers the decay of `P f`, on which `S` gives no
information, from the operator `A P`. This file proves the properties of `A P` that the method uses,
for a function `g` of the position:

* `‖A g‖² = β⁻¹ ‖∇g‖²` for `β ≥ 0`, so for `β > 0` a Poincaré inequality for the Gibbs law `μ_Φ`
  gives coercivity of `A` on smooth functions `g` of the position with `g` and `∇g` in `L²(μ_Φ)`
  (*macroscopic coercivity*);
* `P A² g = β⁻¹ (Δ g - ∇Φ · ∇g)` for `β ≥ 0`, where `g` is twice differentiable, so `P A² P` is a
  multiple of the generator `TauCeti.gibbsGenerator Φ` of the overdamped dynamics;
* `‖A² g‖ ≤ C ‖g - m - P A² g‖` for `β ≥ 0`, `g` of class `C³` with compact support and every
  constant `m`, with `C` independent of `g` and of the friction, if `Φ` is of class `C²` and
  `‖D²Φ‖ ≤ c (1 + ‖DΦ‖)`;
* `P A S f = -α P A f` almost everywhere for the Gibbs law `μ_Φ`, for `β ≥ 0` and a function `f` on
  phase space of class `C³` with compact support, if `Φ` is of class `C¹`.

The last two bound the auxiliary operator of the method composed with `A` and with `S`.

## Main results

* `MeasureTheory.MemLp.langevinAnti_comp_fst`: `A g` is in `Lᵖ` if `∇g` is, for `p < ∞`.
* `TauCeti.integral_sq_langevinAnti_comp_fst`: the norm of `A g`.
* `TauCeti.langevin_macroscopic_coercivity`: macroscopic coercivity.
* `TauCeti.velocityAverage_langevinAnti_langevinAnti_comp_fst`: the formula for `P A² g`.
* `HasCompactSupport.memLp_langevinAnti_langevinAnti_comp_fst`: `A² g` is square-integrable for `Φ`
  of class `C¹` and `g` of class `C²` whose derivative has compact support.
* `TauCeti.langevin_transport_estimate`: the bound of `A² g`.
* `TauCeti.velocityAverage_langevinAnti_langevinSym`,
  `TauCeti.integral_langevinAnti_langevinSym_mul_comp_fst`: the formula for `P A S f`, almost
  everywhere and tested against a continuous function of the position.

## References

* J. Dolbeault, C. Mouhot and C. Schmeiser, *Hypocoercivity for linear kinetic equations conserving
  mass*, Trans. Amer. Math. Soc. 367 (2015), 3807–3828,
  [arXiv:1005.1495](https://arxiv.org/abs/1005.1495).
* M. Grothaus and P. Stilgenbauer, *Hypocoercivity for Kolmogorov backward evolution equations and
  applications*, J. Funct. Anal. 267 (2014), 3515–3556,
  [arXiv:1207.5447](https://arxiv.org/abs/1207.5447), Section 5.
* M. Grothaus and P. Stilgenbauer, *Hilbert space hypocoercivity for the Langevin dynamics
  revisited*, Methods Funct. Anal. Topology 22 (2016), 152–168,
  [arXiv:1608.07889](https://arxiv.org/abs/1608.07889), Proposition 3.11.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ContDiff ENNReal Gradient

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Φ g : EuclideanSpace ℝ ι → ℝ} {β : ℝ}

/-! ### Macroscopic coercivity -/

/-- For a function `g` of the position with derivative in `Lᵖ(μ_Φ)`, where `p < ∞`, the function
`A g` is in `Lᵖ(μ_{Φ,β})`. -/
theorem _root_.MeasureTheory.MemLp.langevinAnti_comp_fst {p : ℝ≥0∞}
    (hg : MemLp (fderiv ℝ g) p (gibbsMeasure Φ)) (hp : p ≠ ⊤) :
    MemLp (langevinAnti Φ β fun w ↦ g w.1) p (langevinMeasure Φ β) := by
  rw [TauCeti.langevinAnti_comp_fst, langevinMeasure_def]
  exact (hg.op_fst_snd (op := fun (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) v ↦ L v)
    isBoundedBilinearMap_apply.continuous ⟨1, fun L v ↦ by simpa using L.le_opNorm v⟩
    (IsGaussian.memLp_id (multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (β⁻¹ • (1 : Matrix ι ι ℝ))) p hp)).neg

/-- **The transport part on functions of the position**: `∫ (A g)² dμ_{Φ,β} = β⁻¹ ∫ ‖∇g‖² dμ_Φ` for
`β ≥ 0`. No regularity or integrability is needed. -/
theorem integral_sq_langevinAnti_comp_fst (hβ : 0 ≤ β) (Φ g : EuclideanSpace ℝ ι → ℝ) :
    ∫ z, langevinAnti Φ β (fun w ↦ g w.1) z ^ 2 ∂langevinMeasure Φ β =
      β⁻¹ * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂gibbsMeasure Φ := by
  have hg : Measurable (fderiv ℝ g) := measurable_fderiv ℝ g
  have hm : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ fderiv ℝ g z.1 z.2 :=
    measurable_fderiv_apply ℝ g
  have hint (x : EuclideanSpace ℝ ι) : Integrable (fun v ↦ fderiv ℝ g x v ^ 2)
      (multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ))) :=
    (IsGaussian.memLp_dual _ (fderiv ℝ g x) 2 (by simp)).integrable_sq
  have hx (x : EuclideanSpace ℝ ι) : ∫⁻ v, ENNReal.ofReal (fderiv ℝ g x v ^ 2)
      ∂multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ)) =
        ENNReal.ofReal β⁻¹ * ENNReal.ofReal (‖fderiv ℝ g x‖ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint x) (.of_forall fun _ ↦ sq_nonneg _),
      Probability.integral_sq_clm_apply_multivariateGaussian (inv_nonneg.2 hβ),
      ENNReal.ofReal_mul (inv_nonneg.2 hβ)]
  -- Tonelli's theorem for the non-negative integrands, which need not be integrable.
  simp_rw [langevinAnti_comp_fst, neg_sq]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      (hm.pow_const 2).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      (hg.norm.pow_const 2).aestronglyMeasurable, langevinMeasure_def,
    lintegral_prod _ (hm.pow_const 2).ennreal_ofReal.aemeasurable]
  simp_rw [hx]
  rw [lintegral_const_mul _ (hg.norm.pow_const 2).ennreal_ofReal, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.2 hβ)]

/-- **Macroscopic coercivity of the Langevin dynamics.** Let `β > 0`. If the Gibbs law `μ_Φ` of the
position satisfies the Poincaré inequality with constant `C`, then the variance of a smooth function
`g` of the position, with `g` and `∇g` in `L²(μ_Φ)`, is at most `C β ∫ (A g)² dμ_{Φ,β}`. -/
theorem langevin_macroscopic_coercivity (hβ : 0 < β) {C : ℝ}
    (hP : (gibbsMeasure Φ).PoincareInequality C) (hg : ContDiff ℝ ∞ g)
    (hg₂ : MemLp g 2 (gibbsMeasure Φ))
    (hg₂' : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 (gibbsMeasure Φ)) :
    variance g (gibbsMeasure Φ) ≤
      C * β * ∫ z, langevinAnti Φ β (fun w ↦ g w.1) z ^ 2 ∂langevinMeasure Φ β := by
  rw [integral_sq_langevinAnti_comp_fst hβ.le, mul_assoc, mul_inv_cancel_left₀ hβ.ne']
  exact hP.apply g hg hg₂ hg₂'

/-! ### The square of the transport part -/

/-- On a function `g` of the position, `A² g (x, ω) = D²g(x) ω ω - β⁻¹ ∇Φ(x) · ∇g(x)` at every point
`(x, ω)` such that the derivative `Dg` is differentiable at `x`. -/
theorem langevinAnti_langevinAnti_comp_fst {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (Φ : E → ℝ) (β : ℝ) {g : E → ℝ} {z : E × E}
    (hg : DifferentiableAt ℝ (fderiv ℝ g) z.1) :
    langevinAnti Φ β (langevinAnti Φ β fun w ↦ g w.1) z =
      fderiv ℝ (fderiv ℝ g) z.1 z.2 z.2 - β⁻¹ * fderiv ℝ g z.1 (∇ Φ z.1) := by
  rw [langevinAnti_comp_fst]
  have h := langevinAnti_clm_apply Φ β (L := fun x ↦ -fderiv ℝ g x) (z := z) hg.neg
  simp only [neg_apply, fderiv_fun_neg] at h
  rw [h]
  ring

/-- **The macroscopic operator of the Langevin dynamics** is a multiple of the generator of the
overdamped dynamics: for `β ≥ 0`, the velocity average of `A² g` is `β⁻¹ (Δ g - ∇Φ · ∇g)` at every
point where the function `g` of the position is twice differentiable. -/
theorem velocityAverage_langevinAnti_langevinAnti_comp_fst (hβ : 0 ≤ β)
    (Φ : EuclideanSpace ℝ ι → ℝ) {x : EuclideanSpace ℝ ι}
    (hg : DifferentiableAt ℝ (fderiv ℝ g) x) :
    velocityAverage β (langevinAnti Φ β (langevinAnti Φ β fun w ↦ g w.1)) x =
      β⁻¹ * gibbsGenerator Φ g x := by
  have hT : Integrable (fun v ↦ fderiv ℝ (fderiv ℝ g) x v v)
      (multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ))) :=
    IsGaussian.integrable_of_norm_le_quadratic (by fun_prop) 0 0 ‖fderiv ℝ (fderiv ℝ g) x‖
      fun v ↦ by simpa [pow_two, mul_assoc] using (fderiv ℝ (fderiv ℝ g) x).le_opNorm₂ v v
  rw [velocityAverage_def]
  simp_rw [fun v ↦ langevinAnti_langevinAnti_comp_fst Φ β (z := (x, v)) hg]
  have hm : ∫ v, fderiv ℝ (fderiv ℝ g) x v v ∂multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ)) =
      β⁻¹ * ∑ i,
        fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    simpa [Matrix.one_apply, Finset.mul_sum] using
      Probability.integral_clm_apply_sub_multivariateGaussian 0
        (Matrix.PosSemidef.one.smul (inv_nonneg.2 hβ)) (fderiv ℝ (fderiv ℝ g) x)
  rw [integral_sub hT (integrable_const _), hm, integral_const,
    gibbsGenerator_eq_sum (EuclideanSpace.basisFun ι ℝ) hg]
  simp [fderiv_clm_apply hg (differentiableAt_const _), mul_sub]

/-- The pointwise inequality behind the transport estimate, for the values `s` and `t` of the two
terms of `A² g`. -/
private theorem sq_sub_mul_le {r s t a b p q : ℝ} (hs : ‖s‖ ≤ a * p * p) (ht : ‖t‖ ≤ b * q) :
    (s - r * t) ^ 2 ≤ 2 * (a ^ 2 * p ^ 4) + 2 * r ^ 2 * (q ^ 2 * b ^ 2) := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg s) hs 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg t) ht 2
  rw [Real.norm_eq_abs, sq_abs] at h₁ h₂
  calc (s - r * t) ^ 2 ≤ 2 * s ^ 2 + 2 * r ^ 2 * t ^ 2 := by nlinarith [sq_nonneg (s + r * t)]
    _ ≤ 2 * (a * p * p) ^ 2 + 2 * r ^ 2 * (b * q) ^ 2 := by gcongr
    _ = _ := by ring

/-- The two integrable functions that bound `(A² g)²`, for `Φ` of class `C¹` and `g` of class `C²`
whose derivative has compact support. -/
private theorem integrable_and_sq_langevinAnti_langevinAnti_comp_fst_le (β : ℝ)
    (hΦ : ContDiff ℝ 1 Φ) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport (fderiv ℝ g)) :
    Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        2 * (‖fderiv ℝ (fderiv ℝ g) z.1‖ ^ 2 * ‖z.2‖ ^ 4)) (langevinMeasure Φ β) ∧
      Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        2 * β⁻¹ ^ 2 * (‖fderiv ℝ Φ z.1‖ ^ 2 * ‖fderiv ℝ g z.1‖ ^ 2)) (langevinMeasure Φ β) ∧
      ∀ z, langevinAnti Φ β (langevinAnti Φ β fun w ↦ g w.1) z ^ 2 ≤
        2 * (‖fderiv ℝ (fderiv ℝ g) z.1‖ ^ 2 * ‖z.2‖ ^ 4) +
          2 * β⁻¹ ^ 2 * (‖fderiv ℝ Φ z.1‖ ^ 2 * ‖fderiv ℝ g z.1‖ ^ 2) := by
  have hDg : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right le_rfl
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ g)) := hDg.continuous_fderiv one_ne_zero
  have hM : Integrable (fun v : EuclideanSpace ℝ ι ↦ ‖v‖ ^ 4)
      (multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ))) :=
    (IsGaussian.memLp_id (multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (β⁻¹ • (1 : Matrix ι ι ℝ))) (4 : ℕ) (by simp)).integrable_norm_pow'
  -- The function has to be given explicitly: finding it by unification times out.
  have ha : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ g) x‖ ^ 2) (gibbsMeasure Φ) :=
    Continuous.integrable_norm_sq_of_hasCompactSupport
      (F := EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) (f := fderiv ℝ (fderiv ℝ g))
      hD2 (hgc.fderiv ℝ)
  have hb : Integrable (fun x ↦ ‖fderiv ℝ Φ x‖ ^ 2 * ‖fderiv ℝ g x‖ ^ 2) (gibbsMeasure Φ) :=
    (hΦ.continuous_fderiv one_ne_zero).norm.integrable_sq_mul_norm_sq_of_hasCompactSupport
      hDg.continuous hgc
  rw [langevinMeasure_def]
  refine ⟨(ha.mul_prod hM).const_mul 2, (hb.comp_fst _).const_mul _, fun z ↦ ?_⟩
  rw [langevinAnti_langevinAnti_comp_fst Φ β (hDg.differentiable one_ne_zero _)]
  have h₂ := (fderiv ℝ g z.1).le_opNorm (∇ Φ z.1)
  rw [norm_gradient_eq_norm_fderiv] at h₂
  exact sq_sub_mul_le ((fderiv ℝ (fderiv ℝ g) z.1).le_opNorm₂ z.2 z.2) h₂

/-- For `Φ` of class `C¹` and a function `g` of the position of class `C²` whose derivative has
compact support, the function `A² g` is in `L²(μ_{Φ,β})`. -/
theorem _root_.HasCompactSupport.memLp_langevinAnti_langevinAnti_comp_fst
    (hgc : HasCompactSupport (fderiv ℝ g)) (hg : ContDiff ℝ 2 g) (hΦ : ContDiff ℝ 1 Φ) :
    MemLp (langevinAnti Φ β (langevinAnti Φ β fun w ↦ g w.1)) 2 (langevinMeasure Φ β) := by
  obtain ⟨h₁, h₂, hle⟩ := integrable_and_sq_langevinAnti_langevinAnti_comp_fst_le β hΦ hg hgc
  have hA : ContDiff ℝ 1 (langevinAnti Φ β fun w ↦ g w.1) := by
    rw [langevinAnti_comp_fst]
    exact (hg.contDiff_fderiv_apply le_rfl).neg
  have hm := (hA.continuous_langevinAnti β
    (hΦ.continuous_gradient one_ne_zero)).aestronglyMeasurable (μ := langevinMeasure Φ β)
  exact (memLp_two_iff_integrable_sq hm).2
    ((h₁.add h₂).mono' (hm.pow 2) (.of_forall fun z ↦ by simpa using hle z))

/-- The norm of `A² g` is bounded by the two terms of the elliptic estimate for `g`, for `Φ` of
class `C¹` and `g` of class `C²` whose derivative has compact support. -/
private theorem integral_sq_langevinAnti_langevinAnti_comp_fst_le (hΦ : ContDiff ℝ 1 Φ)
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport (fderiv ℝ g)) :
    ∫ z, langevinAnti Φ β (langevinAnti Φ β fun w ↦ g w.1) z ^ 2 ∂langevinMeasure Φ β ≤
      2 * (∫ v : EuclideanSpace ℝ ι, ‖v‖ ^ 4 ∂multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ))) *
          ∫ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ^ 2 ∂gibbsMeasure Φ +
        2 * β⁻¹ ^ 2 * ∫ x, ‖fderiv ℝ Φ x‖ ^ 2 * ‖fderiv ℝ g x‖ ^ 2 ∂gibbsMeasure Φ := by
  obtain ⟨h₁, h₂, hle⟩ := integrable_and_sq_langevinAnti_langevinAnti_comp_fst_le β hΦ hg hgc
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (h₁.add h₂)
    (.of_forall hle)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, langevinMeasure_def,
    integral_prod_mul (fun x ↦ ‖fderiv ℝ (fderiv ℝ g) x‖ ^ 2) (fun v ↦ ‖v‖ ^ 4),
    integral_fun_fst (fun x ↦ ‖fderiv ℝ Φ x‖ ^ 2 * ‖fderiv ℝ g x‖ ^ 2), probReal_univ, one_smul]
  ring

/-- **The transport estimate.** Let `β ≥ 0`. There is a constant `C` such that, for every potential
`Φ` of class `C²` with `‖D²Φ‖ ≤ c (1 + ‖DΦ‖)`, every function `g` of the position of class `C³` with
compact support and every constant `m`,
`‖A² g‖ ≤ C ‖g - m - β⁻¹ (Δ g - ∇Φ · ∇g)‖`, for the norms of `L²(μ_{Φ,β})` and `L²(μ_Φ)`. The
constant does not depend on the friction, which does not occur in `A`. -/
theorem langevin_transport_estimate (c : ℝ) (hβ : 0 ≤ β) :
    ∃ C : ℝ, ∀ Φ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ 2 Φ →
      (∀ x, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ c * (1 + ‖fderiv ℝ Φ x‖)) →
      ∀ g : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ 3 g → HasCompactSupport g → ∀ m : ℝ,
        √(∫ z, langevinAnti Φ β (langevinAnti Φ β fun w ↦ g w.1) z ^ 2 ∂langevinMeasure Φ β) ≤
          C * √(∫ x, (g x - m - β⁻¹ * gibbsGenerator Φ g x) ^ 2 ∂gibbsMeasure Φ) := by
  obtain rfl | hβ := hβ.eq_or_lt
  · -- For `β = 0` the velocity is zero almost surely, so `A² g = 0`.
    refine ⟨0, fun Φ hΦ _ g hg hgc m ↦ ?_⟩
    have h := integral_sq_langevinAnti_langevinAnti_comp_fst_le (β := 0) (hΦ.of_le one_le_two)
      (hg.of_le (by norm_num)) (hgc.fderiv ℝ)
    rw [Probability.integral_multivariateGaussian_smul_one (by simp)] at h
    rw [zero_mul]
    exact (Real.sqrt_eq_zero'.2 (by simpa using h)).le
  obtain ⟨C, hC⟩ := gibbs_elliptic_estimate (E := EuclideanSpace ℝ ι) c (inv_pos.2 hβ)
  set M := ∫ v : EuclideanSpace ℝ ι, ‖v‖ ^ 4 ∂multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ))
  have hM₀ : 0 ≤ M := integral_nonneg fun _ ↦ by positivity
  refine ⟨√(2 * M + 2 * β⁻¹ ^ 2) * C, fun Φ hΦ hc g hg hgc m ↦ ?_⟩
  set a := ∫ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ^ 2 ∂gibbsMeasure Φ
  set b := ∫ x, ‖fderiv ℝ Φ x‖ ^ 2 * ‖fderiv ℝ g x‖ ^ 2 ∂gibbsMeasure Φ
  have ha₀ : 0 ≤ a := integral_nonneg fun _ ↦ by positivity
  have hb₀ : 0 ≤ b := integral_nonneg fun _ ↦ by positivity
  have hle := integral_sq_langevinAnti_langevinAnti_comp_fst_le (β := β)
    (hΦ.of_le one_le_two) (hg.of_le (by norm_num)) (hgc.fderiv ℝ)
  calc √(∫ z, langevinAnti Φ β (langevinAnti Φ β fun w ↦ g w.1) z ^ 2 ∂langevinMeasure Φ β)
      ≤ √((2 * M + 2 * β⁻¹ ^ 2) * (√a + √b) ^ 2) := by
        refine Real.sqrt_le_sqrt (hle.trans ?_)
        have h : a + b ≤ (√a + √b) ^ 2 := by
          nlinarith [Real.sq_sqrt ha₀, Real.sq_sqrt hb₀, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
        have : 0 ≤ β⁻¹ ^ 2 := by positivity
        calc 2 * M * a + 2 * β⁻¹ ^ 2 * b ≤ (2 * M + 2 * β⁻¹ ^ 2) * (a + b) := by
              nlinarith [mul_nonneg hM₀ hb₀, mul_nonneg this ha₀]
          _ ≤ _ := by gcongr
    _ = √(2 * M + 2 * β⁻¹ ^ 2) * (√a + √b) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        exact hC Φ hΦ hc g hg hgc m

/-! ### The transport part composed with the symmetric part -/

/-- **The velocity average of `A S f`** is `-α` times that of `A f`, almost everywhere for the Gibbs
law of the position, for `β ≥ 0`, `Φ` of class `C¹`, and `f` of class `C³` with compact support on
phase space. -/
theorem velocityAverage_langevinAnti_langevinSym (α : ℝ) (hβ : 0 ≤ β) (hΦ : ContDiff ℝ 1 Φ)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 3 f)
    (hfc : HasCompactSupport f) :
    velocityAverage β (langevinAnti Φ β (langevinSym α β f)) =ᵐ[gibbsMeasure Φ]
      (-α) • velocityAverage β (langevinAnti Φ β f) := by
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hS : ContDiff ℝ 1 (langevinSym α β f) := ContDiff.langevinSym α β (by convert hf; norm_num)
  have hSc := hfc.langevinSym α β
  have hΦ' : Continuous (∇ Φ) := hΦ.continuous_gradient one_ne_zero
  have hcont {h : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hh : ContDiff ℝ 1 h)
      (hhc : HasCompactSupport h) : Continuous (velocityAverage β (langevinAnti Φ β h)) := by
    obtain ⟨C, hC⟩ := (hhc.langevinAnti Φ β).exists_bound_of_continuous
      (hh.continuous_langevinAnti β hΦ')
    exact (hh.continuous_langevinAnti β hΦ').velocityAverage hC
  -- It suffices to test the identity against functions `g` of the position.
  refine ae_eq_of_integral_contDiff_smul_eq (hcont hS hSc).locallyIntegrable
    ((hcont hf₁ hfc).const_smul (-α)).locallyIntegrable fun g hg _ ↦ ?_
  have hg' : ContDiff ℝ 1 fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ g z.1 :=
    (hg.comp contDiff_fst).of_le (by simp)
  have htest {h : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hh : ContDiff ℝ 1 h)
      (hhc : HasCompactSupport h) :
      ∫ x, g x * velocityAverage β (langevinAnti Φ β h) x ∂gibbsMeasure Φ =
        -∫ z, h z * langevinAnti Φ β (fun w ↦ g w.1) z ∂langevinMeasure Φ β := by
    have hint : Integrable (fun z ↦ g z.1 * langevinAnti Φ β h z) (langevinMeasure Φ β) :=
      (hg'.continuous.mul (hh.continuous_langevinAnti β hΦ')).integrable_of_hasCompactSupport
        (hhc.langevinAnti Φ β).mul_left
    rw [integral_mul_langevinAnti_of_hasCompactSupport hβ hΦ hh hhc
        fun _ _ ↦ hg'.contDiffAt, neg_neg,
      ← integral_velocityAverage hint]
    simp_rw [velocityAverage_def, integral_const_mul]
  -- `A g` is linear in the velocity, so `S A g = -α A g`.
  have hAg : ContDiff ℝ 2 (langevinAnti Φ β fun w ↦ g w.1) := by
    rw [langevinAnti_comp_fst]
    exact (hg.contDiff_fderiv_apply (by simp)).neg
  have hSA : langevinSym α β (langevinAnti Φ β fun w ↦ g w.1) =
      fun z ↦ -α * langevinAnti Φ β (fun w ↦ g w.1) z :=
    langevinSym_langevinAnti_comp_fst Φ α β g
  have hsymm := integral_mul_langevinSym_comm α hβ Φ (fun _ _ ↦ hAg.contDiffAt)
    (hf.of_le (by norm_num)) hfc
  simp_rw [hSA, mul_left_comm _ (-α), integral_const_mul] at hsymm
  simp only [smul_eq_mul, Pi.smul_apply, mul_left_comm _ (-α), integral_const_mul]
  rw [htest hS hSc, htest hf₁ hfc, mul_neg, ← hsymm]
  simp_rw [mul_comm]

/-- **`P A S = -α P A`**, in weak form: for `β ≥ 0`, `Φ` of class `C¹`, `f` of class `C³` with
compact support and a continuous function `g` of the position,
`∫ A (S f) · g(x) dμ_{Φ,β} = -α ∫ A f · g(x) dμ_{Φ,β}`. -/
theorem integral_langevinAnti_langevinSym_mul_comp_fst (α : ℝ) (hβ : 0 ≤ β)
    (hΦ : ContDiff ℝ 1 Φ) {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 3 f)
    (hfc : HasCompactSupport f) (hg : Continuous g) :
    ∫ z, langevinAnti Φ β (langevinSym α β f) z * g z.1 ∂langevinMeasure Φ β =
      -α * ∫ z, langevinAnti Φ β f z * g z.1 ∂langevinMeasure Φ β := by
  have hS : ContDiff ℝ 1 (langevinSym α β f) := ContDiff.langevinSym α β (by convert hf; norm_num)
  have htest {h : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hh : ContDiff ℝ 1 h)
      (hhc : HasCompactSupport h) :
      ∫ z, langevinAnti Φ β h z * g z.1 ∂langevinMeasure Φ β =
        ∫ x, velocityAverage β (langevinAnti Φ β h) x * g x ∂gibbsMeasure Φ := by
    have hint : Integrable (fun z ↦ langevinAnti Φ β h z * g z.1) (langevinMeasure Φ β) :=
      ((hh.continuous_langevinAnti β (hΦ.continuous_gradient one_ne_zero)).mul
        (hg.comp continuous_fst)).integrable_of_hasCompactSupport (hhc.langevinAnti Φ β).mul_right
    rw [← integral_velocityAverage hint]
    simp_rw [velocityAverage_def, integral_mul_const]
  rw [htest hS (hfc.langevinSym α β), htest (hf.of_le (by norm_num)) hfc, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [velocityAverage_langevinAnti_langevinSym α hβ hΦ hf hfc] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]

end TauCeti
