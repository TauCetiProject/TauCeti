/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModelKernel
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.ExpWeighted
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Integral
import TauCeti.Analysis.Sobolev.Conformal.Regularity

/-!
# The kernel of the quadratic model on spheres with moving input ends

Let `F` be a finite-dimensional complex inner product space, with the symplectic form
`ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`) and the complex structure `i`. A sphere with
moving input ends has input ends with centers `c i` and nonzero scales `a i`, and an output end at
`∞`; it is the plane minus the centers, `U = ℂ ∖ {c i}`, and it carries the Hamiltonian
perturbation `TauCeti.Floer.puncturedSpherePerturbation`. Put on the input end `i` the quadratic
Hamiltonian `(b_i / 2) ‖y‖²` and on the output end `(b_∞ / 2) ‖y‖²`. The constant map `0` solves
the Floer equation of these data, and for slopes outside `2πℤ` its asymptotic orbits, the origin at
each end, are nondegenerate. This file proves that if `b_i ≥ -2π` on every input end and
`b_∞ ≤ 0` on the output end, the realization `D : W^{1,2}_0(U, F) → L²(U, F)`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the weight
`TauCeti.Floer.movingEndsWeight`) of the linearized operator along `0` is injective
(`TauCeti.SymplecticForm.injective_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq`).
The input discs `‖w - c i‖ < ‖a i‖ / 2` are taken pairwise disjoint and inside the disc
`‖w‖ ≤ 2 exp (2π)` on which the output datum vanishes, as for the Fredholm theory of these spheres.

The index of the operator along any member of the associativity family of the pair-of-pants
product is the index of the operator of any data with the same ends
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_movingEnds_data`), so this model
is the reference computation for that index, as the quadratic model pair of pants
(`TauCeti.SymplecticForm.injective_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq`)
is for the pair of pants, whose perturbation is the case of the two inputs `0` and `1`
(`TauCeti.Floer.puncturedSpherePerturbation_eq_pairOfPantsPerturbation`).

**Proof.** The zeroth-order coefficient of `D` is multiplication by the complex scalar
`-(∂s g + i ∂t g)` for the exponent `g = ∑ i, b_i G(s_i - 1) - b_∞ G(-s_∞ - 1)`, where `s_i` is the
longitudinal coordinate of the input end `i`, read through `w ↦ (w - c i) / a i` in the end at `0`
of the pair of pants, `s_∞` that of the end at `∞`, and `G` the primitive of the smooth transition
(`TauCeti.smoothTransitionIntegral`).

* **Kernel elements are classical solutions** of `∂s ξ + i ∂t ξ = (∂s g + i ∂t g) ξ`, with
  `∫_U ρ ‖ξ‖² < ∞` (`TauCeti.ConformalSobolev.exists_contDiffOn_ae_eq_of_ae_cauchyRiemann`).
* **They vanish.** On the output end `-g ≤ 0` since `b_∞ ≤ 0`, and near the center of the input end
  `i`, where the disjointness of the input discs leaves only its term, `e^{-2g} ≤ ‖a i‖² ρ` since
  `b_i ≥ -2π`
  (`TauCeti.Floer.exp_two_mul_neg_mul_smoothTransitionIntegral_le_inv_sq`).
  Hence `e^{-2g} ≤ (1 + ∑ i, ‖a i‖²) (1 + |w|)² ρ`, and `ξ = 0` by the vanishing theorem for
  `∂_{\bar z} ξ = (∂_{\bar z} g) ξ` in weighted `L²`
  (`TauCeti.HolomorphicFunctions.eqOn_zero_of_integrableOn_exp_mul_sq_norm_div_one_add_norm_sq`).

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  pair-of-pants product and its Fredholm theory.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the product through families of four-punctured
  spheres.
-/

public section

noncomputable section

open Complex Real Function Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace ENNReal

namespace TauCeti.SymplecticForm

open Floer ThricePuncturedSphere ThricePuncturedSphere.Puncture

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ι : Type*} [Fintype ι] {c a : ι → ℂ}

/-! ### The exponent of the model -/

/-- The center of an end of the sphere: `c i` for the input end `i`, and `0` for the output end,
whose end coordinate is centered there. -/
private def modelCenter (c : ι → ℂ) : Option ι → ℂ
  | none => 0
  | some i => c i

/-- The rate `b_e β(±s_e - 1)` at which the model perturbation is switched on along the end `e`, for
the longitudinal coordinate `s_e` of the end and the smooth transition `β`. -/
private def modelRate (c a : ι → ℂ) (b : ι → ℝ) (bout : ℝ) (w : ℂ) : Option ι → ℝ
  | none => bout * smoothTransition (-(inf.endCoord w).re - 1)
  | some i => b i * smoothTransition ((zero.endCoord ((w - c i) / a i)).re - 1)

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The perturbation of the Hamiltonians `(b_e / 2) ‖y‖²`, evaluated on a tangent vector `v`, is
`A ‖y‖²` for the scalar `A = ∑ e, (b_e β(±s_e - 1) / 2) Im ((-2π (w - p_e))⁻¹ v)`, `p_e` the center
of the end `e`. -/
private theorem puncturedSpherePerturbation_div_two_mul_norm_sq (ha : ∀ i, a i ≠ 0)
    (b : ι → ℝ) (bout : ℝ) (w v : ℂ) :
    (fun y : F ↦ puncturedSpherePerturbation c a (fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
      (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) w y v) = fun y ↦
      (∑ e, modelRate c a b bout w e / 2 *
        ((-(2 * π * (w - modelCenter c e)))⁻¹ * v).im) * ‖y‖ ^ 2 := by
  funext y
  have hin (i : ι) : inputEndPerturbation (c i) (a i) (fun _ y ↦ b i / 2 * ‖y‖ ^ 2) w y v =
      modelRate c a b bout w (some i) / 2 *
        ((-(2 * π * (w - modelCenter c (some i))))⁻¹ * v).im * ‖y‖ ^ 2 := by
    have hκ : (-(2 * π * ((w - c i) / a i - 0)))⁻¹ * ((a i)⁻¹ * v) =
        (-(2 * π * (w - c i)))⁻¹ * v := by
      have hai := ha i
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rcases eq_or_ne w (c i) with h | h
      · simp [h]
      have hwc : w - c i ≠ 0 := sub_ne_zero.2 h
      rw [sub_zero]
      field_simp
    rw [inputEndPerturbation_apply, positivePlanePerturbation_def,
      smul_apply, endAngularForm_apply, endCenter_zero, hκ, smul_eq_mul]
    simp only [modelRate, modelCenter]
    ring
  have hout : negativePlanePerturbation (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) w y v =
      modelRate c a b bout w none / 2 *
        ((-(2 * π * (w - modelCenter c none)))⁻¹ * v).im * ‖y‖ ^ 2 := by
    rw [negativePlanePerturbation_def, smul_apply, endAngularForm_apply,
      endCenter_inf, smul_eq_mul]
    simp only [modelRate, modelCenter]
    ring
  rw [puncturedSpherePerturbation_def, add_apply, sum_apply, Fintype.sum_option, add_mul,
    Finset.sum_mul, hout]
  simp only [hin]
  ring

/-- The exponent `g = ∑ i, b_i G(s_i - 1) - b_∞ G(-s_∞ - 1)` of the weight `e^{-g}` that
conjugates the model operator to the Cauchy–Riemann operator, where `s_i` is the longitudinal
coordinate of the input end `i`, `s_∞` that of the end at `∞`, and `G` the primitive of the smooth
transition vanishing on `(-∞, 0]`. -/
private def modelWeight (c a : ι → ℂ) (b : ι → ℝ) (bout : ℝ) (w : ℂ) : ℝ :=
  ∑ i, b i * smoothTransitionIntegral ((zero.endCoord ((w - c i) / a i)).re - 1) -
    bout * smoothTransitionIntegral (-(inf.endCoord w).re - 1)

/-- The derivative `∑ e, b_e β(±s_e - 1) ds_e` of the exponent `g`, where `ds_e` is the real part
of the differential `(-2π (w - p_e))⁻¹ dw` of the end coordinate. -/
private def modelSlope (c a : ι → ℂ) (b : ι → ℝ) (bout : ℝ) (w : ℂ) : ℂ →L[ℝ] ℝ :=
  ∑ e, modelRate c a b bout w e •
    (reCLM ∘L ContinuousLinearMap.mul ℝ ℂ (-(2 * π * (w - modelCenter c e)))⁻¹)

/-- The term of an input end in the exponent `g` has derivative `b_i β(s_i - 1) ds_i` away from the
center of the end. -/
private theorem hasFDerivAt_input (c a : ℂ) (ha : a ≠ 0) (b : ℝ) {w : ℂ} (hw : w ≠ c) :
    HasFDerivAt (fun w ↦ b * smoothTransitionIntegral ((zero.endCoord ((w - c) / a)).re - 1))
      ((b * smoothTransition ((zero.endCoord ((w - c) / a)).re - 1)) •
        (reCLM ∘L ContinuousLinearMap.mul ℝ ℂ (-(2 * π * (w - c)))⁻¹)) w := by
  have hw' : (w - c) / a ≠ zero.endCenter := by
    rw [endCenter_zero]
    exact div_ne_zero (sub_ne_zero.2 hw) ha
  have haff : HasFDerivAt (fun w : ℂ ↦ (w - c) / a)
      (ContinuousLinearMap.mul ℝ ℂ a⁻¹) w := by
    have h := (((hasDerivAt_id w).sub_const c).div_const a).hasFDerivAt.restrictScalars ℝ
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [div_eq_mul_inv, mul_comm]
  have hs := ((zero.hasFDerivAt_re_endCoord hw').comp w haff).sub_const 1
  have hG := hasDerivAt_smoothTransitionIntegral ((zero.endCoord ((w - c) / a)).re - 1)
  refine ((hG.comp_hasFDerivAt w hs).const_mul b).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hκ : (-(2 * π * ((w - c) / a - zero.endCenter)))⁻¹ * (a⁻¹ * v) =
      (-(2 * π * (w - c)))⁻¹ * v := by
    rw [endCenter_zero, sub_zero]
    field_simp
  simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.mul_apply', reCLM_apply, smul_eq_mul, hκ]
  ring

/-- The term of the output end in the exponent `g` has derivative `b_∞ β(-s_∞ - 1) ds_∞`. Near `0`,
where the end coordinate is singular, the term vanishes identically. -/
private theorem hasFDerivAt_output (b : ℝ) (w : ℂ) :
    HasFDerivAt (fun w ↦ -(b * smoothTransitionIntegral (-(inf.endCoord w).re - 1)))
      ((b * smoothTransition (-(inf.endCoord w).re - 1)) •
        (reCLM ∘L ContinuousLinearMap.mul ℝ ℂ (-(2 * π * (w - 0)))⁻¹)) w := by
  rcases eq_or_ne w 0 with rfl | hw
  · -- On the disc `‖w‖ < 2` the longitudinal coordinate is nonpositive, so the term vanishes.
    have hloc : (fun w ↦ -(b * smoothTransitionIntegral (-(inf.endCoord w).re - 1))) =ᶠ[𝓝 0]
        fun _ ↦ 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) two_pos] with w hw
      have hle := neg_re_endCoord_inf_le le_rfl (w := w)
        (by rw [mul_zero, Real.exp_zero, mul_one]; exact (mem_ball_zero_iff.1 hw).le)
      rw [smoothTransitionIntegral_of_nonpos (by linarith), mul_zero, neg_zero]
    refine (hasFDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hloc |>.congr_fderiv ?_
    simp
  have hw' : w ≠ inf.endCenter := by rwa [endCenter_inf]
  have hs := ((inf.hasFDerivAt_re_endCoord hw').neg).sub_const 1
  have hG := hasDerivAt_smoothTransitionIntegral (-(inf.endCoord w).re - 1)
  refine ((hG.comp_hasFDerivAt w hs).const_mul b).neg.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [endCenter_inf, neg_apply, smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.mul_apply', reCLM_apply, smul_eq_mul]
  ring

/-- Away from the centers, the exponent `g` has derivative `∑ e, b_e β(±s_e - 1) ds_e`. -/
private theorem hasFDerivAt_modelWeight (ha : ∀ i, a i ≠ 0) (b : ι → ℝ) (bout : ℝ) {w : ℂ}
    (hw : ∀ i, w ≠ c i) :
    HasFDerivAt (modelWeight c a b bout) (modelSlope c a b bout w) w := by
  have h := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    hasFDerivAt_input (c i) (a i) (ha i) (b i) (hw i)).add (hasFDerivAt_output bout w)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  · rw [modelSlope, Fintype.sum_option, add_comm]
    rfl
  · simp only [modelWeight, Pi.add_apply, sub_eq_add_neg]

/-! ### The bound on the weight -/

/-- Off the disc `‖w - c‖ < ‖a‖ / 2` of an input end, its term of the exponent vanishes. -/
private theorem smoothTransitionIntegral_input_eq_zero {c a w : ℂ} (ha : a ≠ 0)
    (hw : ‖a‖ / 2 ≤ ‖w - c‖) :
    smoothTransitionIntegral ((zero.endCoord ((w - c) / a)).re - 1) = 0 := by
  refine smoothTransitionIntegral_re_endCoord_sub_one_eq_zero (q := zero) (by decide) ?_
  rw [endCenter_zero, sub_zero, norm_div, le_div_iff₀ (norm_pos_iff.2 ha)]
  linarith

/-- **Only one input end is switched on at a time.** If the input discs `‖w - c i‖ < ‖a i‖ / 2` are
pairwise disjoint and `w` lies in the disc of the input end `i`, the terms of all the other input
ends in the exponent vanish at `w`. -/
private theorem sum_neg_mul_input_eq (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) (b : ι → ℝ) {w : ℂ} {i : ι}
    (hi : ‖w - c i‖ < ‖a i‖ / 2) :
    ∑ j, -(b j * smoothTransitionIntegral ((zero.endCoord ((w - c j) / a j)).re - 1)) =
      -(b i * smoothTransitionIntegral ((zero.endCoord ((w - c i) / a i)).re - 1)) := by
  refine Finset.sum_eq_single i (fun j _ hj ↦ ?_) fun h ↦ absurd (Finset.mem_univ i) h
  rw [smoothTransitionIntegral_input_eq_zero (ha j), mul_zero, neg_zero]
  have h := hsep hj
  have htri := norm_sub_le_norm_sub_add_norm_sub (c j) w (c i)
  rw [norm_sub_rev (c j) w] at htri
  linarith

/-- **The weight near the center of an input end.** In the disc `‖w - c i‖ < ‖a i‖ / 2` of the input
end `i`, off its center, the term `-b_i G(s_i - 1)` of `-g`, for a slope `b_i ≥ -2π`, satisfies
`e^{-2 b_i G(s_i - 1)} ≤ ‖a i‖² ρ` for the cylindrical weight `ρ = movingEndsWeight c`. -/
private theorem exp_two_mul_neg_mul_input_le (ha : ∀ i, a i ≠ 0) {b : ι → ℝ} {i : ι}
    (hb : -(2 * π) ≤ b i) {z : ℝ × ℝ} (hz : equivRealProdCLM.symm z ≠ c i)
    (hi : ‖equivRealProdCLM.symm z - c i‖ < ‖a i‖ / 2) :
    Real.exp (2 * -(b i * smoothTransitionIntegral
        ((zero.endCoord ((equivRealProdCLM.symm z - c i) / a i)).re - 1))) ≤
      ‖a i‖ ^ 2 * movingEndsWeight c z := by
  have hai := norm_pos_iff.2 (ha i)
  have hzi : (equivRealProdCLM.symm z - c i) / a i ≠ zero.endCenter := by
    rw [endCenter_zero]
    exact div_ne_zero (sub_ne_zero.2 hz) (ha i)
  have he := exp_two_mul_neg_mul_smoothTransitionIntegral_le_inv_sq (q := zero) (by decide) hb
    hzi (by rw [endCenter_zero, sub_zero, norm_div, div_lt_iff₀ hai]; linarith)
  rw [endCenter_zero, sub_zero, norm_div, div_pow, inv_div, div_eq_mul_inv] at he
  exact he.trans (mul_le_mul_of_nonneg_left (inv_norm_sub_sq_le_movingEndsWeight i z)
    (by positivity))

/-- **The weight is dominated by the cylindrical weight.** If the input discs
`‖w - c i‖ < ‖a i‖ / 2` are pairwise disjoint, `b_i ≥ -2π` on every input end and `b_∞ ≤ 0` on the
output end, then `e^{-2g} ≤ (1 + ∑ i, ‖a i‖²) (1 + |w|)² ρ(w)` off the centers, for the cylindrical
weight `ρ = movingEndsWeight c`. -/
private theorem exp_neg_two_mul_modelWeight_le (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) {b : ι → ℝ} {bout : ℝ}
    (hb : ∀ i, -(2 * π) ≤ b i) (hbout : bout ≤ 0) {z : ℝ × ℝ}
    (hz : ∀ i, equivRealProdCLM.symm z ≠ c i) :
    Real.exp (-(2 * modelWeight c a b bout (equivRealProdCLM.symm z))) ≤
      (1 + ∑ i, ‖a i‖ ^ 2) * (1 + ‖equivRealProdCLM.symm z‖) ^ 2 * movingEndsWeight c z := by
  set w := equivRealProdCLM.symm z
  have hρ0 : 0 ≤ movingEndsWeight c z := movingEndsWeight_nonneg c z
  have hw : 1 ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
  -- The output end contributes at most `0` to `-g`.
  have hg : -(2 * modelWeight c a b bout w) ≤
      2 * ∑ i, -(b i * smoothTransitionIntegral ((zero.endCoord ((w - c i) / a i)).re - 1)) := by
    have hout : 0 ≤ bout * smoothTransitionIntegral (-(inf.endCoord w).re - 1) * -1 :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hbout
        (smoothTransitionIntegral_nonneg _)) (by norm_num)
    simp only [modelWeight, Finset.sum_neg_distrib]
    linarith
  by_cases hnear : ∃ i, ‖w - c i‖ < ‖a i‖ / 2
  · -- Near the center of the input end `i` only its term remains.
    obtain ⟨i, hi⟩ := hnear
    rw [sum_neg_mul_input_eq ha hsep b hi] at hg
    have hai2 : ‖a i‖ ^ 2 ≤ 1 + ∑ j, ‖a j‖ ^ 2 :=
      (Finset.single_le_sum (f := fun j ↦ ‖a j‖ ^ 2) (fun _ _ ↦ by positivity)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    calc Real.exp (-(2 * modelWeight c a b bout w)) ≤ ‖a i‖ ^ 2 * movingEndsWeight c z :=
          (Real.exp_le_exp.2 hg).trans (exp_two_mul_neg_mul_input_le ha (hb i) (hz i) hi)
      _ ≤ (1 + ∑ j, ‖a j‖ ^ 2) * (1 * movingEndsWeight c z) := by
          rw [one_mul]
          gcongr
      _ ≤ (1 + ∑ j, ‖a j‖ ^ 2) * ((1 + ‖w‖) ^ 2 * movingEndsWeight c z) := by
          gcongr
      _ = _ := by ring
  · -- Away from every input center, `-g ≤ 0`, and `1 ≤ (1 + |w|)² ρ`.
    push Not at hnear
    have hsum : ∑ j, -(b j * smoothTransitionIntegral
        ((zero.endCoord ((w - c j) / a j)).re - 1)) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [smoothTransitionIntegral_input_eq_zero (ha j) (hnear j), mul_zero, neg_zero]
    rw [hsum, mul_zero] at hg
    have hρ1 : (1 + ‖w‖ ^ 2)⁻¹ ≤ movingEndsWeight c z := by
      rw [movingEndsWeight_apply]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
    refine (Real.exp_le_one_iff.2 hg).trans ?_
    calc (1 : ℝ) ≤ (1 + ‖w‖) ^ 2 * (1 + ‖w‖ ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div (by positivity)]
          nlinarith [norm_nonneg w]
      _ ≤ 1 * ((1 + ‖w‖) ^ 2 * movingEndsWeight c z) := by
          rw [one_mul]
          gcongr
      _ ≤ (1 + ∑ i, ‖a i‖ ^ 2) * ((1 + ‖w‖) ^ 2 * movingEndsWeight c z) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
      _ = _ := by ring

attribute [local instance] InnerProductSpace.complexToReal

/-- The sphere with moving input ends minus its output puncture, the plane minus the centers, in
the real coordinates of `ℂ`. -/
private abbrev modelDomain (c : ι → ℂ) : Set (ℝ × ℝ) :=
  {z | ∀ i, equivRealProdCLM.symm z ≠ c i}

/-! ### The data of the model operator -/

/-- The constant complex structure `i` of the model operator. -/
private abbrev modelComplexStructure : ℝ × ℝ → F → F →L[ℝ] F :=
  fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The perturbation of the Hamiltonians `(b_e / 2) ‖y‖²` on the sphere with moving input ends,
evaluated on the tangent vector `v`, in the real coordinates of `ℂ`. -/
private abbrev modelPerturbation (c a : ι → ℂ) (b : ι → ℝ) (bout : ℝ) (v : ℂ) :
    ℝ × ℝ → F → ℝ :=
  fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
    (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x v

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The model perturbation at a point of the sphere is `A ‖y‖²` for a scalar `A` depending on the
point. -/
private theorem modelPerturbation_apply (ha : ∀ i, a i ≠ 0) (b : ι → ℝ) (bout : ℝ) (v : ℂ)
    (z : ℝ × ℝ) :
    modelPerturbation (F := F) c a b bout v z = fun y ↦
      (∑ e, modelRate c a b bout (equivRealProdCLM.symm z) e / 2 *
        ((-(2 * π * (equivRealProdCLM.symm z - modelCenter c e)))⁻¹ * v).im) * ‖y‖ ^ 2 :=
  puncturedSpherePerturbation_div_two_mul_norm_sq ha b bout _ v

/-- **The zeroth-order coefficient of the model operator.** Along the constant map `0` it is
`C v = -(∂s g + i ∂t g) v`, multiplication by the complex scalar
`-∑ e, b_e β(±s_e - 1) conj (1 / (-2π (w - p_e)))`. -/
private theorem floerLinearizationCoeff_eq_modelSlope (ha : ∀ i, a i ≠ 0) (b : ι → ℝ)
    (bout : ℝ) (z : ℝ × ℝ) (v : F) :
    (imInnerSymplecticForm F).floerLinearizationCoeff modelComplexStructure
        (modelPerturbation c a b bout 1) (modelPerturbation c a b bout I) (fun _ ↦ 0) z v =
      -(modelSlope c a b bout (equivRealProdCLM.symm z) 1 • v +
        modelSlope c a b bout (equivRealProdCLM.symm z) I • (I • v)) := by
  set w := equivRealProdCLM.symm z
  -- The Hamiltonian vector fields of the two components are complex multiples of the identity.
  have hcoeff : (imInnerSymplecticForm F).floerLinearizationCoeff modelComplexStructure
        (modelPerturbation c a b bout 1) (modelPerturbation c a b bout I) (fun _ ↦ 0) z v =
      -((∑ e, ((modelRate c a b bout w e : ℝ) : ℂ) *
        (starRingEnd ℂ) ((-(2 * π * (w - modelCenter c e)))⁻¹)) • v) := by
    rw [floerLinearizationCoeff_apply, modelPerturbation_apply ha b bout 1,
      modelPerturbation_apply ha b bout I,
      hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq,
      hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq]
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_sub,
      fderiv_fun_const_smul differentiableAt_fun_id, fderiv_fun_id,
      smul_apply, ContinuousLinearMap.id_apply,
      LinearMap.coe_toContinuousLinearMap', AlmostComplexStructure.ofComplexModule_apply,
      smul_smul, ← sub_smul, ← neg_smul]
    congr 1
    have h (A B : ℂ) : -(-2 * A * I) - I * (-2 * B * I) = 2 * A * I - 2 * B := by
      linear_combination (2 * B) * I_sq
    push_cast
    rw [h, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    generalize (-(2 * (π : ℂ) * (w - modelCenter c e)))⁻¹ = κ
    apply Complex.ext <;> simp <;> ring
  rw [hcoeff, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
  congr 2
  simp only [modelSlope, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.mul_apply',
    reCLM_apply, smul_eq_mul]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  generalize (-(2 * (π : ℂ) * (w - modelCenter c e)))⁻¹ = κ
  apply Complex.ext <;> simp

/-- The constant map `0` is a solution for the model data: its perturbed derivative vanishes. -/
private theorem perturbedFDeriv_model (ha : ∀ i, a i ≠ 0) (b : ι → ℝ) (bout : ℝ) (z : ℝ × ℝ) :
    (imInnerSymplecticForm F).perturbedFDeriv (modelPerturbation c a b bout 1)
      (modelPerturbation c a b bout I) (fun _ ↦ 0) z = 0 := by
  rw [perturbedFDeriv_fun_const, neg_eq_zero]
  ext <;> simp [hamiltonianOneForm_apply, modelPerturbation_apply ha]

/-- The coefficient field of the quadratic model operator on conformal jets is essentially
bounded. -/
private theorem memLp_floerConformalJetCoeff_model (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (b : ι → ℝ) (bout : ℝ) :
    MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff (movingEndsWeight c)
      modelComplexStructure (modelPerturbation c a b bout 1) (modelPerturbation c a b bout I)
      (fun _ ↦ 0)) ∞ (volume.restrict {z | ∀ i, equivRealProdCLM.symm z ≠ c i}) := by
  have hHs (i : ι) : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ b i / 2 * ‖y‖ ^ 2) :=
    contDiff_uncurry_div_two_mul_norm_sq ℂ (c := fun _ : ℝ ↦ b i) contDiff_const
  have hHouts : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ bout / 2 * ‖y‖ ^ 2) :=
    contDiff_uncurry_div_two_mul_norm_sq ℂ (c := fun _ : ℝ ↦ bout) contDiff_const
  have hδ (k : ℝ) (φ : ℝ × ℝ → ℝ × ℝ) (ζ : ℝ × ℝ) :
      sliceDefect (fun _ ↦ (imInnerSymplecticForm F).hamiltonianVectorField
        fun y ↦ k * ‖y‖ ^ 2) ((fun _ ↦ (0 : F)) ∘ φ) ζ = 0 := by
    simp [sliceDefect_def, Function.comp_def]
  refine memLp_floerConformalJetCoeff_of_movingEnds (imInnerSymplecticForm F)
    (H := fun i _ y ↦ b i / 2 * ‖y‖ ^ 2) (Hout := fun _ y ↦ bout / 2 * ‖y‖ ^ 2)
    (fun _ _ ↦ rfl) hHs (fun _ ↦ rfl) hHouts ha hsep hout (x := fun _ _ ↦ 0)
    (fun _ ↦ continuousOn_const) (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (fun _ ↦ contDiff_const) (xout := fun _ ↦ 0) continuousOn_const
    (Jout := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ contDiffAt_const)
    (fun z hz ↦ contDiffAt_uncurry_puncturedSpherePerturbation (fun _ _ ↦ rfl) hHs
      (fun _ ↦ rfl) hHouts ha hz 0 1)
    (fun z hz ↦ contDiffAt_uncurry_puncturedSpherePerturbation (fun _ _ ↦ rfl) hHs
      (fun _ ↦ rfl) hHouts ha hz 0 I) (fun _ _ ↦ contDiffAt_const) ?_ ?_
    (fun _ ↦ tendsto_const_nhds.tendstoUniformlyOn_const _) ?_
    (tendsto_const_nhds.tendstoUniformlyOn_const _) ?_
  · intro i ζ _
    rw [perturbedFDeriv_model ha, ContinuousLinearMap.toLinearMap_zero]
    exact isComplexLinearMap_zero _ _
  · intro ζ _
    rw [perturbedFDeriv_model ha, ContinuousLinearMap.toLinearMap_zero]
    exact isComplexLinearMap_zero _ _
  · intro i
    simp only [hδ]
    exact tendsto_const_nhds.tendstoUniformlyOn_const _
  · have hneg : (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField
        fun y ↦ -(fun (_ : ℝ) (y : F) ↦ bout / 2 * ‖y‖ ^ 2) (-t) y) = fun _ ↦
        (imInnerSymplecticForm F).hamiltonianVectorField fun y ↦ -(bout / 2) * ‖y‖ ^ 2 := by
      funext t
      congr 1
      funext y
      ring
    simp only [hneg, hδ]
    exact tendsto_const_nhds.tendstoUniformlyOn_const _

/-! ### Kernel elements -/

/-- **Kernel elements are classical solutions.** An element `x = (√ρ ξ, ξ_s, ξ_t)` of the kernel
of the model operator has a representative of `ξ` which is `C¹` off the centers and solves
`∂s ξ + i ∂t ξ = (∂s g + i ∂t g) ξ` there
(`TauCeti.ConformalSobolev.exists_contDiffOn_ae_eq_of_ae_cauchyRiemann`). -/
private theorem exists_contDiffOn_ae_eq_of_modelOperator_eq_zero (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (b : ι → ℝ) (bout : ℝ)
    {x : ConformalSobolev.H1 F (modelDomain c)
      (movingEndsWeight c)}
    (hx : (imInnerSymplecticForm F).floerConformalSobolevOperator
      (modelDomain c) (movingEndsWeight c)
      modelComplexStructure (modelPerturbation c a b bout 1) (modelPerturbation c a b bout I)
      (fun _ ↦ 0) x = 0) :
    ∃ ξ : ℝ × ℝ → F, ContDiffOn ℝ 1 ξ (modelDomain c) ∧
      (fun z ↦ (√(movingEndsWeight c z))⁻¹ • ((x : Lp (F × F × F) 2
        (volume.restrict (modelDomain c))) z).1) =ᵐ[
          volume.restrict (modelDomain c)] ξ ∧
      ∀ z ∈ (modelDomain c),
        fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1) =
          modelSlope c a b bout (equivRealProdCLM.symm z) 1 • ξ z +
            modelSlope c a b bout (equivRealProdCLM.symm z) I • (I • ξ z) := by
  have hHs (i : ι) : ContDiff ℝ 3 (uncurry fun (_ : ℝ) (y : F) ↦ b i / 2 * ‖y‖ ^ 2) :=
    contDiff_uncurry_div_two_mul_norm_sq ℂ (c := fun _ : ℝ ↦ b i) contDiff_const
  have hHouts : ContDiff ℝ 3 (uncurry fun (_ : ℝ) (y : F) ↦ bout / 2 * ‖y‖ ^ 2) :=
    contDiff_uncurry_div_two_mul_norm_sq ℂ (c := fun _ : ℝ ↦ bout) contDiff_const
  -- The zeroth-order part `C` of the operator is smooth off the centers.
  have hC : ContDiffOn ℝ 1 ((imInnerSymplecticForm F).floerLinearizationCoeff
      modelComplexStructure (modelPerturbation c a b bout 1) (modelPerturbation c a b bout I)
      (fun _ ↦ 0)) (modelDomain c) := fun z hz ↦
    ((imInnerSymplecticForm F).contDiffAt_floerLinearizationCoeff (n := 1) contDiffAt_const
      ((contDiffAt_uncurry_puncturedSpherePerturbation (fun _ _ ↦ rfl) hHs (fun _ ↦ rfl) hHouts
        ha hz (0 : F) 1).of_le (by norm_num))
      ((contDiffAt_uncurry_puncturedSpherePerturbation (fun _ _ ↦ rfl) hHs (fun _ ↦ rfl) hHouts
        ha hz (0 : F) I).of_le (by norm_num))
      contDiffAt_const).contDiffWithinAt
  -- `D x = 0` is the weak equation `ξ_s + i ξ_t + C ξ = 0`.
  have hCR : ∀ᵐ z ∂(volume.restrict (modelDomain c)),
      ((x : Lp (F × F × F) 2 (volume.restrict (modelDomain c))) z).2.1 +
        modelComplexStructure z 0 ((x : Lp (F × F × F) 2 (volume.restrict (modelDomain c))) z).2.2 +
        (imInnerSymplecticForm F).floerLinearizationCoeff modelComplexStructure
          (modelPerturbation c a b bout 1) (modelPerturbation c a b bout I) (fun _ ↦ 0) z
          ((√(movingEndsWeight c z))⁻¹ •
            ((x : Lp (F × F × F) 2 (volume.restrict (modelDomain c))) z).1) = 0 := by
    have h := (imInnerSymplecticForm F).coeFn_floerConformalSobolevOperator
      (memLp_floerConformalJetCoeff_model ha hsep hout b bout) x
    rw [hx] at h
    filter_upwards [h.symm.trans (Lp.coeFn_zero F 2 (volume.restrict (modelDomain c)))] with z hz
    rw [floerConformalJetCoeff_apply] at hz
    rw [map_smul]
    exact hz
  obtain ⟨ξ, hξ, hξae, hD⟩ := ConformalSobolev.exists_contDiffOn_ae_eq_of_ae_cauchyRiemann
    (isWeight_movingEndsWeight c) x.property le_rfl (J := fun _ ↦ modelComplexStructure 0 0)
    contDiffOn_const hC
    (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toContinuousLinearMap_mul_self) hCR
  refine ⟨ξ, hξ, hξae, fun z hz ↦ ?_⟩
  have h := hD z hz
  rw [floerLinearizationCoeff_eq_modelSlope ha] at h
  simp only [LinearMap.coe_toContinuousLinearMap', AlmostComplexStructure.ofComplexModule_apply]
    at h
  linear_combination (norm := module) h

omit [FiniteDimensional ℂ F] in
/-- **Square-integrable kernel fields vanish.** A `C¹` field off the centers, square integrable for
the cylindrical weight and solving `∂s ξ + i ∂t ξ = (∂s g + i ∂t g) ξ` for the quadratic model with
`b_i ≥ -2π` on the input ends and `b_∞ ≤ 0` on the output end, vanishes off the centers: the
weighted field `e^{-g} ξ` is holomorphic, and square integrable for the weight `(1 + |w|)⁻²` by
`exp_neg_two_mul_modelWeight_le`. -/
private theorem eqOn_zero_of_modelSlope (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) {b : ι → ℝ} {bout : ℝ}
    (hb : ∀ i, -(2 * π) ≤ b i) (hbout : bout ≤ 0) {ξ : ℝ × ℝ → F}
    (hξ : ContDiffOn ℝ 1 ξ (modelDomain c))
    (hD : ∀ z ∈ modelDomain c, fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1) =
      modelSlope c a b bout (equivRealProdCLM.symm z) 1 • ξ z +
        modelSlope c a b bout (equivRealProdCLM.symm z) I • (I • ξ z))
    (hi : IntegrableOn (fun z ↦ movingEndsWeight c z * ‖ξ z‖ ^ 2) (modelDomain c)) :
    EqOn ξ 0 (modelDomain c) := by
  have hρ := isWeight_movingEndsWeight c
  have hU : modelDomain c = equivRealProdCLM.symm ⁻¹' (Set.range c)ᶜ := by
    ext z
    simp [eq_comm]
  have hg : ContinuousOn (fun z ↦ modelWeight c a b bout (equivRealProdCLM.symm z))
      (modelDomain c) := fun z hz ↦ ((hasFDerivAt_modelWeight ha b bout hz).continuousAt.comp
    equivRealProdCLM.symm.continuous.continuousAt).continuousWithinAt
  set K := 1 + ∑ i, ‖a i‖ ^ 2
  rw [hU]
  refine HolomorphicFunctions.eqOn_zero_preimage_of_integrableOn_exp_mul_sq_norm_div_one_add_norm_sq
    (Set.finite_range c)
    (fun w hw ↦ hasFDerivAt_modelWeight ha b bout fun i h ↦ hw ⟨i, h.symm⟩)
    (fun z hz ↦ (hξ.contDiffAt (hρ.isOpen.mem_nhds fun i h ↦ hz ⟨i, h.symm⟩)).differentiableAt
      one_ne_zero)
    (fun z hz ↦ hD z fun i h ↦ hz ⟨i, h.symm⟩) ?_
  rw [← hU]
  -- `e^{-2g} ‖ξ‖² / (1 + |w|)² ≤ K ρ ‖ξ‖²` off the centers.
  have hden : ContinuousOn (fun z : ℝ × ℝ ↦ (1 + ‖equivRealProdCLM.symm z‖) ^ 2) (modelDomain c) :=
    (by fun_prop : Continuous fun z : ℝ × ℝ ↦ (1 + ‖equivRealProdCLM.symm z‖) ^ 2).continuousOn
  refine (hi.const_mul K).mono' ((((hg.const_mul 2).neg.rexp.mul
    (hξ.continuousOn.norm.pow 2)).div hden fun _ _ ↦ by positivity).aestronglyMeasurable
      hρ.isOpen.measurableSet) ?_
  refine (ae_restrict_iff' hρ.isOpen.measurableSet).2 (Eventually.of_forall fun z hz ↦ ?_)
  have hb' := exp_neg_two_mul_modelWeight_le ha hsep hb hbout hz
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  calc Real.exp (-(2 * modelWeight c a b bout (equivRealProdCLM.symm z))) * ‖ξ z‖ ^ 2
      ≤ K * (1 + ‖equivRealProdCLM.symm z‖) ^ 2 * movingEndsWeight c z * ‖ξ z‖ ^ 2 := by
        gcongr
    _ = K * (movingEndsWeight c z * ‖ξ z‖ ^ 2) * (1 + ‖equivRealProdCLM.symm z‖) ^ 2 := by
        ring

/-! ### The model operator -/

/-- **The kernel of the quadratic model on a sphere with moving input ends vanishes.** Let `F` be a
finite-dimensional complex inner product space with the symplectic form `Im ⟪·, ·⟫` and the complex
structure `i`. Let the input ends have nonzero scales `a i`, with pairwise disjoint discs
`‖w - c i‖ < ‖a i‖ / 2` inside the disc `‖w‖ ≤ 2 exp (2π)`. If `b_i ≥ -2π` on every input end and
`b_∞ ≤ 0` on the output end, the realization `D : W^{1,2}_0(U, F) → L²(U, F)`, `U = ℂ ∖ {c i}`, of
the linearized operator of the perturbation `TauCeti.Floer.puncturedSpherePerturbation` of the
Hamiltonians `(b_i / 2) ‖y‖²` and `(b_∞ / 2) ‖y‖²`, along the constant map `0`, is injective. -/
theorem injective_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {b : ι → ℝ} {bout : ℝ}
    (hb : ∀ i, -(2 * π) ≤ b i) (hbout : bout ≤ 0) :
    Injective ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)) := by
  set U := {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}
  have hρ := isWeight_movingEndsWeight c
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨ξ, hξ, hξae, hD⟩ :=
    exists_contDiffOn_ae_eq_of_modelOperator_eq_zero ha hsep hout b bout hx
  set X : Lp (F × F × F) 2 (volume.restrict U) := x.val
  have hX1 : MemLp (fun z ↦ (X z).1) 2 (volume.restrict U) :=
    (ContinuousLinearMap.fst ℝ F (F × F)).comp_memLp' (Lp.memLp X)
  -- `x₁ = √ρ ξ` almost everywhere on `U`.
  have hX1ξ := ConformalSobolev.fst_ae_eq_sqrt_smul_of_ae_eq hρ hξae
  -- So `∫_U ρ ‖ξ‖² = ‖x₁‖² < ∞`.
  have hi : IntegrableOn (fun z ↦ movingEndsWeight c z * ‖ξ z‖ ^ 2) U := by
    refine ((memLp_two_iff_integrable_sq_norm hX1.aestronglyMeasurable).1 hX1).congr ?_
    filter_upwards [hX1ξ, ae_restrict_mem hρ.isOpen.measurableSet] with z hz hzU
    rw [hz, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hρ.pos z hzU).le]
  have hξ0 := eqOn_zero_of_modelSlope ha hsep hb hbout hξ hD hi
  -- The weighted value of `x` vanishes, hence so does `x`.
  refine ConformalSobolev.weightedValueL_injective hρ ?_
  rw [map_zero]
  refine Lp.ext ?_
  filter_upwards [ConformalSobolev.coeFn_weightedValueL x, Lp.coeFn_zero F 2 _, hX1ξ,
    ae_restrict_mem hρ.isOpen.measurableSet] with z h₁ h₂ h₃ hzU
  rw [h₁, h₂, h₃, hξ0 hzU]
  simp

end TauCeti.SymplecticForm
