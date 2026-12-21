/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
import TauCeti.Geometry.Symplectic.Floer.Linearization.Quadratic
import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Covector
import TauCeti.Analysis.Complex.ThricePuncturedSphere.End.SmoothTransition
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Integral
import TauCeti.MeasureTheory.Function.L2Space.InnerSL

/-!
# The quadratic model on spheres with moving input ends is onto

Let `F` be a finite-dimensional complex inner product space, with the symplectic form
`ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`) and the complex structure `i`. A sphere with
moving input ends has input ends with centers `c i` and nonzero scales `a i`, and an output end at
`∞`; it is the plane minus the centers, `U = ℂ ∖ {c i}`, and it carries the Hamiltonian
perturbation `TauCeti.Floer.puncturedSpherePerturbation`. Put on the input end `i` the quadratic
Hamiltonian `(b_i / 2) ‖y‖²` and on the output end `(b_∞ / 2) ‖y‖²`. The constant map `0` solves
the Floer equation of these data. The input discs `‖w - c i‖ < ‖a i‖ / 2` are taken pairwise
disjoint and inside the disc `‖w‖ ≤ 2 exp (2π)` on which the output datum vanishes, as for the
Fredholm theory of these spheres. This file studies the realization
`D : W^{1,2}_0(U, F) → L²(U, F)` (`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the
weight `TauCeti.Floer.movingEndsWeight`) of the linearized operator along `0`.

These results are in the namespace `TauCeti.SymplecticForm`.

* **Fredholm.** If no slope lies in `2πℤ`, so that the origin is a nondegenerate one-periodic
  orbit at every end, `D` is Fredholm
  (`isFredholm_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq`).
* **The cokernel vanishes.** If `b_i ≤ 0` on every input end and `b_∞ ≥ -2π` on the output end,
  the range of `D` is dense
  (`denseRange_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq`), so for slopes also
  outside `2πℤ` the operator is onto
  (`surjective_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq`) and its index is the
  dimension of its kernel.

The index of the operator along any member of the associativity family of the pair-of-pants
product is the index of the operator of any data with the same ends
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_movingEnds_data`), so this model
is the reference computation for that index, as the quadratic model pair of pants
(`TauCeti.SymplecticForm.surjective_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq`)
is for the pair of pants, whose perturbation is the case of the two inputs `0` and `1`
(`TauCeti.Floer.puncturedSpherePerturbation_eq_pairOfPantsPerturbation`).

**Proof of the vanishing.** An element of `L²` orthogonal to the range of `D` is a covector field
`η` on `U`, of class `C²`, annihilated by the formal adjoint `D^*`
(`TauCeti.SymplecticForm.exists_contDiffOn_ae_eq_forall_floerLinearizationAdjoint_eq_zero`). The
zeroth-order coefficient of `D` is multiplication by the complex scalar `-(∂s g + i ∂t g)` for the
exponent `g = ∑ i, b_i G(s_i - 1) - b_∞ G(-s_∞ - 1)`, where `s_i` is the longitudinal coordinate of
the input end `i`, read through `w ↦ (w - c i) / a i` in the end at `0` of the pair of pants,
`s_∞` that of the end at `∞`, and `G` the primitive of the smooth transition
(`TauCeti.smoothTransitionIntegral`). So the weighted field `e^g η` satisfies the Cauchy–Riemann
equation on `U`. On the input ends `b_i G(s_i - 1) ≤ 0`, since `b_i ≤ 0`, and the output term is at
most `log (1 + |w|)`, since `b_∞ ≥ -2π`
(`TauCeti.ThricePuncturedSphere.Puncture.neg_mul_smoothTransitionIntegral_endCoord_inf_le_log`);
so `η = 0` by Liouville's theorem in weighted `L²` for such covector fields
(`TauCeti.HolomorphicFunctions.eqOn_zero_preimage_of_integrableOn_sq_norm_of_le_log`).

The kernel of `D`, which then determines its index, vanishes when `b_i ≥ -2π` and `b_∞ ≤ 0`
(`TauCeti.SymplecticForm.injective_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq`);
the resulting index, `0` for slopes in `(-2π, 0)`, and its transport to all data with these ends are
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Index`.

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
open scoped Topology InnerProductSpace ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer ThricePuncturedSphere ThricePuncturedSphere.Puncture

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ι : Type*} [Fintype ι] {c a : ι → ℂ}

/-! ### The exponent of the model -/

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
        ((-(2 * π * (w - movingEndCenter c e)))⁻¹ * v).im) * ‖y‖ ^ 2 := by
  funext y
  have hin (i : ι) : inputEndPerturbation (c i) (a i) (fun _ y ↦ b i / 2 * ‖y‖ ^ 2) w y v =
      modelRate c a b bout w (some i) / 2 *
        ((-(2 * π * (w - movingEndCenter c (some i))))⁻¹ * v).im * ‖y‖ ^ 2 := by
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
    simp only [modelRate, movingEndCenter_some]
    ring
  have hout : negativePlanePerturbation (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) w y v =
      modelRate c a b bout w none / 2 *
        ((-(2 * π * (w - movingEndCenter c none)))⁻¹ * v).im * ‖y‖ ^ 2 := by
    rw [negativePlanePerturbation_def, smul_apply, endAngularForm_apply,
      endCenter_inf, smul_eq_mul]
    simp only [modelRate, movingEndCenter_none]
    ring
  rw [puncturedSpherePerturbation_def, add_apply, sum_apply, Fintype.sum_option, add_mul,
    Finset.sum_mul, hout]
  simp only [hin]
  ring

/-- The exponent `g = ∑ i, b_i G(s_i - 1) - b_∞ G(-s_∞ - 1)` of the weight `e^g` that conjugates
the formal adjoint of the model operator to the Cauchy–Riemann operator, where `s_i` is the
longitudinal coordinate of the input end `i`, `s_∞` that of the end at `∞`, and `G` the primitive
of the smooth transition vanishing on `(-∞, 0]`. -/
private def modelWeight (c a : ι → ℂ) (b : ι → ℝ) (bout : ℝ) (w : ℂ) : ℝ :=
  ∑ i, b i * smoothTransitionIntegral ((zero.endCoord ((w - c i) / a i)).re - 1) -
    bout * smoothTransitionIntegral (-(inf.endCoord w).re - 1)

/-- The derivative `∑ e, b_e β(±s_e - 1) ds_e` of the exponent `g`, where `ds_e` is the real part
of the differential `(-2π (w - p_e))⁻¹ dw` of the end coordinate. -/
private def modelSlope (c a : ι → ℂ) (b : ι → ℝ) (bout : ℝ) (w : ℂ) : ℂ →L[ℝ] ℝ :=
  ∑ e, modelRate c a b bout w e •
    (reCLM ∘L ContinuousLinearMap.mul ℝ ℂ (-(2 * π * (w - movingEndCenter c e)))⁻¹)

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
    simp only [modelRate, movingEndCenter_none, movingEndCenter_some]
  · simp only [modelWeight, Pi.add_apply, sub_eq_add_neg]

/-- **The weight on the input ends and at the output end.** If `b_i ≤ 0` on every input end and
`b_∞ ≥ -2π` on the output end, then `g ≤ log (1 + |w|)`. -/
private theorem modelWeight_le_log {b : ι → ℝ} {bout : ℝ} (hb : ∀ i, b i ≤ 0)
    (hbout : -(2 * π) ≤ bout) (w : ℂ) : modelWeight c a b bout w ≤ Real.log (1 + ‖w‖) := by
  -- The input ends contribute at most `0`, the output end at most `log (1 + |w|)`.
  have hin : ∑ i, b i * smoothTransitionIntegral ((zero.endCoord ((w - c i) / a i)).re - 1) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonpos_of_nonneg (hb i) (smoothTransitionIntegral_nonneg _)
  have := neg_mul_smoothTransitionIntegral_endCoord_inf_le_log hbout w
  rw [modelWeight]
  linarith

attribute [local instance] InnerProductSpace.complexToReal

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
        ((-(2 * π * (equivRealProdCLM.symm z - movingEndCenter c e)))⁻¹ * v).im) * ‖y‖ ^ 2 :=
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
  rw [floerLinearizationCoeff_mul_norm_sq (modelPerturbation_apply ha b bout 1 z)
    (modelPerturbation_apply ha b bout I z), sub_eq_add_neg, ← neg_smul]
  congr 3 <;>
  simp only [modelSlope, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.mul_apply',
    reCLM_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib] <;>
  refine Finset.sum_congr rfl fun e _ ↦ ?_ <;>
  simp <;> ring

/-- The constant map `0` is a solution for the model data: its perturbed derivative vanishes. -/
private theorem perturbedFDeriv_model (ha : ∀ i, a i ≠ 0) (b : ι → ℝ) (bout : ℝ) (z : ℝ × ℝ) :
    (imInnerSymplecticForm F).perturbedFDeriv (modelPerturbation c a b bout 1)
      (modelPerturbation c a b bout I) (fun _ ↦ 0) z = 0 := by
  rw [perturbedFDeriv_fun_const, neg_eq_zero]
  ext <;> simp [hamiltonianOneForm_apply, modelPerturbation_apply ha]

/-- A map vanishing near a point solves there the Floer equation of the perturbation
`TauCeti.Floer.puncturedSpherePerturbation` of the Hamiltonians `(b_i / 2) ‖y‖²` and
`(b_∞ / 2) ‖y‖²`, for the complex structure `i`, as the constant map `0` does. -/
theorem isComplexLinearMap_perturbedFDeriv_movingEnds_div_two_mul_norm_sq_of_eventuallyEq_zero
    (ha : ∀ i, a i ≠ 0) (b : ι → ℝ) (bout : ℝ) {u : ℝ × ℝ → F} {z : ℝ × ℝ}
    (h : u =ᶠ[𝓝 z] fun _ ↦ 0) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.ofComplexModule F)
      ((imInnerSymplecticForm F).perturbedFDeriv
        (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
          (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
          (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
        u z : ℝ × ℝ →ₗ[ℝ] F) := by
  rw [perturbedFDeriv_congr_of_eventuallyEq _ _ _ h, perturbedFDeriv_model ha,
    ContinuousLinearMap.toLinearMap_zero]
  exact isComplexLinearMap_zero _ _

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The Hamiltonian `H'(t, y) = -H_∞(-t, y)` of the output end, read in its positive end chart, is
`-(b_∞ / 2) ‖y‖²`. -/
private theorem neg_div_two_mul_norm_sq_output (bout : ℝ) :
    (fun t (y : F) ↦ -(fun (_ : ℝ) (y : F) ↦ bout / 2 * ‖y‖ ^ 2) (-t) y) =
      fun _ y ↦ -(bout / 2) * ‖y‖ ^ 2 := by
  funext t y
  ring

omit [FiniteDimensional ℂ F] in
/-- The quadratic Hamiltonians are jointly smooth in time and space. -/
private theorem contDiff_uncurry_model (b : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (uncurry fun (_ : ℝ) (y : F) ↦ b / 2 * ‖y‖ ^ 2) :=
  contDiff_uncurry_div_two_mul_norm_sq ℂ (c := fun _ : ℝ ↦ b) contDiff_const

omit [Fintype ι] in
/-- The end data of the quadratic model: for slopes outside `2πℤ` the origin is a nondegenerate
fixed point of the time-one map of `(b_i / 2) ‖y‖²` on every input end, and of the Hamiltonian
`H'(t, y) = -(b_∞ / 2) ‖y‖²` of the output end read in its positive end chart, whose constant orbit
`0` it is; the suspensions of these Hamiltonians are Lipschitz. -/
theorem exists_endData_movingEnds_div_two_mul_norm_sq {b : ι → ℝ} {bout : ℝ}
    (hb' : ∀ i (k : ℤ), b i ≠ 2 * π * k) (hbout' : ∀ k : ℤ, bout ≠ 2 * π * k) :
    (∃ L : ι → ℝ≥0, ∃ hX : ∀ i, LipschitzWith (L i)
        ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
          fun (_ : ℝ) (y : F) ↦ b i / 2 * ‖y‖ ^ 2),
      ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, F) ((imInnerSymplecticForm F).timeDependentHamiltonianFlow
        (fun (_ : ℝ) (y : F) ↦ b i / 2 * ‖y‖ ^ 2) (hX i) 0 1) 0) ∧
    (∃ Lout : ℝ≥0, ∃ hXout : LipschitzWith Lout
        ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
          fun (t : ℝ) (y : F) ↦ -(fun (_ : ℝ) (y : F) ↦ bout / 2 * ‖y‖ ^ 2) (-t) y),
      IsNondegenerateFixedPt 𝓘(ℝ, F) ((imInnerSymplecticForm F).timeDependentHamiltonianFlow
        (fun (t : ℝ) (y : F) ↦ -(fun (_ : ℝ) (y : F) ↦ bout / 2 * ‖y‖ ^ 2) (-t) y) hXout 0 1) 0) ∧
    ∀ t, HasDerivAt (fun _ ↦ (0 : F)) ((imInnerSymplecticForm F).hamiltonianVectorField
      (fun y ↦ -(fun (_ : ℝ) (y : F) ↦ bout / 2 * ‖y‖ ^ 2) (-t) y) 0) t := by
  have hX (i : ι) := lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq (G := F) (b i / 2)
  have hXout := lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq (G := F) (-(bout / 2))
  refine ⟨⟨_, hX, fun i ↦ isNondegenerateFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_zero _
    (hX i) (s := 0) (t := 1) fun m hm ↦ hb' i m (by linarith)⟩, ?_, fun t ↦ ?_⟩
  · rw [neg_div_two_mul_norm_sq_output]
    exact ⟨_, hXout, isNondegenerateFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_zero _ hXout
      (s := 0) (t := 1) fun m hm ↦ hbout' (-m) (by push_cast; linarith)⟩
  · simpa only [← neg_mul] using
      hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq (G := F) (-(bout / 2)) t

omit [FiniteDimensional ℂ F] in
/-- The perturbation `TauCeti.Floer.puncturedSpherePerturbation` of the quadratic Hamiltonians
`(b_i / 2) ‖y‖²` and `(b_∞ / 2) ‖y‖²`, evaluated on a tangent vector `v`, is smooth off the
centers, jointly in the point of the plane and the target point. -/
theorem contDiffAt_uncurry_puncturedSpherePerturbation_div_two_mul_norm_sq (ha : ∀ i, a i ≠ 0)
    (b : ι → ℝ) (bout : ℝ) (v : ℂ) {n : ℕ∞} {z : ℝ × ℝ}
    (hz : z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}) (x : F) :
    ContDiffAt ℝ n (uncurry fun z x ↦ puncturedSpherePerturbation c a
      (fun i _ y ↦ b i / 2 * ‖y‖ ^ 2) (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x v)
      (z, x) :=
  contDiffAt_uncurry_puncturedSpherePerturbation (fun _ _ ↦ rfl)
    (fun i ↦ contDiff_uncurry_model (b i)) (fun _ ↦ rfl) (contDiff_uncurry_model bout) ha hz x v

/-- **The coefficient field of the quadratic model operator is essentially bounded.** Let the
input ends have nonzero scales `a i`, with pairwise disjoint discs `‖w - c i‖ < ‖a i‖ / 2` inside
the disc `‖w‖ ≤ 2 exp (2π)`. Along the constant map `0`, the coefficient field on conformal jets of
the linearized operator of the perturbation `TauCeti.Floer.puncturedSpherePerturbation` of the
Hamiltonians `(b_i / 2) ‖y‖²` and `(b_∞ / 2) ‖y‖²`, with the complex structure `i`, is essentially
bounded on `U = ℂ ∖ {c i}`, for any slopes. -/
theorem memLp_floerConformalJetCoeff_movingEnds_div_two_mul_norm_sq (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (b : ι → ℝ) (bout : ℝ) :
    MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)) ∞ (volume.restrict {z | ∀ i, equivRealProdCLM.symm z ≠ c i}) := by
  -- The constant map `0` has vanishing slice defect for every quadratic Hamiltonian.
  have hdef (k : ℝ) := sliceDefect_comp_snd_eq_zero
    (hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq (G := F) k)
  refine memLp_floerConformalJetCoeff_of_movingEnds (imInnerSymplecticForm F) (R₁ := 2)
    (H := fun i _ y ↦ b i / 2 * ‖y‖ ^ 2) (Hout := fun _ y ↦ bout / 2 * ‖y‖ ^ 2)
    (fun _ _ ↦ rfl) (fun i ↦ contDiff_uncurry_model (b i)) (fun _ ↦ rfl)
    (contDiff_uncurry_model bout) ha hsep hout (x := fun _ _ ↦ 0)
    (fun _ ↦ continuousOn_const) (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (fun _ ↦ contDiff_const) (xout := fun _ ↦ 0) continuousOn_const
    (Jout := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ contDiffAt_const)
    (fun z hz ↦ contDiffAt_uncurry_puncturedSpherePerturbation_div_two_mul_norm_sq ha b
        bout 1 hz 0)
    (fun z hz ↦ contDiffAt_uncurry_puncturedSpherePerturbation_div_two_mul_norm_sq ha b
        bout I hz 0)
    (fun _ _ ↦ contDiffAt_const) (fun _ ζ _ ↦
      isComplexLinearMap_perturbedFDeriv_movingEnds_div_two_mul_norm_sq_of_eventuallyEq_zero ha b
        bout EventuallyEq.rfl)
    (fun ζ _ ↦
      isComplexLinearMap_perturbedFDeriv_movingEnds_div_two_mul_norm_sq_of_eventuallyEq_zero ha b
        bout EventuallyEq.rfl)
    (fun _ ↦ tendsto_const_nhds.tendstoUniformlyOn_const _) ?_
    (tendsto_const_nhds.tendstoUniformlyOn_const _) ?_
  · intro i
    simp only [Function.comp_def, hdef, Pi.zero_apply]
    exact tendsto_const_nhds.tendstoUniformlyOn_const _
  · simp only [← neg_mul, Function.comp_def, hdef, Pi.zero_apply]
    exact tendsto_const_nhds.tendstoUniformlyOn_const _

/-! ### The cokernel of the model operator -/

/-- **Square-integrable cokernel fields vanish.** A differentiable covector field off the
centers, square integrable there and annihilated by the formal adjoint of the quadratic model
operator with `b_i ≤ 0` on the input ends and `b_∞ ≥ -2π` on the output end, vanishes off the
centers. -/
private theorem eqOn_zero_of_floerLinearizationAdjoint_model_eq_zero (ha : ∀ i, a i ≠ 0)
    {b : ι → ℝ} {bout : ℝ} (hb : ∀ i, b i ≤ 0) (hbout : -(2 * π) ≤ bout)
    {η : ℝ × ℝ → F →L[ℝ] ℝ}
    (hη : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}, DifferentiableAt ℝ η z)
    (hD : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i},
      (imInnerSymplecticForm F).floerLinearizationAdjoint modelComplexStructure
        (modelPerturbation c a b bout 1) (modelPerturbation c a b bout I) (fun _ ↦ 0) η z = 0)
    (hi : IntegrableOn (fun z ↦ ‖η z‖ ^ 2) {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}) :
    EqOn η 0 {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} := by
  have hU : {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} =
      equivRealProdCLM.symm ⁻¹' (Set.range c)ᶜ := by
    ext z
    simp [eq_comm]
  have hw (w : ℂ) (hw : w ∉ Set.range c) : ∀ i, w ≠ c i := fun i h ↦ hw ⟨i, h.symm⟩
  rw [hU] at hη hD hi ⊢
  exact HolomorphicFunctions.eqOn_zero_preimage_of_integrableOn_sq_norm_of_le_log
    (Set.finite_range c) (fun w hw' ↦ hasFDerivAt_modelWeight ha b bout (hw w hw')) hη
    (fun z hz ↦ cauchyRiemann_of_floerLinearizationAdjoint_eq_zero _ (hη z hz)
      (floerLinearizationCoeff_eq_modelSlope ha b bout z) (hD z hz))
    (fun w _ ↦ modelWeight_le_log hb hbout w) hi

/-! ### The model operator -/

/-- **The cokernel of the quadratic model on a sphere with moving input ends vanishes.** Let `F`
be a finite-dimensional complex inner product space with the symplectic form `Im ⟪·, ·⟫` and the
complex structure `i`. Let the input ends have nonzero scales `a i`, with pairwise disjoint discs
`‖w - c i‖ < ‖a i‖ / 2` inside the disc `‖w‖ ≤ 2 exp (2π)`. If `b_i ≤ 0` on every input end and
`b_∞ ≥ -2π` on the output end, the realization `D : W^{1,2}_0(U, F) → L²(U, F)`, `U = ℂ ∖ {c i}`,
of the linearized operator of the perturbation `TauCeti.Floer.puncturedSpherePerturbation` of the
Hamiltonians `(b_i / 2) ‖y‖²` and `(b_∞ / 2) ‖y‖²`, along the constant map `0`, has dense range:
every element of `L²` orthogonal to its range vanishes. -/
theorem denseRange_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {b : ι → ℝ} {bout : ℝ}
    (hb : ∀ i, b i ≤ 0) (hbout : -(2 * π) ≤ bout) :
    DenseRange ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)) := by
  set U := {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}
  set D := (imInnerSymplecticForm F).floerConformalSobolevOperator U (movingEndsWeight c)
    modelComplexStructure (modelPerturbation c a b bout 1) (modelPerturbation c a b bout I)
    (fun _ ↦ 0)
  -- The orthogonal complement is taken for the inner product of `L²` built from the real inner
  -- product `Re ⟪·, ·⟫` of `F`, the one in which cokernel elements are regular.
  let _ : InnerProductSpace ℝ (Lp F 2 (volume.restrict U)) := L2.innerProductSpace
  have hρ := isWeight_movingEndsWeight c
  have hbot : (LinearMap.range D.toLinearMap)ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun h hh ↦ ?_
    obtain ⟨η, hηc, hηae, hD⟩ := exists_contDiffOn_ae_eq_forall_floerLinearizationAdjoint_eq_zero
      hρ (fun _ _ ↦ contDiffAt_const)
      (fun _ _ ↦ by ext v; simp [AlmostComplexStructure.ofComplexModule_apply, smul_smul])
      (fun z hz ↦ contDiffAt_uncurry_puncturedSpherePerturbation_div_two_mul_norm_sq ha b
          bout 1 hz 0)
      (fun z hz ↦ contDiffAt_uncurry_puncturedSpherePerturbation_div_two_mul_norm_sq ha b
          bout I hz 0)
      (fun _ _ ↦ contDiffAt_const)
      (memLp_floerConformalJetCoeff_movingEnds_div_two_mul_norm_sq ha hsep hout b bout) hh
    have hη (z : ℝ × ℝ) (hz : z ∈ U) : DifferentiableAt ℝ η z :=
      (hηc.contDiffAt (hρ.isOpen.mem_nhds hz)).differentiableAt two_ne_zero
    obtain ⟨hnorm, hi⟩ := Lp.integral_norm_sq_eq_and_integrable_of_innerSL_ae_eq hηae
    have hη0 := eqOn_zero_of_floerLinearizationAdjoint_model_eq_zero ha hb hbout hη hD hi
    rw [setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by simp [hη0 hz]] at hnorm
    simpa using hnorm.symm
  have htop := Submodule.topologicalClosure_eq_top_iff.2 hbot
  rw [DenseRange, dense_iff_closure_eq, ← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range,
    ← Submodule.topologicalClosure_coe, htop, Submodule.top_coe]

/-- **The quadratic model on a sphere with moving input ends is Fredholm.** Let the input ends
have nonzero scales `a i`, with pairwise disjoint discs `‖w - c i‖ < ‖a i‖ / 2` inside the disc
`‖w‖ ≤ 2 exp (2π)`. If no slope `b_i` or `b_∞` is a multiple of `2π`, so that the origin is a
nondegenerate one-periodic orbit of each `(b_e / 2) ‖y‖²`, the realization
`D : W^{1,2}_0(U, F) → L²(U, F)`, `U = ℂ ∖ {c i}`, of the linearized operator of the perturbation
`TauCeti.Floer.puncturedSpherePerturbation` of these Hamiltonians, along the constant map `0`, is
Fredholm. -/
theorem isFredholm_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {b : ι → ℝ} {bout : ℝ}
    (hb' : ∀ i (k : ℤ), b i ≠ 2 * π * k) (hbout' : ∀ k : ℤ, bout ≠ 2 * π * k) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)).IsFredholm := by
  -- The origin is a nondegenerate orbit of `(b_i / 2) ‖y‖²` and of `-(b_∞ / 2) ‖y‖²`.
  obtain ⟨⟨_, hX, hnd⟩, ⟨_, hXout, hndout⟩, hxout⟩ :=
    exists_endData_movingEnds_div_two_mul_norm_sq (F := F) hb' hbout'
  -- The constant map `0` has vanishing slice defect for every quadratic Hamiltonian.
  have hdef (k : ℝ) := sliceDefect_comp_snd_eq_zero
    (hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq (G := F) k)
  refine isFredholm_floerConformalSobolevOperator_of_movingEnds (imInnerSymplecticForm F)
    (H := fun i _ y ↦ b i / 2 * ‖y‖ ^ 2) (Hout := fun _ y ↦ bout / 2 * ‖y‖ ^ 2)
    (fun _ _ ↦ rfl) (fun i ↦ contDiff_uncurry_model (b i)) (fun _ ↦ rfl)
    (contDiff_uncurry_model bout) ha hsep hout hX (x := fun _ _ ↦ 0)
    (fun i ↦ hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq (b i / 2)) hnd
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ ↦ contDiff_const)
    (fun _ _ ↦ imInnerSymplecticForm_compatible) hXout (xout := fun _ ↦ 0) hxout hndout
    (Jout := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const
    (fun _ ↦ imInnerSymplecticForm_compatible)
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ contDiffAt_const)
    (fun z hz ↦ contDiffAt_uncurry_puncturedSpherePerturbation_div_two_mul_norm_sq ha b
        bout 1 hz 0)
    (fun z hz ↦ contDiffAt_uncurry_puncturedSpherePerturbation_div_two_mul_norm_sq ha b
        bout I hz 0)
    (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ imInnerSymplecticForm_compatible)
    (fun _ _ _ ↦
      isComplexLinearMap_perturbedFDeriv_movingEnds_div_two_mul_norm_sq_of_eventuallyEq_zero ha b
        bout EventuallyEq.rfl)
    (fun _ _ ↦
      isComplexLinearMap_perturbedFDeriv_movingEnds_div_two_mul_norm_sq_of_eventuallyEq_zero ha b
        bout EventuallyEq.rfl)
    (fun _ ↦ tendsto_const_nhds.tendstoUniformlyOn_const _) (fun i ↦ ?_)
    (tendsto_const_nhds.tendstoUniformlyOn_const _) ?_
  · simp only [Function.comp_def, hdef, Pi.zero_apply]
    exact tendsto_const_nhds.tendstoUniformlyOn_const _
  · simp only [← neg_mul, Function.comp_def, hdef, Pi.zero_apply]
    exact tendsto_const_nhds.tendstoUniformlyOn_const _

/-- **The quadratic model on a sphere with moving input ends is onto.** Let the input ends have
nonzero scales `a i`, with pairwise disjoint discs `‖w - c i‖ < ‖a i‖ / 2` inside the disc
`‖w‖ ≤ 2 exp (2π)`. If `b_i ≤ 0` on every input end, `b_∞ ≥ -2π` on the output end, and no slope is
a multiple of `2π`, the realization `D : W^{1,2}_0(U, F) → L²(U, F)`, `U = ℂ ∖ {c i}`, of the
linearized operator of the perturbation `TauCeti.Floer.puncturedSpherePerturbation` of the
Hamiltonians `(b_i / 2) ‖y‖²` and `(b_∞ / 2) ‖y‖²`, along the constant map `0`, is onto. -/
theorem surjective_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {b : ι → ℝ} {bout : ℝ}
    (hb : ∀ i, b i ≤ 0) (hbout : -(2 * π) ≤ bout) (hb' : ∀ i (k : ℤ), b i ≠ 2 * π * k)
    (hbout' : ∀ k : ℤ, bout ≠ 2 * π * k) :
    Surjective ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ puncturedSpherePerturbation c a (fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)) := by
  have hF := isFredholm_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq (F := F) ha
    hsep hout hb' hbout'
  -- The range is closed and dense.
  have hcl := hF.closedComplemented_range.isClosed
  simp only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] at hcl
  rw [← Set.range_eq_univ, ← hcl.closure_eq,
    (denseRange_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq ha hsep hout hb
      hbout).closure_range]

end TauCeti.SymplecticForm
