/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal
public import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
import TauCeti.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Integral
import TauCeti.Geometry.Symplectic.Floer.Linearization.Quadratic

/-!
# The linearized operator of the quadratic model plane is onto

Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, with the
symplectic form `ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`) and the complex structure `i`.
For `c ∈ ℝ` the quadratic Hamiltonian `(c / 2) ‖y‖²` has the vector field `-c i y`, and for
`c ∉ 2π ℤ` its only one-periodic orbit is the constant orbit at the origin, nondegenerate, of
Conley–Zehnder index `-n (2 ⌊c / 2π⌋ + 1)` (`TauCeti.orbitConleyZehnderIndex_mul_norm_sq`). The
constant map `0` of the plane is then a finite-energy solution of the Floer equation of the
positive PSS plane of `(c / 2) ‖y‖²` (`TauCeti.Floer.PSSPlane.perturbation`), asymptotic to this
orbit. This file studies the realization `D : W^{1,2}(ℂ, F) → L²(ℂ, F)`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the cylindrical weight
`TauCeti.Floer.PSSPlane.cylindricalWeight`) of its linearized operator, the model operator whose
index is the reference value of the index of PSS planes in terms of the Conley–Zehnder index of
their orbits.

* **The coefficient.** The zeroth-order part of the operator is multiplication by the complex
  scalar `-c β(s - 1) conj (1 / (2π w))`, where `s = log |w| / 2π` is the longitudinal end
  coordinate and `β` the smooth transition
  (`TauCeti.SymplecticForm.floerLinearizationCoeff_positive_div_two_mul_norm_sq`). Far out on the
  end it is `-c / (2π conj w)`, the operator `∂s + i ∂t - c` read in the coordinate
  `w = e^{2π(s+it)}`.
* **The cokernel vanishes.** For `c < 2π` the range of `D` is dense
  (`TauCeti.SymplecticForm.denseRange_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`),
  and if moreover `c ∉ 2π ℤ`, so that `D` is Fredholm, `D` is onto
  (`TauCeti.SymplecticForm.surjective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`).
  The index of `D` is then the dimension of its kernel.

**Proof of the vanishing.** An element of `L²` orthogonal to the range of `D` is a covector field
`η`, of class `C²`, annihilated by the formal adjoint `D^*`
(`TauCeti.SymplecticForm.exists_contDiffOn_ae_eq_forall_floerLinearizationAdjoint_eq_zero`). The
zeroth-order coefficient of `D` is `-(∂s g + ∂t g i)` for the radial exponent
`g = c G(s - 1)`, with `G` the primitive of the smooth transition
(`TauCeti.smoothTransitionIntegral`), so the weighted field `θ = e^g η` satisfies the
Cauchy–Riemann equation `∂s θ + (∂t θ) ∘ i = 0`. Hence for every vector `v` the function
`θ(w) v - i θ(w) (i v)` is entire (`TauCeti.differentiableAt_extendRCLike_apply`). Since
`0 ≤ G(t) ≤ max t 0`, the weight satisfies `e^{2g} ≤ (1 + |w|)^(max c 0 / π)`, so these entire
functions are square integrable for the weight `(1 + |w|)^(-max c 0 / π)`, whose exponent is less
than `2` exactly when `c < 2π`. By Liouville's theorem in weighted `L²`
(`Differentiable.eq_zero_of_integrable_norm_sq_mul_rpow`) they vanish, hence so does `η`.

The kernel of `D`, which then determines its index, is not computed here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS planes and their Fredholm theory.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 2, on the index of `∂s + J ∂t + S` and its dependence on
  the asymptotic operators.
-/

public section

noncomputable section

open Complex Real Function Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer Floer.PSSPlane

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The perturbation of the positive PSS plane given by `(c / 2) ‖y‖²`, evaluated on a tangent
vector `v`, is `a ‖y‖²` for a scalar `a` depending on the point of the plane. -/
private theorem perturbation_div_two_mul_norm_sq (c : ℝ) (w v : ℂ) :
    (fun y : F ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) w y v) = fun y ↦
      (smoothTransition ((positive.endCoord w).re - 1) * positive.endAngularForm w v * (c / 2)) *
        ‖y‖ ^ 2 := by
  funext y
  simp only [perturbation_def, endSign_positive, one_mul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- **The zeroth-order coefficient of the quadratic model plane.** Along the constant map `0`, for
the standard complex structure and the positive PSS plane of `(c / 2) ‖y‖²`, the zeroth-order part
of the linearized operator is multiplication by `-c β(s - 1) conj (1 / (2π w))`. -/
theorem floerLinearizationCoeff_positive_div_two_mul_norm_sq (c : ℝ) (z : ℝ × ℝ) (v : F) :
    (imInnerSymplecticForm F).floerLinearizationCoeff
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2)
          (equivRealProdCLM.symm z) x I) (fun _ ↦ 0) z v =
      -(((c * smoothTransition ((positive.endCoord (equivRealProdCLM.symm z)).re - 1) : ℝ) : ℂ) *
        (starRingEnd ℂ) ((((2 * π : ℝ) : ℂ) * equivRealProdCLM.symm z)⁻¹)) • v := by
  refine (floerLinearizationCoeff_mul_norm_sq (perturbation_div_two_mul_norm_sq c _ 1)
    (perturbation_div_two_mul_norm_sq c _ I) v).trans ?_
  rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← sub_smul, ← neg_smul]
  congr 1
  simp only [endAngularForm_apply, endSign_positive, mul_one, mul_inv_rev, Complex.ext_iff]
  constructor <;> simp <;> ring

/-! ### The data of the model operator -/

/-- The constant complex structure `i` of the model operator. -/
private abbrev modelComplexStructure : ℝ × ℝ → F → F →L[ℝ] F :=
  fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The Hamiltonian perturbation of the positive PSS plane of `(c / 2) ‖y‖²`, evaluated on the
tangent vector `v` of the plane, in the real coordinates of `ℂ`. -/
private abbrev modelPerturbation (c : ℝ) (v : ℂ) : ℝ × ℝ → F → ℝ :=
  fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x v

variable (F) in
/-- The realization `D : W^{1,2}(ℂ, F) → L²(ℂ, F)` of the linearized operator of the quadratic
model plane along the constant map `0`. -/
private abbrev modelOperator (c : ℝ) :=
  (imInnerSymplecticForm F).floerConformalSobolevOperator univ PSSPlane.cylindricalWeight
    modelComplexStructure (modelPerturbation c 1) (modelPerturbation c I) (fun _ ↦ 0)

/-! ### The weight conjugating the model operator to the Cauchy–Riemann operator -/

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The longitudinal end coordinate of the positive plane in the real coordinates of `ℂ`. -/
private theorem re_endCoord_positive_symm (z : ℝ × ℝ) :
    (positive.endCoord (equivRealProdCLM.symm z)).re =
      Real.log (z.1 ^ 2 + z.2 ^ 2) / (4 * π) := by
  rw [re_endCoord_positive, Complex.norm_def, Real.log_sqrt (normSq_nonneg _)]
  simp only [equivRealProdCLM_symm_apply, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im,
    Complex.mul_im]
  ring_nf

/-- The exponent `g = c G(s - 1)` of the weight `e^g` that conjugates the model operator to the
Cauchy–Riemann operator, in the real coordinates of the plane, where `s = log |w| / 2π` is the
longitudinal end coordinate and `G` the primitive of the smooth transition. -/
private def modelWeight (c : ℝ) (z : ℝ × ℝ) : ℝ :=
  c * smoothTransitionIntegral (Real.log (z.1 ^ 2 + z.2 ^ 2) / (4 * π) - 1)

/-- The derivative of the exponent `g`. -/
private def modelSlope (c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (c * smoothTransition (Real.log (z.1 ^ 2 + z.2 ^ 2) / (4 * π) - 1) /
      (2 * π * (z.1 ^ 2 + z.2 ^ 2))) •
    (z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem hasFDerivAt_modelWeight (c : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (modelWeight c) (modelSlope c z) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · -- Near the pole the exponent vanishes.
    have hslope : modelSlope c 0 = 0 := by simp [modelSlope]
    rw [hslope]
    have hlim : Tendsto (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2) (𝓝 0) (𝓝 0) :=
      ((continuous_fst.pow 2).add (continuous_snd.pow 2)).tendsto' _ _ (by simp)
    refine (hasFDerivAt_const (0 : ℝ) (0 : ℝ × ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hlim.eventually (gt_mem_nhds one_pos)] with z' hz'
    rw [modelWeight, smoothTransitionIntegral_of_nonpos, mul_zero]
    have hlog : Real.log (z'.1 ^ 2 + z'.2 ^ 2) ≤ 0 :=
      Real.log_nonpos (by positivity) hz'.le
    have : Real.log (z'.1 ^ 2 + z'.2 ^ 2) / (4 * π) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hlog (by positivity)
    linarith
  · have hr : z.1 ^ 2 + z.2 ^ 2 ≠ 0 := by
      intro h
      apply hz
      have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      exact Prod.ext h1 h2
    have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
      hasFDerivAt_snd
    have hq : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2)
        ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        z := by
      convert (h1.pow 2).add (h2.pow 2) using 1
      ext <;> simp
    have hσ : HasFDerivAt (fun z : ℝ × ℝ ↦ Real.log (z.1 ^ 2 + z.2 ^ 2) / (4 * π))
        ((4 * π)⁻¹ • (z.1 ^ 2 + z.2 ^ 2)⁻¹ • ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
      simpa only [div_eq_mul_inv] using (hq.log hr).mul_const (4 * π)⁻¹
    have h : HasFDerivAt (modelWeight c) _ z :=
      ((hasDerivAt_smoothTransitionIntegral _).comp_hasFDerivAt z (hσ.sub_const 1)).const_mul c
    refine h.congr_fderiv ?_
    ext <;> simp [modelSlope] <;> field_simp <;> ring

/-- The derivative of the exponent `g` is the zeroth-order coefficient of the model operator:
`C v = -(∂s g + ∂t g i) v`. -/
private theorem floerLinearizationCoeff_positive_div_two_mul_norm_sq_eq_modelSlope (c : ℝ)
    (z : ℝ × ℝ) (v : F) :
    (imInnerSymplecticForm F).floerLinearizationCoeff modelComplexStructure
        (modelPerturbation c 1) (modelPerturbation c I) (fun _ ↦ 0) z v =
      -(modelSlope c z (1, 0) • v + modelSlope c z (0, 1) • (I • v)) := by
  rw [floerLinearizationCoeff_positive_div_two_mul_norm_sq, re_endCoord_positive_symm]
  rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
  have hscalar : ((c * smoothTransition (Real.log (z.1 ^ 2 + z.2 ^ 2) / (4 * π) - 1) : ℝ) : ℂ) *
      (starRingEnd ℂ) ((((2 * π : ℝ) : ℂ) * equivRealProdCLM.symm z)⁻¹) =
      (modelSlope c z (1, 0) : ℂ) + modelSlope c z (0, 1) * I := by
    have hre : (equivRealProdCLM.symm z).re = z.1 := by simp [equivRealProdCLM_symm_apply]
    have him : (equivRealProdCLM.symm z).im = z.2 := by simp [equivRealProdCLM_symm_apply]
    have hπ : π ≠ 0 := Real.pi_ne_zero
    apply Complex.ext <;>
      simp only [modelSlope, map_inv₀, map_mul, Complex.conj_ofReal, Complex.inv_re,
        Complex.inv_im, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.I_re, Complex.I_im, hre, him, FunLike.coe_smul,
        Pi.smul_apply, add_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul] <;>
      field_simp <;> ring
  rw [hscalar, neg_smul]

/-- **The conjugated cokernel equation.** If the formal adjoint of the model operator annihilates
a covector field `η` at `z`, the derivative of `θ = e^g η` at `z` satisfies the Cauchy–Riemann
equation `∂s θ + (∂t θ) ∘ i = 0`. -/
private theorem cauchyRiemann_exp_smul_of_floerLinearizationAdjoint_eq_zero (c : ℝ)
    {η : ℝ × ℝ → F →L[ℝ] ℝ} {z : ℝ × ℝ} (hη : DifferentiableAt ℝ η z)
    (hD : (imInnerSymplecticForm F).floerLinearizationAdjoint modelComplexStructure
        (modelPerturbation c 1) (modelPerturbation c I) (fun _ ↦ 0) η z = 0) (u : F) :
    (Real.exp (modelWeight c z) • fderiv ℝ η z + (Real.exp (modelWeight c z) •
        modelSlope c z).smulRight (η z)) (1, 0) u +
      (Real.exp (modelWeight c z) • fderiv ℝ η z + (Real.exp (modelWeight c z) •
        modelSlope c z).smulRight (η z)) (0, 1) (I • u) = 0 := by
  rw [floerLinearizationAdjoint_eq_neg hη (differentiableAt_const _), fderiv_fun_const,
    neg_eq_zero] at hD
  have h := congrArg (fun T : F →L[ℝ] ℝ ↦ T u) hD
  simp only [zero_apply, zero_sub, add_apply,
    ContinuousLinearMap.coe_comp, comp_apply, neg_apply,
    floerLinearizationCoeff_positive_div_two_mul_norm_sq_eq_modelSlope, map_neg, neg_neg, map_add,
    map_smul, LinearMap.coe_toContinuousLinearMap', AlmostComplexStructure.ofComplexModule_apply,
    ContinuousLinearMap.comp_neg] at h
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  rw [stdComplexLineReal_eq, stdComplexLineImag_eq, smul_eq_mul, smul_eq_mul] at h
  linear_combination Real.exp (modelWeight c z) * h

omit [FiniteDimensional ℂ F] in
/-- The weight `e^{2g}` grows at most like `(1 + |w|)^(max c 0 / π)`. -/
private theorem exp_two_mul_modelWeight_le (c : ℝ) (w : ℂ) :
    Real.exp (2 * modelWeight c (equivRealProdCLM w)) ≤ (1 + ‖w‖) ^ (max c 0 / π) := by
  have h1 : 0 < 1 + ‖w‖ := by positivity
  rw [Real.rpow_def_of_pos h1, Real.exp_le_exp]
  have hσ : Real.log ((equivRealProdCLM w).1 ^ 2 + (equivRealProdCLM w).2 ^ 2) / (4 * π) =
      Real.log ‖w‖ / (2 * π) := by
    have hn : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [equivRealProdCLM_apply, hn, Real.log_pow]
    field_simp
    ring
  have hlog : Real.log ‖w‖ ≤ Real.log (1 + ‖w‖) := by
    rcases (norm_nonneg w).eq_or_lt with h | h
    · rw [← h, Real.log_zero, add_zero, Real.log_one]
    · exact Real.log_le_log h (by linarith)
  have hlog0 : 0 ≤ Real.log (1 + ‖w‖) := Real.log_nonneg (by linarith [norm_nonneg w])
  have hP0 := smoothTransitionIntegral_nonneg (Real.log ‖w‖ / (2 * π) - 1)
  have hP : smoothTransitionIntegral (Real.log ‖w‖ / (2 * π) - 1) ≤
      max (Real.log ‖w‖ / (2 * π)) 0 :=
    (smoothTransitionIntegral_le_max _).trans (max_le_max (by linarith) le_rfl)
  rw [modelWeight, hσ]
  rcases le_total c 0 with hc | hc
  · rw [max_eq_right hc, zero_div, mul_zero]
    nlinarith
  · rw [max_eq_left hc]
    have : max (Real.log ‖w‖ / (2 * π)) 0 ≤ Real.log (1 + ‖w‖) / (2 * π) :=
      max_le (div_le_div_of_nonneg_right hlog (by positivity)) (by positivity)
    calc 2 * (c * smoothTransitionIntegral (Real.log ‖w‖ / (2 * π) - 1))
        ≤ 2 * (c * (Real.log (1 + ‖w‖) / (2 * π))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hP.trans this) hc) zero_le_two
      _ = Real.log (1 + ‖w‖) * (c / π) := by field_simp

omit [FiniteDimensional ℂ F] in
/-- **The weighted bound.** The complex-linear extension of `e^g η`, evaluated at `v`, is square
integrable for the weight `(1 + |w|)^(-max c 0 / π)` as soon as `η` is square integrable:
pointwise, its weighted square is at most `‖v‖² ‖η‖²`. -/
private theorem norm_sq_extendRCLike_exp_smul_mul_rpow_le (c : ℝ) (η : ℝ × ℝ → F →L[ℝ] ℝ)
    (v : F) (w : ℂ) :
    ‖StrongDual.extendRCLike (𝕜 := ℂ)
        (Real.exp (modelWeight c (equivRealProdCLM w)) • η (equivRealProdCLM w)) v‖ ^ 2 *
      (1 + ‖w‖) ^ (-(max c 0 / π)) ≤ ‖v‖ ^ 2 * ‖η (equivRealProdCLM w)‖ ^ 2 := by
  set z := equivRealProdCLM w
  have hn : ‖StrongDual.extendRCLike (𝕜 := ℂ) (Real.exp (modelWeight c z) • η z) v‖ ≤
      Real.exp (modelWeight c z) * ‖η z‖ * ‖v‖ := by
    refine (StrongDual.norm_extendRCLike_bound (𝕜 := ℂ) _ v).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hw : Real.exp (2 * modelWeight c z) * (1 + ‖w‖) ^ (-(max c 0 / π)) ≤ 1 := by
    rw [Real.rpow_neg (by positivity)]
    exact mul_inv_le_one_of_le₀ (exp_two_mul_modelWeight_le c w) (by positivity)
  have hexp : Real.exp (modelWeight c z) ^ 2 = Real.exp (2 * modelWeight c z) := by
    rw [sq, ← Real.exp_add, two_mul]
  calc ‖StrongDual.extendRCLike (𝕜 := ℂ) (Real.exp (modelWeight c z) • η z) v‖ ^ 2 *
        (1 + ‖w‖) ^ (-(max c 0 / π))
      ≤ (Real.exp (modelWeight c z) * ‖η z‖ * ‖v‖) ^ 2 * (1 + ‖w‖) ^ (-(max c 0 / π)) := by
        gcongr
    _ = ‖v‖ ^ 2 * ‖η z‖ ^ 2 *
        (Real.exp (2 * modelWeight c z) * (1 + ‖w‖) ^ (-(max c 0 / π))) := by
        rw [← hexp]
        ring
    _ ≤ ‖v‖ ^ 2 * ‖η z‖ ^ 2 := mul_le_of_le_one_right (by positivity) hw

/-- **Square-integrable cokernel fields vanish.** A differentiable, square-integrable covector field
on the plane annihilated by the formal adjoint of the quadratic model operator with `c < 2π` is
zero. -/
private theorem eq_zero_of_floerLinearizationAdjoint_positive_div_two_mul_norm_sq_eq_zero
    {c : ℝ} (hc : c < 2 * π) {η : ℝ × ℝ → F →L[ℝ] ℝ} (hη : Differentiable ℝ η)
    (hD : ∀ z, (imInnerSymplecticForm F).floerLinearizationAdjoint modelComplexStructure
        (modelPerturbation c 1) (modelPerturbation c I) (fun _ ↦ 0) η z = 0)
    (hi : Integrable fun z ↦ ‖η z‖ ^ 2) : η = 0 := by
  -- The field `θ = e^g η` satisfies the Cauchy–Riemann equation.
  set θ : ℝ × ℝ → F →L[ℝ] ℝ := fun z ↦ Real.exp (modelWeight c z) • η z
  have hθ (z : ℝ × ℝ) : HasFDerivAt θ (Real.exp (modelWeight c z) • fderiv ℝ η z +
      (Real.exp (modelWeight c z) • modelSlope c z).smulRight (η z)) z :=
    (hasFDerivAt_modelWeight c z).exp.smul (hη z).hasFDerivAt
  have hcr := fun z ↦ cauchyRiemann_exp_smul_of_floerLinearizationAdjoint_eq_zero c (hη z) (hD z)
  set b := max c 0 / π
  have hb : b < Module.finrank ℝ ℂ := by
    rw [Complex.finrank_real_complex, Nat.cast_ofNat, div_lt_iff₀ Real.pi_pos]
    exact max_lt hc (by positivity)
  have hiℂ : Integrable fun w : ℂ ↦ ‖η (equivRealProdCLM w)‖ ^ 2 :=
    Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable hi
  -- Each pairing `w ↦ θ v - i θ (i v)` is holomorphic and square integrable for the weight
  -- `(1 + |w|)^(-b)`, so it vanishes.
  have hθ0 (z : ℝ × ℝ) (v : F) : θ z v = 0 := by
    -- Read in the complex coordinate, `θ` is a Cauchy–Riemann covector field.
    have hθw (w : ℂ) : HasFDerivAt (fun w ↦ θ (equivRealProdCLM w))
        ((Real.exp (modelWeight c (equivRealProdCLM w)) • fderiv ℝ η (equivRealProdCLM w) +
          (Real.exp (modelWeight c (equivRealProdCLM w)) •
            modelSlope c (equivRealProdCLM w)).smulRight (η (equivRealProdCLM w))).comp
          (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) w :=
      (hθ _).comp w equivRealProdCLM.hasFDerivAt
    have hφ : Differentiable ℂ fun w : ℂ ↦
        StrongDual.extendRCLike (𝕜 := ℂ) (θ (equivRealProdCLM w)) v :=
      fun w ↦ differentiableAt_extendRCLike_apply (hθw w).differentiableAt
        (fun u ↦ by
          rw [(hθw w).fderiv]
          simpa using hcr (equivRealProdCLM w) u) v
    have hint : Integrable fun w : ℂ ↦
        ‖StrongDual.extendRCLike (𝕜 := ℂ) (θ (equivRealProdCLM w)) v‖ ^ 2 * (1 + ‖w‖) ^ (-b) := by
      refine (hiℂ.const_mul (‖v‖ ^ 2)).mono' ?_ (ae_of_all _ fun w ↦ ?_)
      · exact ((hφ.continuous.norm.pow 2).mul ((continuous_const.add continuous_norm).rpow_const
          fun w ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg w)).ne')
          ).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        exact norm_sq_extendRCLike_exp_smul_mul_rpow_le c η v w
    have h0 := congrFun (Differentiable.eq_zero_of_integrable_norm_sq_mul_rpow hφ hb hint)
      (equivRealProdCLM.symm z)
    simpa [StrongDual.extendRCLike_apply] using congrArg Complex.re h0
  funext z
  have : θ z = 0 := ContinuousLinearMap.ext (hθ0 z)
  simpa [θ, Real.exp_ne_zero] using this

/-! ### The model operator -/

/-- The constant map `0` solves the Floer equation of the positive PSS plane of `(c / 2) ‖y‖²`:
its perturbed derivative vanishes. -/
theorem perturbedFDeriv_positive_div_two_mul_norm_sq (c : ℝ) (z : ℝ × ℝ) :
    (imInnerSymplecticForm F).perturbedFDeriv
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0) z = 0 := by
  have h (v : ℂ) : (imInnerSymplecticForm F).hamiltonianVectorField
      (fun y ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) y v)
      0 = 0 := by
    rw [perturbation_div_two_mul_norm_sq, hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq]
    exact smul_zero _
  rw [perturbedFDeriv_fun_const, neg_eq_zero]
  ext <;> simp [hamiltonianOneForm_apply, h]

/-- The coefficient field on conformal jets of the linearized operator of the positive PSS plane
of `(c / 2) ‖y‖²` along the constant map `0`, with the complex structure `i`, is essentially
bounded. -/
theorem memLp_floerConformalJetCoeff_positive_div_two_mul_norm_sq (c : ℝ) :
    MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff PSSPlane.cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)) ∞ (volume.restrict univ) :=
  memLp_floerConformalJetCoeff_pssPlane (p := positive) (imInnerSymplecticForm F) (fun _ ↦ rfl)
    ((contDiff_div_two_mul_norm_sq ℂ c).comp contDiff_snd)
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (fun _ ↦ contDiffAt_const) contDiff_const
    (Jq := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const (T := 0)
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ by
      rw [perturbedFDeriv_positive_div_two_mul_norm_sq, ContinuousLinearMap.toLinearMap_zero]
      exact isComplexLinearMap_zero _ _)
    (Cu := 0) (Cδ := 0) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp [sliceDefect_def, comp_def,
      hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq])

/-- **The cokernel of the quadratic model plane vanishes.** Let `F` be a finite-dimensional
complex inner product space with the symplectic form `Im ⟪·, ·⟫` and the complex structure `i`.
For `c < 2π`, the realization `D : W^{1,2}(ℂ, F) → L²(ℂ, F)` of the linearized operator of the
positive PSS plane of the Hamiltonian `(c / 2) ‖y‖²`, along the constant map `0`, has dense range:
every element of `L²` orthogonal to its range vanishes. -/
theorem denseRange_floerConformalSobolevOperator_positive_div_two_mul_norm_sq {c : ℝ}
    (hc : c < 2 * π) :
    DenseRange ((imInnerSymplecticForm F).floerConformalSobolevOperator univ
      PSSPlane.cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)) := by
  -- The public statement cannot name the private abbreviation `modelOperator` under the module
  -- system; this folds it back in, which holds by definition since it is an `abbrev`.
  change DenseRange (modelOperator F c)
  set D := modelOperator F c
  -- The orthogonal complement is taken for the inner product of `L²` built from the real inner
  -- product `Re ⟪·, ·⟫` of `F`, the one in which cokernel elements are regular.
  let _ : InnerProductSpace ℝ (Lp F 2 (volume.restrict (univ : Set (ℝ × ℝ)))) :=
    L2.innerProductSpace
  have hbot : (LinearMap.range D.toLinearMap)ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun h hh ↦ ?_
    obtain ⟨η, hηc, hηae, hD⟩ := exists_contDiffOn_ae_eq_forall_floerLinearizationAdjoint_eq_zero
      isWeight_cylindricalWeight (fun _ _ ↦ contDiffAt_const)
      (fun _ _ ↦ by ext v; simp [AlmostComplexStructure.ofComplexModule_apply, smul_smul])
      (fun _ _ ↦ (contDiff_uncurry_perturbation (p := positive) (fun _ ↦ rfl)
        ((contDiff_div_two_mul_norm_sq ℂ c).comp contDiff_snd) 1).contDiffAt)
      (fun _ _ ↦ (contDiff_uncurry_perturbation (p := positive) (fun _ ↦ rfl)
        ((contDiff_div_two_mul_norm_sq ℂ c).comp contDiff_snd) I).contDiffAt)
      (fun _ _ ↦ contDiffAt_const) (memLp_floerConformalJetCoeff_positive_div_two_mul_norm_sq c)
      hh
    have hη : Differentiable ℝ η := (contDiffOn_univ.1 hηc).differentiable two_ne_zero
    have hi : Integrable fun z ↦ ‖η z‖ ^ 2 := by
      refine integrableOn_univ.1 (((Lp.memLp h).integrable_norm_pow two_ne_zero).congr ?_)
      exact hηae.mono fun z hz ↦ by
        beta_reduce at hz ⊢
        rw [← hz, innerSL_apply_norm]
    have hη0 := eq_zero_of_floerLinearizationAdjoint_positive_div_two_mul_norm_sq_eq_zero hc hη
      (fun z ↦ hD z (mem_univ z)) hi
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [hηae] with z hz
    rw [hη0, Pi.zero_apply] at hz
    rw [Pi.zero_apply, ← norm_eq_zero, ← innerSL_apply_norm (𝕜 := ℝ), hz, norm_zero]
  have htop := Submodule.topologicalClosure_eq_top_iff.2 hbot
  rw [DenseRange, dense_iff_closure_eq, ← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range,
    ← Submodule.topologicalClosure_coe, htop, Submodule.top_coe]

/-- **The origin is a nondegenerate orbit of the quadratic model.** For `c` not a multiple of
`2π`, the origin is a nondegenerate fixed point of the time-one map of `(c / 2) ‖y‖²`, which is
multiplication by `e^{-i c} ≠ 1`. -/
theorem isNondegenerateFixedPt_timeDependentHamiltonianFlow_div_two_mul_norm_sq_zero {c : ℝ}
    {K : ℝ≥0} (hX : LipschitzWith K
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension fun _ y ↦ c / 2 * ‖y‖ ^ 2))
    (hc : ∀ k : ℤ, c ≠ 2 * π * k) :
    IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (fun _ y ↦ c / 2 * ‖y‖ ^ 2) hX 0 1)
      0 :=
  isNondegenerateFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_zero (c / 2) hX
    fun k hk ↦ hc k (by linarith)

/-- **The quadratic model plane is Fredholm.** For `c` not a multiple of `2π`, so that the origin
is a nondegenerate one-periodic orbit of `(c / 2) ‖y‖²`, the realization
`D : W^{1,2}(ℂ, F) → L²(ℂ, F)` of the linearized operator of the positive PSS plane of
`(c / 2) ‖y‖²`, along the constant map `0`, is Fredholm. -/
theorem isFredholm_floerConformalSobolevOperator_positive_div_two_mul_norm_sq {c : ℝ}
    (hc' : ∀ k : ℤ, c ≠ 2 * π * k) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator univ
      PSSPlane.cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)).IsFredholm :=
  -- The constant map `0` is a finite-energy plane asymptotic to the nondegenerate origin.
  isFredholm_floerConformalSobolevOperator_of_finite_energy_positive (imInnerSymplecticForm F)
    (H := fun _ y ↦ c / 2 * ‖y‖ ^ 2) (fun _ ↦ rfl)
    ((contDiff_div_two_mul_norm_sq ℂ c).comp contDiff_snd)
    (lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq (c / 2))
    (isCompact_singleton (x := (0 : F)))
    (Jq := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const (fun _ ↦ rfl)
    (fun _ _ _ ↦ imInnerSymplecticForm_compatible)
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (r := 0) (u := fun _ ↦ 0)
    (fun _ ↦ contDiffAt_const) (fun _ _ ↦ rfl) contDiff_const
    (fun _ _ ↦ imInnerSymplecticForm_compatible) (fun _ _ ↦ rfl)
    (fun z _ ↦ by
      rw [perturbedFDeriv_positive_div_two_mul_norm_sq, ContinuousLinearMap.toLinearMap_zero]
      exact isComplexLinearMap_zero _ _)
    (by simp only [floerEnergyDensity_def, perturbedFDeriv_positive_div_two_mul_norm_sq,
      zero_apply, map_zero, zero_apply, ENNReal.ofReal_zero, lintegral_zero, ne_eq,
      ENNReal.zero_ne_top, not_false_eq_true])
    (fun x _ _ hx ↦ by
      rw [show x 0 = 0 from hx 0]
      exact isNondegenerateFixedPt_timeDependentHamiltonianFlow_div_two_mul_norm_sq_zero _ hc')

/-- **The quadratic model plane is onto.** For `c < 2π` not a multiple of `2π`, so that the
origin is a nondegenerate one-periodic orbit of `(c / 2) ‖y‖²`, the realization
`D : W^{1,2}(ℂ, F) → L²(ℂ, F)` of the linearized operator of the positive PSS plane of
`(c / 2) ‖y‖²`, along the constant map `0`, is onto. -/
theorem surjective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq {c : ℝ}
    (hc : c < 2 * π) (hc' : ∀ k : ℤ, c ≠ 2 * π * k) :
    Surjective ((imInnerSymplecticForm F).floerConformalSobolevOperator univ
      PSSPlane.cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)) := by
  -- The public statement cannot name the private abbreviation `modelOperator` under the module
  -- system; this folds it back in, which holds by definition since it is an `abbrev`.
  change Surjective (modelOperator F c)
  set D := modelOperator F c
  have hF : D.IsFredholm :=
    isFredholm_floerConformalSobolevOperator_positive_div_two_mul_norm_sq hc'
  -- The range is closed and dense.
  have hcl : IsClosed (Set.range D) := by
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using
      hF.closedComplemented_range.isClosed
  rw [← Set.range_eq_univ, ← hcl.closure_eq,
    (denseRange_floerConformalSobolevOperator_positive_div_two_mul_norm_sq hc).closure_range]

end TauCeti.SymplecticForm
