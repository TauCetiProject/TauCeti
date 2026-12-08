/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal
public import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Removable
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Integral
import TauCeti.MeasureTheory.Function.L2Space.InnerSL

/-!
# The linearized operator of the quadratic model pair of pants is onto

Let `F` be a finite-dimensional complex inner product space, with the symplectic form
`ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`) and the complex structure `i`. Put on the three
ends `q` of the pair of pants `S = ℂ ∖ {0, 1}` the quadratic Hamiltonians `(c_q / 2) ‖y‖²`, with
vector fields `-c_q i y`. For `c_q ∉ 2π ℤ` the only one-periodic orbit of each is the constant
orbit at the origin, nondegenerate, and the constant map `0` of `S` solves the Floer equation of
the pair-of-pants perturbation `TauCeti.Floer.pairOfPantsPerturbation` of these Hamiltonians
(`TauCeti.SymplecticForm.perturbedFDeriv_pairOfPants_div_two_mul_norm_sq`). This file studies
the realization `D : W^{1,2}_0(S, F) → L²(S, F)`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the cylindrical weight
`TauCeti.Floer.cylindricalWeight`) of its linearized operator along
`0`, the model operator for the index of the pair-of-pants operator in terms of the asymptotic
operators at its ends.

* **The coefficient.** The zeroth-order part of `D` is multiplication by the complex scalar
  `-∑ q, c_q β(±s_q - 1) conj (1 / (-2π (w - p_q)))`, where `s_q` is the longitudinal coordinate of
  the end `q`, `p_q` its center and `β` the smooth transition
  (`TauCeti.SymplecticForm.floerLinearizationCoeff_pairOfPants_div_two_mul_norm_sq`). Far out on
  the end `q` it is the operator `∂s + i ∂t - c_q` read in the coordinate `w`.
* **The cokernel vanishes.** If `c_q ≤ 0` on the two input ends and `c_q ≥ -2π` on the output end,
  the range of `D` is dense
  (`denseRange_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq` in the namespace
  `TauCeti.SymplecticForm`). If moreover no `c_q` lies in `2π ℤ`, the operator is
  Fredholm (`isFredholm_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq`) and hence
  onto (`surjective_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq`), so its index
  is the dimension of its kernel.
* **The end data.** In the positive end chart of the end `q` the end Hamiltonian is
  `(±c_q / 2) ‖y‖²` (`TauCeti.SymplecticForm.positiveEndHamiltonian_div_two_mul_norm_sq`), with
  the constant orbit `0`, nondegenerate for `c_q ∉ 2πℤ`
  (`TauCeti.SymplecticForm.isNondegenerateFixedPt_zero_positiveEndHamiltonian_div_two_mul_norm_sq`),
  of Conley–Zehnder index `-n (⌊±c_q / 2π⌋ + ⌈±c_q / 2π⌉)`
  (`orbitConleyZehnderIndex_zero_positiveEndHamiltonian_div_two_mul_norm_sq` in the namespace
  `TauCeti.SymplecticForm`), which is `±n` for `-2π < c_q < 0`; and a map vanishing near a point
  solves there the Floer equation of the model
  (`isComplexLinearMap_perturbedFDeriv_pairOfPants_div_two_mul_norm_sq_of_eventuallyEq_zero` in
  the namespace `TauCeti.SymplecticForm`). These are the end hypotheses of the invariance of the
  index under the data over the core, for data that agree with the model on the ends.

**Proof of the vanishing.** An element of `L²` orthogonal to the range of `D` is a covector field
`η` on `S`, of class `C²`, annihilated by the formal adjoint `D^*`
(`TauCeti.SymplecticForm.exists_contDiffOn_ae_eq_forall_floerLinearizationAdjoint_eq_zero`). The
zeroth-order coefficient of `D` is `-(∂s g + ∂t g i)` for the exponent
`g = ∑ q, ±c_q G(±s_q - 1)`, with `G` the primitive of the smooth transition vanishing on
`(-∞, 0]` (`TauCeti.smoothTransitionIntegral`): the derivative of the longitudinal coordinate
is the real part of that of the end coordinate
(`TauCeti.ThricePuncturedSphere.Puncture.hasFDerivAt_re_endCoord`), whose imaginary
part is the angular form `dt_q` carrying the perturbation. So the weighted field `θ = e^g η`
satisfies the Cauchy–Riemann equation `∂s θ + (∂t θ) ∘ i = 0` on `S`, and for every vector `v` the
function `θ(w) v - i θ(w) (i v)` is holomorphic on `ℂ ∖ {0, 1}`. On the input ends `g ≤ 0`, since
`c_q ≤ 0`, and on the output end `g ≤ log (1 + |w|)`, since `c_q ≥ -2π`; so these functions are
square integrable for the weight `(1 + |w|)⁻²`, and they vanish by Liouville's theorem in weighted
`L²` off a finite set
(`TauCeti.HolomorphicFunctions.eqOn_zero_of_integrableOn_sq_norm_div_one_add_norm_sq`). Hence
`η = 0`.

The kernel of `D`, which then determines its index, is not computed here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  pair-of-pants product and its Fredholm theory.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of the pair-of-pants operator.
-/

public section

noncomputable section

open Complex Real Function Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal Manifold

namespace TauCeti.SymplecticForm

open Floer ThricePuncturedSphere ThricePuncturedSphere.Puncture

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-! ### The perturbation -/

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The pair-of-pants perturbation of the Hamiltonians `(c_q / 2) ‖y‖²`, evaluated on a tangent
vector `v` of `S`, is `a ‖y‖²` for a scalar `a` depending on the point of `S`. -/
private theorem pairOfPantsPerturbation_div_two_mul_norm_sq (c : Puncture → ℝ) (w v : ℂ) :
    (fun y : F ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2) w y v) = fun y ↦
      (∑ q, smoothTransition (q.endSign * (q.endCoord w).re - 1) * (c q / 2) *
        q.endAngularForm w v) * ‖y‖ ^ 2 := by
  funext y
  simp only [pairOfPantsPerturbation_def, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-! ### The weight conjugating the model operator to the Cauchy–Riemann operator -/

/-- The exponent `g = ∑ q, ±c_q G(±s_q - 1)` of the weight `e^g` that conjugates the model operator
to the Cauchy–Riemann operator, in the coordinate `w` of `S`, where `s_q` is the longitudinal
coordinate of the end `q` and `G` the primitive of the smooth transition vanishing on `(-∞, 0]`. -/
private def modelWeight (c : Puncture → ℝ) (w : ℂ) : ℝ :=
  ∑ q, q.endSign * c q * smoothTransitionIntegral (q.endSign * (q.endCoord w).re - 1)

/-- The derivative `∑ q, c_q β(±s_q - 1) ds_q` of the exponent `g`, where `ds_q` is the real part
of the differential of the end coordinate. -/
private def modelSlope (c : Puncture → ℝ) (w : ℂ) : ℂ →L[ℝ] ℝ :=
  ∑ q, (c q * smoothTransition (q.endSign * (q.endCoord w).re - 1)) •
    (reCLM ∘L ContinuousLinearMap.mul ℝ ℂ (-(2 * π * (w - q.endCenter)))⁻¹)

/-- On `S` the exponent `g` has derivative `dg = ∑ q, c_q β(±s_q - 1) ds_q`. -/
private theorem hasFDerivAt_modelWeight (c : Puncture → ℝ) {w : ℂ} (hw : w ≠ 0 ∧ w ≠ 1) :
    HasFDerivAt (modelWeight c) (modelSlope c w) w := by
  have hq (q : Puncture) : HasFDerivAt (fun w ↦ q.endSign * c q *
      smoothTransitionIntegral (q.endSign * (q.endCoord w).re - 1))
      ((c q * smoothTransition (q.endSign * (q.endCoord w).re - 1)) •
        (reCLM ∘L ContinuousLinearMap.mul ℝ ℂ (-(2 * π * (w - q.endCenter)))⁻¹)) w := by
    have hG := hasDerivAt_smoothTransitionIntegral (q.endSign * (q.endCoord w).re - 1)
    have hs := ((q.hasFDerivAt_re_endCoord (ne_endCenter hw q)).const_mul q.endSign).sub_const 1
    refine ((hG.comp_hasFDerivAt w hs).const_mul (q.endSign * c q)).congr_fderiv ?_
    rw [smul_smul, smul_smul]
    congr 1
    linear_combination (c q * smoothTransition (q.endSign * (q.endCoord w).re - 1)) *
      q.endSign_mul_self
  exact HasFDerivAt.fun_sum fun q _ ↦ hq q

/-- The term of the output end in the exponent `g` is at most `log (1 + |w|)` when
`c_∞ ≥ -2π`: there `±s_∞ = log |w / 2| / 2π`. -/
private theorem endSign_mul_mul_smoothTransitionIntegral_inf_le {c : Puncture → ℝ}
    (hc : -(2 * π) ≤ c inf) (w : ℂ) : inf.endSign * c inf *
      smoothTransitionIntegral (inf.endSign * (inf.endCoord w).re - 1) ≤
        Real.log (1 + ‖w‖) := by
  rw [endSign_inf, neg_one_mul, neg_one_mul, re_endCoord, endCenter_inf, endScale_inf, sub_zero,
    neg_div, neg_neg]
  set x := Real.log ‖w / 2‖ / (2 * π) - 1
  have hlog : 0 ≤ Real.log (1 + ‖w‖) := Real.log_nonneg (by linarith [norm_nonneg w])
  rcases le_total 0 (-c inf) with - | hc'
  · have hlw : Real.log ‖w / 2‖ ≤ Real.log (1 + ‖w‖) := by
      rcases eq_or_ne w 0 with rfl | hw0
      · simp
      · refine Real.log_le_log (norm_pos_iff.2 (div_ne_zero hw0 two_ne_zero)) ?_
        rw [norm_div, Complex.norm_two]
        linarith [norm_nonneg w]
    have hx : 2 * π * max x 0 ≤ Real.log (1 + ‖w‖) := by
      rcases le_total x 0 with h | h
      · simpa [max_eq_right h] using hlog
      · rw [max_eq_left h]
        have := Real.pi_pos
        calc 2 * π * x = Real.log ‖w / 2‖ - 2 * π := by simp only [x]; field_simp
          _ ≤ Real.log (1 + ‖w‖) := by linarith
    calc -c inf * smoothTransitionIntegral x ≤ 2 * π * max x 0 :=
          mul_le_mul (by linarith) (smoothTransitionIntegral_le_max x)
            (smoothTransitionIntegral_nonneg x) (by positivity)
      _ ≤ Real.log (1 + ‖w‖) := hx
  · exact (mul_nonpos_of_nonpos_of_nonneg hc' (smoothTransitionIntegral_nonneg x)).trans hlog

/-- **The weight on the input ends and at the output end.** If `c_q ≤ 0` on the input ends and
`c_q ≥ -2π` on the output end, then `e^{2g} ≤ (1 + |w|)²`. -/
private theorem exp_two_mul_modelWeight_le {c : Puncture → ℝ} (hc₀ : c zero ≤ 0)
    (hc₁ : c one ≤ 0) (hc : -(2 * π) ≤ c inf) (w : ℂ) :
    Real.exp (2 * modelWeight c w) ≤ (1 + ‖w‖) ^ 2 := by
  -- The output end contributes at most `log (1 + |w|)`, the input ends at most `0`.
  have hle : modelWeight c w ≤ Real.log (1 + ‖w‖) := by
    rw [modelWeight, ← Fintype.sum_ite_eq' inf fun _ ↦ Real.log (1 + ‖w‖)]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    rcases q with _ | _ | _
    · simpa using mul_nonpos_of_nonpos_of_nonneg hc₀ (smoothTransitionIntegral_nonneg _)
    · simpa using mul_nonpos_of_nonpos_of_nonneg hc₁ (smoothTransitionIntegral_nonneg _)
    · simpa using endSign_mul_mul_smoothTransitionIntegral_inf_le hc w
  calc Real.exp (2 * modelWeight c w) ≤ Real.exp (2 * Real.log (1 + ‖w‖)) :=
        Real.exp_le_exp.2 (by linarith)
    _ = (1 + ‖w‖) ^ 2 := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity)]
        norm_cast

attribute [local instance] InnerProductSpace.complexToReal

/-! ### The coefficient -/

/-- **The zeroth-order coefficient of the quadratic model pair of pants.** Along the constant map
`0`, for the standard complex structure and the pair-of-pants perturbation of the Hamiltonians
`(c_q / 2) ‖y‖²`, the zeroth-order part of the linearized operator is multiplication by the
complex scalar `-∑ q, c_q β(±s_q - 1) conj (1 / (-2π (w - p_q)))`, for the longitudinal
coordinate `s_q` and the center `p_q` of the end `q`. -/
theorem floerLinearizationCoeff_pairOfPants_div_two_mul_norm_sq (c : Puncture → ℝ) (z : ℝ × ℝ)
    (v : F) :
    (imInnerSymplecticForm F).floerLinearizationCoeff
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
          (equivRealProdCLM.symm z) x I) (fun _ ↦ 0) z v =
      -((∑ q, ((c q * smoothTransition (q.endSign *
          (q.endCoord (equivRealProdCLM.symm z)).re - 1) : ℝ) : ℂ) *
        (starRingEnd ℂ) ((-(2 * π * (equivRealProdCLM.symm z - q.endCenter)))⁻¹)) • v) := by
  set w := equivRealProdCLM.symm z
  rw [floerLinearizationCoeff_apply, pairOfPantsPerturbation_div_two_mul_norm_sq c w 1,
    pairOfPantsPerturbation_div_two_mul_norm_sq c w I,
    hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq,
    hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq]
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_sub,
    fderiv_fun_const_smul differentiableAt_fun_id, fderiv_fun_id,
    smul_apply, ContinuousLinearMap.id_apply,
    LinearMap.coe_toContinuousLinearMap', AlmostComplexStructure.ofComplexModule_apply, smul_smul,
    ← sub_smul, ← neg_smul]
  congr 1
  have h (A B : ℂ) : -(-2 * A * I) - I * (-2 * B * I) = 2 * A * I - 2 * B := by
    linear_combination (2 * B) * I_sq
  push_cast
  rw [h, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [endAngularForm_apply]
  generalize (-(2 * (π : ℂ) * (w - q.endCenter)))⁻¹ = κ
  apply Complex.ext <;> simp <;> ring

/-! ### The data of the model operator -/

/-- The constant complex structure `i` of the model operator. -/
private abbrev modelComplexStructure : ℝ × ℝ → F → F →L[ℝ] F :=
  fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The pair-of-pants perturbation of the Hamiltonians `(c_q / 2) ‖y‖²`, evaluated on the tangent
vector `v` of `S`, in the real coordinates of `ℂ`. -/
private abbrev modelPerturbation (c : Puncture → ℝ) (v : ℂ) : ℝ × ℝ → F → ℝ :=
  fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x v

variable (F) in
/-- The realization `D : W^{1,2}_0(S, F) → L²(S, F)` of the linearized operator of the quadratic
model pair of pants along the constant map `0`. -/
private abbrev modelOperator (c : Puncture → ℝ) :=
  (imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
    cylindricalWeight modelComplexStructure (modelPerturbation c 1) (modelPerturbation c I)
    (fun _ ↦ 0)

/-- The derivative of the exponent `g` is the zeroth-order coefficient of the model operator:
`C v = -(∂s g + ∂t g i) v`. -/
private theorem floerLinearizationCoeff_eq_modelSlope (c : Puncture → ℝ) (z : ℝ × ℝ) (v : F) :
    (imInnerSymplecticForm F).floerLinearizationCoeff modelComplexStructure
        (modelPerturbation c 1) (modelPerturbation c I) (fun _ ↦ 0) z v =
      -(modelSlope c (equivRealProdCLM.symm z) 1 • v +
        modelSlope c (equivRealProdCLM.symm z) I • (I • v)) := by
  rw [floerLinearizationCoeff_pairOfPants_div_two_mul_norm_sq, ← Complex.coe_smul,
    ← Complex.coe_smul, smul_smul, ← add_smul]
  congr 2
  simp only [modelSlope, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.mul_apply', reCLM_apply,
    smul_eq_mul]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  generalize (-(2 * (π : ℂ) * (equivRealProdCLM.symm z - q.endCenter)))⁻¹ = κ
  apply Complex.ext <;> simp

/-- **The conjugated cokernel equation.** If the formal adjoint of the model operator annihilates
a covector field `η` at `z`, then `∂s η + (∂t η) ∘ i + (∂s g) η + (∂t g) η ∘ i = 0` at `z`: the
weighted field `e^g η` satisfies the Cauchy–Riemann equation there. -/
private theorem cauchyRiemann_of_floerLinearizationAdjoint_eq_zero (c : Puncture → ℝ)
    {η : ℝ × ℝ → F →L[ℝ] ℝ} {z : ℝ × ℝ} (hη : DifferentiableAt ℝ η z)
    (hD : (imInnerSymplecticForm F).floerLinearizationAdjoint modelComplexStructure
        (modelPerturbation c 1) (modelPerturbation c I) (fun _ ↦ 0) η z = 0) (u : F) :
    fderiv ℝ η z (1, 0) u + modelSlope c (equivRealProdCLM.symm z) 1 * η z u +
      (fderiv ℝ η z (0, 1) (I • u) + modelSlope c (equivRealProdCLM.symm z) I * η z (I • u)) =
        0 := by
  rw [floerLinearizationAdjoint_eq_neg hη (differentiableAt_const _), fderiv_fun_const,
    neg_eq_zero] at hD
  have h := congrArg (fun T : F →L[ℝ] ℝ ↦ T u) hD
  simp only [Pi.zero_apply, zero_apply, zero_sub,
    add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    neg_apply, floerLinearizationCoeff_eq_modelSlope, map_neg, neg_neg,
    map_add, map_smul, LinearMap.coe_toContinuousLinearMap',
    AlmostComplexStructure.ofComplexModule_apply, ContinuousLinearMap.comp_neg] at h
  rw [stdComplexLineReal_eq, stdComplexLineImag_eq, smul_eq_mul, smul_eq_mul] at h
  linear_combination h

/-! ### The cokernel of the model operator -/

/-- **The components of the weighted cokernel field are holomorphic.** If the formal adjoint of
the model operator annihilates a differentiable covector field `η` at every point of `S`, then for
every vector `v` the function `w ↦ θ(w) v - i θ(w) (i v)` of the weighted field `θ = e^g η` is
holomorphic on `ℂ ∖ {0, 1}`. -/
private theorem differentiableOn_exp_smul_apply_sub_I_mul (c : Puncture → ℝ)
    {η : ℝ × ℝ → F →L[ℝ] ℝ} (hη : ∀ z ∈ thricePuncturedSphereReal, DifferentiableAt ℝ η z)
    (hD : ∀ z ∈ thricePuncturedSphereReal,
      (imInnerSymplecticForm F).floerLinearizationAdjoint modelComplexStructure
        (modelPerturbation c 1) (modelPerturbation c I) (fun _ ↦ 0) η z = 0) (v : F) :
    DifferentiableOn ℂ (fun w : ℂ ↦
      ((Real.exp (modelWeight c w) * η (equivRealProdCLM w) v : ℝ) : ℂ) -
        I * (Real.exp (modelWeight c w) * η (equivRealProdCLM w) (I • v) : ℝ))
      ({0, 1} : Set ℂ)ᶜ := by
  intro w hw
  have hw' : w ≠ 0 ∧ w ≠ 1 := by simpa [not_or] using hw
  have hz : equivRealProdCLM w ∈ thricePuncturedSphereReal := by
    rw [thricePuncturedSphereReal_def, Set.mem_ofPred_eq, equivRealProdCLM.symm_apply_apply]
    exact hw'
  -- The real derivative of `w ↦ e^{g(w)} η(w) u`.
  have hθ (u : F) : HasFDerivAt (fun w : ℂ ↦ Real.exp (modelWeight c w) * η (equivRealProdCLM w) u)
      (Real.exp (modelWeight c w) • (ContinuousLinearMap.apply ℝ ℝ u ∘L
          fderiv ℝ η (equivRealProdCLM w) ∘L (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) +
        (η (equivRealProdCLM w) u * Real.exp (modelWeight c w)) • modelSlope c w) w := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp w
      ((hη _ hz).hasFDerivAt.comp w equivRealProdCLM.hasFDerivAt))
    exact ((hasFDerivAt_modelWeight c hw').exp.mul h1).congr_fderiv (by
      ext h
      simp only [equivRealProdCLM_apply, comp_apply, ContinuousLinearMap.apply_apply, add_apply,
        smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul,
        add_right_inj]
      ring)
  have hcr := cauchyRiemann_of_floerLinearizationAdjoint_eq_zero c (hη _ hz) (hD _ hz)
  have hφ := (Complex.ofRealCLM.hasFDerivAt.comp w (hθ v)).sub
    ((Complex.ofRealCLM.hasFDerivAt.comp w (hθ (I • v))).const_mul I)
  refine ((differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero
    hφ.differentiableAt).2 ?_).differentiableWithinAt
  rw [conjWirtingerDeriv_apply, hφ.fderiv]
  -- The real and imaginary parts are the conjugated cokernel equation at `v` and at `i v`.
  have h₁ := hcr v
  have h₂ := hcr (I • v)
  simp only [smul_smul, I_mul_I, neg_one_smul, map_neg] at h₂
  simp only [equivRealProdCLM.symm_apply_apply] at h₁ h₂
  have he1 : (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) 1 = (1, 0) := by simp [equivRealProdCLM_apply]
  have heI : (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) I = (0, 1) := by simp [equivRealProdCLM_apply]
  simp only [sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.apply_apply, ofRealCLM_apply, he1, heI, mul_one]
  refine mul_eq_zero_of_right _ ?_
  set z := equivRealProdCLM w
  set e := Real.exp (modelWeight c w)
  apply Complex.ext
  · simp
    linear_combination e * h₁
  · simp
    linear_combination -e * h₂

omit [FiniteDimensional ℂ F] in
/-- **The pointwise weighted bound.** If `e^{2g(w)} ≤ (1 + |w|)²`, the component
`e^{g(w)} (η(w) v - i η(w) (i v))` of the weighted field satisfies
`‖·‖² / (1 + |w|)² ≤ 4 ‖v‖² ‖η(w)‖²`. -/
private theorem norm_sq_div_le_of_exp_two_mul_modelWeight_le {c : Puncture → ℝ} {w : ℂ}
    (hw : Real.exp (2 * modelWeight c w) ≤ (1 + ‖w‖) ^ 2) (η : F →L[ℝ] ℝ) (v : F) :
    ‖((Real.exp (modelWeight c w) * η v : ℝ) : ℂ) -
        I * (Real.exp (modelWeight c w) * η (I • v) : ℝ)‖ ^ 2 / (1 + ‖w‖) ^ 2 ≤
      4 * ‖v‖ ^ 2 * ‖η‖ ^ 2 := by
  set e := Real.exp (modelWeight c w)
  have hnorm : ‖((e * η v : ℝ) : ℂ) - I * (e * η (I • v) : ℝ)‖ ≤ 2 * e * ‖η‖ * ‖v‖ := by
    have h1 : |η v| ≤ ‖η‖ * ‖v‖ := η.le_opNorm v
    have h2 : |η (I • v)| ≤ ‖η‖ * ‖v‖ := by simpa [norm_smul] using η.le_opNorm (I • v)
    have he : 0 < e := Real.exp_pos _
    calc ‖((e * η v : ℝ) : ℂ) - I * (e * η (I • v) : ℝ)‖ ≤ e * |η v| + e * |η (I • v)| := by
          refine (norm_sub_le _ _).trans_eq ?_
          simp [e]
      _ ≤ 2 * e * ‖η‖ * ‖v‖ := by nlinarith
  have hexp : e ^ 2 ≤ (1 + ‖w‖) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    simpa using hw
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ (2 * e * ‖η‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = 4 * ‖v‖ ^ 2 * ‖η‖ ^ 2 * e ^ 2 := by ring
    _ ≤ 4 * ‖v‖ ^ 2 * ‖η‖ ^ 2 * (1 + ‖w‖) ^ 2 := by gcongr

/-- **Square-integrable cokernel fields vanish.** A differentiable covector field on `S`,
square integrable there and annihilated by the formal adjoint of the quadratic model operator with
`c_q ≤ 0` on the input ends and `c_q ≥ -2π` on the output end, vanishes on `S`. -/
private theorem eqOn_zero_of_floerLinearizationAdjoint_pairOfPants_div_two_mul_norm_sq_eq_zero
    {c : Puncture → ℝ} (hc₀ : c zero ≤ 0) (hc₁ : c one ≤ 0) (hc : -(2 * π) ≤ c inf)
    {η : ℝ × ℝ → F →L[ℝ] ℝ} (hη : ∀ z ∈ thricePuncturedSphereReal, DifferentiableAt ℝ η z)
    (hD : ∀ z ∈ thricePuncturedSphereReal,
      (imInnerSymplecticForm F).floerLinearizationAdjoint modelComplexStructure
        (modelPerturbation c 1) (modelPerturbation c I) (fun _ ↦ 0) η z = 0)
    (hi : IntegrableOn (fun z ↦ ‖η z‖ ^ 2) thricePuncturedSphereReal) :
    EqOn η 0 thricePuncturedSphereReal := by
  have hpre : equivRealProdCLM ⁻¹' thricePuncturedSphereReal = ({0, 1} : Set ℂ)ᶜ := by
    ext w
    rw [Set.mem_preimage, thricePuncturedSphereReal_def, Set.mem_ofPred_eq,
      equivRealProdCLM.symm_apply_apply]
    simp [not_or]
  have hiℂ : IntegrableOn (fun w : ℂ ↦ ‖η (equivRealProdCLM w)‖ ^ 2) ({0, 1} : Set ℂ)ᶜ := by
    rw [← hpre]
    exact (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      equivRealProdCLM.toHomeomorph.measurableEmbedding).2 hi
  have hm : MeasurableSet ({0, 1} : Set ℂ)ᶜ :=
    ((Set.toFinite _).isClosed.isOpen_compl).measurableSet
  intro z hz
  refine ContinuousLinearMap.ext fun v ↦ ?_
  set f := fun w : ℂ ↦ ((Real.exp (modelWeight c w) * η (equivRealProdCLM w) v : ℝ) : ℂ) -
    I * (Real.exp (modelWeight c w) * η (equivRealProdCLM w) (I • v) : ℝ)
  have hf := differentiableOn_exp_smul_apply_sub_I_mul c hη hD v
  -- `f` is square integrable for the weight `(1 + |w|)⁻²`.
  have hint : IntegrableOn (fun w ↦ ‖f w‖ ^ 2 / (1 + ‖w‖) ^ 2) ({0, 1} : Set ℂ)ᶜ := by
    refine (hiℂ.const_mul (4 * ‖v‖ ^ 2)).mono'
      (((hf.continuousOn.norm.pow 2).div
        (by fun_prop : Continuous fun w : ℂ ↦ (1 + ‖w‖) ^ 2).continuousOn
        fun w _ ↦ by positivity).aestronglyMeasurable hm) ?_
    refine (ae_restrict_iff' hm).2 (Eventually.of_forall fun w _ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact norm_sq_div_le_of_exp_two_mul_modelWeight_le (exp_two_mul_modelWeight_le hc₀ hc₁ hc w)
      (η (equivRealProdCLM w)) v
  have h0 := HolomorphicFunctions.eqOn_zero_of_integrableOn_sq_norm_div_one_add_norm_sq
    (Set.toFinite _) hf hint (x := equivRealProdCLM.symm z)
    (by rw [← hpre]; simpa using hz)
  have hre := congrArg Complex.re h0
  simp only [equivRealProdCLM.apply_symm_apply, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, sub_zero,
    one_mul, Pi.zero_apply, Complex.zero_re] at hre
  simpa [Real.exp_ne_zero] using hre

/-! ### The model operator -/

omit [FiniteDimensional ℂ F] in
/-- The quadratic Hamiltonians are smooth. -/
private theorem contDiff_div_two_mul_norm_sq (c : Puncture → ℝ) (q : Puncture) {n : ℕ∞} :
    ContDiff ℝ n (uncurry fun (_ : ℝ) (y : F) ↦ c q / 2 * ‖y‖ ^ 2) :=
  contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd)

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- In the positive end chart of the end `q`, the end Hamiltonian of the quadratic Hamiltonians
`(c_q / 2) ‖y‖²` is `(±c_q / 2) ‖y‖²`, with the sign of the end. -/
theorem positiveEndHamiltonian_div_two_mul_norm_sq (c : Puncture → ℝ) (q : Puncture) :
    positiveEndHamiltonian (fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) q =
      fun _ y ↦ q.endSign * c q / 2 * ‖y‖ ^ 2 := by
  funext t y
  rw [positiveEndHamiltonian_apply]
  ring

omit [FiniteDimensional ℂ F] in
/-- The pair-of-pants perturbation of the quadratic Hamiltonians `(c_q / 2) ‖y‖²`, evaluated on a
tangent vector `v` of `S`, is smooth on `S`, jointly in the point of `S` and the target point. -/
theorem contDiffAt_uncurry_pairOfPantsPerturbation_div_two_mul_norm_sq (c : Puncture → ℝ) (v : ℂ)
    {n : ℕ∞} {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : F) :
    ContDiffAt ℝ n (uncurry fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
      (equivRealProdCLM.symm z) x v) (z, x) := by
  have hP := contDiffAt_pairOfPantsPerturbation_prod (n := n)
    (H := fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) (fun _ ↦ fun _ ↦ rfl)
    (fun q ↦ contDiff_div_two_mul_norm_sq c q) hz x
  have hm : ContDiffAt ℝ n (fun p : (ℝ × ℝ) × F ↦ (equivRealProdCLM.symm p.1, p.2)) (z, x) :=
    ((equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.comp contDiff_fst).prodMk
      contDiff_snd |>.contDiffAt
  have h2 := ContDiffAt.comp (g := fun p : ℂ × F ↦ pairOfPantsPerturbation
      (fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) p.1 p.2) (z, x) hP hm
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp (z, x) h2

/-- The constant map `0` solves the Floer equation of the pair-of-pants perturbation of the
Hamiltonians `(c_q / 2) ‖y‖²`: its perturbed derivative vanishes. -/
theorem perturbedFDeriv_pairOfPants_div_two_mul_norm_sq (c : Puncture → ℝ) (z : ℝ × ℝ) :
    (imInnerSymplecticForm F).perturbedFDeriv
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0) z = 0 := by
  have h (v : ℂ) : (imInnerSymplecticForm F).hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) y v) 0 = 0 := by
    rw [pairOfPantsPerturbation_div_two_mul_norm_sq,
      hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq]
    exact smul_zero _
  rw [perturbedFDeriv_fun_const, neg_eq_zero]
  ext <;> simp [hamiltonianOneForm_apply, h]

/-- A map that vanishes near a point solves there the Floer equation of the pair-of-pants
perturbation of the Hamiltonians `(c_q / 2) ‖y‖²`, for the standard complex structure, as the
constant map `0` does. -/
theorem isComplexLinearMap_perturbedFDeriv_pairOfPants_div_two_mul_norm_sq_of_eventuallyEq_zero
    (c : Puncture → ℝ) {u : ℝ × ℝ → F} {z : ℝ × ℝ} (h : u =ᶠ[𝓝 z] fun _ ↦ 0) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.ofComplexModule F)
      ((imInnerSymplecticForm F).perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
          (equivRealProdCLM.symm z) x I)
        u z : ℝ × ℝ →ₗ[ℝ] F) := by
  rw [perturbedFDeriv_congr_of_eventuallyEq _ _ _ h,
    perturbedFDeriv_pairOfPants_div_two_mul_norm_sq, ContinuousLinearMap.toLinearMap_zero]
  exact isComplexLinearMap_zero _ _

/-! ### The end data of the model -/

/-- The constant orbit `0` is a one-periodic orbit of the end Hamiltonian `(±c_q / 2) ‖y‖²` of
the quadratic Hamiltonians at every end `q`. -/
theorem hasDerivAt_zero_positiveEndHamiltonian_div_two_mul_norm_sq (c : Puncture → ℝ)
    (q : Puncture) (t : ℝ) :
    HasDerivAt (fun _ ↦ (0 : F)) ((imInnerSymplecticForm F).hamiltonianVectorField
      (positiveEndHamiltonian (fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) q t) 0) t := by
  rw [positiveEndHamiltonian_div_two_mul_norm_sq,
    hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq]
  simpa using hasDerivAt_const t (0 : F)

/-- The end Hamiltonians `(±c_q / 2) ‖y‖²` of the quadratic Hamiltonians have Lipschitz
suspensions. -/
theorem lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian_div_two_mul_norm_sq
    (c : Puncture → ℝ) (q : Puncture) :
    LipschitzWith (2 * ‖q.endSign * c q / 2‖₊)
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
        (positiveEndHamiltonian (fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) q)) := by
  rw [positiveEndHamiltonian_div_two_mul_norm_sq]
  exact lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq _

/-- If `c_q ∉ 2πℤ`, the constant orbit `0` of the end Hamiltonian `(±c_q / 2) ‖y‖²` of the
quadratic Hamiltonians at the end `q` is nondegenerate. -/
theorem isNondegenerateFixedPt_zero_positiveEndHamiltonian_div_two_mul_norm_sq
    {c : Puncture → ℝ} (hc' : ∀ q (k : ℤ), c q ≠ 2 * π * k) (q : Puncture) :
    IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow
        (positiveEndHamiltonian (fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) q)
        (lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian_div_two_mul_norm_sq
          c q) 0 1) 0 := by
  have h := isNondegenerateFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_zero (G := F)
    (q.endSign * c q / 2) (lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq _)
    (s := 0) (t := 1) fun k hk ↦ by
      rcases q.endSign_eq_one_or_eq_neg_one with hq | hq <;> rw [hq] at hk
      · exact hc' q k (by linarith)
      · exact hc' q (-k) (by push_cast; linarith)
  convert h using 3
  rw [positiveEndHamiltonian_div_two_mul_norm_sq]

/-- **The Conley–Zehnder index of the model end orbits.** In the positive end chart of the end `q`,
the constant orbit `0` of the end Hamiltonian `(±c_q / 2) ‖y‖²` of the quadratic Hamiltonians has
Conley–Zehnder index `-n (⌊±c_q / 2π⌋ + ⌈±c_q / 2π⌉)`, where `n` is the complex dimension of `F`
and `±` the sign of the end. -/
theorem orbitConleyZehnderIndex_zero_positiveEndHamiltonian_div_two_mul_norm_sq
    (c : Puncture → ℝ) (q : Puncture)
    (hH : ContDiff ℝ 2 (uncurry (positiveEndHamiltonian (fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) q))) :
    (imInnerSymplecticForm F).orbitConleyZehnderIndex hH
        (continuous_const : Continuous fun _ : ℝ ↦ (0 : F)) =
      -(Module.finrank ℂ F : ℝ) *
        (⌊q.endSign * c q / (2 * π)⌋ + ⌈q.endSign * c q / (2 * π)⌉ : ℤ) := by
  rw [orbitConleyZehnderIndex_congr _ hH continuous_const
    (contDiff_div_two_mul_norm_sq (fun q ↦ q.endSign * c q) q) continuous_const
    (positiveEndHamiltonian_div_two_mul_norm_sq c q) rfl, orbitConleyZehnderIndex_mul_norm_sq,
    div_div]

/-- **The model end orbits in the bijective range.** For `-2π < c_q < 0`, the range in which the
model operator is bijective, the constant orbit `0` of the end Hamiltonian `(±c_q / 2) ‖y‖²` in
the positive end chart of the end `q` has Conley–Zehnder index `±n`: `n` on the input ends and
`-n` on the output end. -/
theorem orbitConleyZehnderIndex_zero_positiveEndHamiltonian_div_two_mul_norm_sq_of_mem_Ioo
    {c : Puncture → ℝ} {q : Puncture} (hc : c q ∈ Set.Ioo (-(2 * π)) 0)
    (hH : ContDiff ℝ 2 (uncurry (positiveEndHamiltonian (fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) q))) :
    (imInnerSymplecticForm F).orbitConleyZehnderIndex hH
        (continuous_const : Continuous fun _ : ℝ ↦ (0 : F)) = q.endSign * Module.finrank ℂ F := by
  rw [orbitConleyZehnderIndex_zero_positiveEndHamiltonian_div_two_mul_norm_sq]
  have h₀ : -1 < c q / (2 * π) := by rw [lt_div_iff₀ two_pi_pos]; linarith [hc.1]
  have h₁ : c q / (2 * π) < 0 := div_neg_of_neg_of_pos hc.2 two_pi_pos
  rcases q.endSign_eq_one_or_eq_neg_one with hq | hq
  · have hfl : ⌊c q / (2 * π)⌋ = -1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by
      push_cast; linarith⟩
    have hce : ⌈c q / (2 * π)⌉ = 0 := Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by
      push_cast; linarith⟩
    rw [hq, one_mul, hfl, hce]
    push_cast
    ring
  · have hfl : ⌊-(c q / (2 * π))⌋ = 0 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by
      push_cast; linarith⟩
    have hce : ⌈-(c q / (2 * π))⌉ = 1 := Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by
      push_cast; linarith⟩
    rw [hq, neg_one_mul, neg_div, hfl, hce]
    push_cast
    ring

/-- A map of the end cylinder that vanishes near a point has vanishing slice defect there for the
end Hamiltonian `(±c_q / 2) ‖y‖²` of the quadratic Hamiltonians. -/
theorem sliceDefect_positiveEndHamiltonian_div_two_mul_norm_sq_eq_zero_of_eventuallyEq_zero
    (c : Puncture → ℝ) (q : Puncture) {v : ℝ × ℝ → F} {ζ : ℝ × ℝ} (h : v =ᶠ[𝓝 ζ] fun _ ↦ 0) :
    sliceDefect (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField
      (positiveEndHamiltonian (fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) q t)) v ζ = 0 :=
  sliceDefect_eq_zero_of_eventuallyEq (x := fun _ ↦ 0)
    (hasDerivAt_zero_positiveEndHamiltonian_div_two_mul_norm_sq c q ζ.2) h

/-- The coefficient field of the quadratic model operator on conformal jets is essentially
bounded. -/
private theorem memLp_floerConformalJetCoeff_model (c : Puncture → ℝ) :
    MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff cylindricalWeight
      modelComplexStructure (modelPerturbation c 1) (modelPerturbation c I) (fun _ ↦ 0)) ∞
      (volume.restrict thricePuncturedSphereReal) :=
  memLp_floerConformalJetCoeff_pairOfPants (imInnerSymplecticForm F)
    (H := fun q _ y ↦ c q / 2 * ‖y‖ ^ 2) (fun _ _ ↦ rfl) (fun q ↦ contDiff_div_two_mul_norm_sq c q)
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ _ ↦ contDiffAt_const)
    (fun _ hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation_div_two_mul_norm_sq c 1 hz 0)
    (fun _ hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation_div_two_mul_norm_sq c I hz 0)
    contDiffOn_const
    (Jq := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ ↦ contDiff_const) le_rfl
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ _ _ ↦
      isComplexLinearMap_perturbedFDeriv_pairOfPants_div_two_mul_norm_sq_of_eventuallyEq_zero c
        EventuallyEq.rfl) (Cu := 0) (Cδ := 0)
    (fun _ _ _ _ ↦ by simp) (fun q ζ _ _ ↦ by
      rw [sliceDefect_positiveEndHamiltonian_div_two_mul_norm_sq_eq_zero_of_eventuallyEq_zero c q
        (v := (fun _ ↦ (0 : F)) ∘ positiveEndChart q) EventuallyEq.rfl, norm_zero])

/-- **The cokernel of the quadratic model pair of pants vanishes.** Let `F` be a
finite-dimensional complex inner product space with the symplectic form `Im ⟪·, ·⟫` and the complex
structure `i`. If `c_q ≤ 0` on the input ends at `0` and `1` and `c_q ≥ -2π` on the output end at
`∞`, the realization `D : W^{1,2}_0(S, F) → L²(S, F)` of the linearized operator of the
pair-of-pants perturbation of the Hamiltonians `(c_q / 2) ‖y‖²`, along the constant map `0`, has
dense range: every element of `L²` orthogonal to its range vanishes. -/
theorem denseRange_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq
    {c : Puncture → ℝ} (hc₀ : c zero ≤ 0) (hc₁ : c one ≤ 0) (hc : -(2 * π) ≤ c inf) :
    DenseRange ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)) := by
  -- The statement spells out the private abbreviation `modelOperator F c`.
  change DenseRange (modelOperator F c)
  set D := modelOperator F c
  -- The orthogonal complement is taken for the inner product of `L²` built from the real inner
  -- product `Re ⟪·, ·⟫` of `F`, the one in which cokernel elements are regular.
  let _ : InnerProductSpace ℝ (Lp F 2 (volume.restrict thricePuncturedSphereReal)) :=
    L2.innerProductSpace
  have hU : IsOpen thricePuncturedSphereReal := isWeight_cylindricalWeight.isOpen
  have hbot : (LinearMap.range D.toLinearMap)ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun h hh ↦ ?_
    obtain ⟨η, hηc, hηae, hD⟩ := exists_contDiffOn_ae_eq_forall_floerLinearizationAdjoint_eq_zero
      isWeight_cylindricalWeight (fun _ _ ↦ contDiffAt_const)
      (fun _ _ ↦ by ext v; simp [AlmostComplexStructure.ofComplexModule_apply, smul_smul])
      (fun _ hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation_div_two_mul_norm_sq c 1 hz 0)
      (fun _ hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation_div_two_mul_norm_sq c I hz 0)
      (fun _ _ ↦ contDiffAt_const) (memLp_floerConformalJetCoeff_model c) hh
    have hη (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : DifferentiableAt ℝ η z :=
      ((hηc.contDiffAt (hU.mem_nhds hz)).differentiableAt two_ne_zero)
    obtain ⟨hnorm, hi⟩ := Lp.integral_norm_sq_eq_and_integrable_of_innerSL_ae_eq hηae
    have hη0 := eqOn_zero_of_floerLinearizationAdjoint_pairOfPants_div_two_mul_norm_sq_eq_zero
      hc₀ hc₁ hc hη hD hi
    rw [setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by simp [hη0 hz]] at hnorm
    simpa using hnorm.symm
  have htop := Submodule.topologicalClosure_eq_top_iff.2 hbot
  rw [DenseRange, dense_iff_closure_eq, ← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range,
    ← Submodule.topologicalClosure_coe, htop, Submodule.top_coe]

/-- **The quadratic model pair of pants is Fredholm.** If no `c_q` is a multiple of `2π`, so that
the origin is a nondegenerate one-periodic orbit of each `(c_q / 2) ‖y‖²`, the realization
`D : W^{1,2}_0(S, F) → L²(S, F)` of the linearized operator of the pair-of-pants perturbation of
these Hamiltonians, along the constant map `0`, is Fredholm. -/
theorem isFredholm_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq
    {c : Puncture → ℝ} (hc' : ∀ q (k : ℤ), c q ≠ 2 * π * k) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)).IsFredholm := by
  -- The constant map `0` is a pair of pants asymptotic to the nondegenerate origin at each end.
  refine isFredholm_floerConformalSobolevOperator_pairOfPants (imInnerSymplecticForm F)
    (fun _ _ ↦ imInnerSymplecticForm_apply _ _) (H := fun q _ y ↦ c q / 2 * ‖y‖ ^ 2) (fun _ _ ↦ rfl)
    (fun q ↦ contDiff_div_two_mul_norm_sq c q)
    (lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian_div_two_mul_norm_sq c)
    (x := fun _ _ ↦ 0) (hasDerivAt_zero_positiveEndHamiltonian_div_two_mul_norm_sq c)
    (fun _ _ ↦ rfl) (isNondegenerateFixedPt_zero_positiveEndHamiltonian_div_two_mul_norm_sq hc')
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ ↦ contDiff_const)
    (fun _ _ ↦ imInnerSymplecticForm_compatible) (fun _ ↦ contDiff_const) (R₁ := 2)
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ contDiffAt_const)
    (fun _ hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation_div_two_mul_norm_sq c 1 hz 0)
    (fun _ hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation_div_two_mul_norm_sq c I hz 0)
    (fun _ _ ↦ contDiffAt_const)
    (fun _ _ ↦ imInnerSymplecticForm_compatible)
    (fun _ _ _ _ ↦
      isComplexLinearMap_perturbedFDeriv_pairOfPants_div_two_mul_norm_sq_of_eventuallyEq_zero c
        EventuallyEq.rfl)
    (fun _ ↦ tendsto_const_nhds.tendstoUniformlyOn_const _) fun q ↦ ?_
  have h (ζ : ℝ × ℝ) :=
    sliceDefect_positiveEndHamiltonian_div_two_mul_norm_sq_eq_zero_of_eventuallyEq_zero c q
      (v := (fun _ ↦ (0 : F)) ∘ positiveEndChart q) (ζ := ζ) EventuallyEq.rfl
  simp only [h]
  exact tendsto_const_nhds.tendstoUniformlyOn_const _

/-- **The quadratic model pair of pants is onto.** If `c_q ≤ 0` on the input ends at `0` and `1`,
`c_q ≥ -2π` on the output end at `∞`, and no `c_q` is a multiple of `2π`, the realization
`D : W^{1,2}_0(S, F) → L²(S, F)` of the linearized operator of the pair-of-pants perturbation of
the Hamiltonians `(c_q / 2) ‖y‖²`, along the constant map `0`, is onto. -/
theorem surjective_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq
    {c : Puncture → ℝ} (hc₀ : c zero ≤ 0) (hc₁ : c one ≤ 0) (hc : -(2 * π) ≤ c inf)
    (hc' : ∀ q (k : ℤ), c q ≠ 2 * π * k) :
    Surjective ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)) := by
  have hF := isFredholm_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq (F := F) hc'
  -- The range is closed and dense.
  have hcl := hF.closedComplemented_range.isClosed
  simp only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] at hcl
  rw [← Set.range_eq_univ, ← hcl.closure_eq,
    (denseRange_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq hc₀ hc₁
      hc).closure_range]

end TauCeti.SymplecticForm
