/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal
public import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Integral
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Covector
import TauCeti.Geometry.Symplectic.Floer.Linearization.Quadratic
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Complex.ThricePuncturedSphere.End.SmoothTransition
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
zeroth-order coefficient of `D` is `-(∂s g + ∂t g i)` for the exponent `g = ∑ q, ±c_q G(±s_q - 1)`
(`TauCeti.Floer.pairOfPantsQuadraticExponent`), with `G` the primitive of the smooth transition
vanishing on `(-∞, 0]` (`TauCeti.smoothTransitionIntegral`): the derivative of the longitudinal
coordinate is the real part of that of the end coordinate
(`TauCeti.ThricePuncturedSphere.Puncture.hasFDerivAt_re_endCoord`), whose imaginary part is the
angular form `dt_q` carrying the perturbation. So the weighted field `θ = e^g η` satisfies the
Cauchy–Riemann equation `∂s θ + (∂t θ) ∘ i = 0` on `S`. On the input ends `g ≤ 0`, since `c_q ≤ 0`,
and on the output end `g ≤ log (1 + |w|)`, since `c_q ≥ -2π`
(`TauCeti.ThricePuncturedSphere.Puncture.neg_mul_smoothTransitionIntegral_endCoord_inf_le_log`); so
`η = 0` by Liouville's theorem in weighted `L²` for such covector fields
(`TauCeti.HolomorphicFunctions.eqOn_zero_preimage_of_integrableOn_sq_norm_of_le_log`).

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

namespace TauCeti

namespace Floer

open ThricePuncturedSphere ThricePuncturedSphere.Puncture

/-! ### The exponent conjugating the model operator to the Cauchy–Riemann operator -/

/-- The exponent `g = ∑ q, ±c_q G(±s_q - 1)` for the quadratic Hamiltonians `(c_q / 2) ‖y‖²`, in the
coordinate `w` of `S`, where `s_q` is the longitudinal coordinate of the end `q` and `G` the
primitive of the smooth transition vanishing on `(-∞, 0]`. The weight `e^{-g}` conjugates the
linearized operator of the quadratic model pair of pants to the Cauchy–Riemann operator, and `e^g`
does the same for its formal adjoint. -/
def pairOfPantsQuadraticExponent (c : Puncture → ℝ) (w : ℂ) : ℝ :=
  ∑ q, q.endSign * c q * smoothTransitionIntegral (q.endSign * (q.endCoord w).re - 1)

/-- The defining formula of the exponent `g`. -/
theorem pairOfPantsQuadraticExponent_def (c : Puncture → ℝ) (w : ℂ) :
    pairOfPantsQuadraticExponent c w =
      ∑ q, q.endSign * c q * smoothTransitionIntegral (q.endSign * (q.endCoord w).re - 1) := by
  rw [pairOfPantsQuadraticExponent]

/-- The derivative `∑ q, c_q β(±s_q - 1) ds_q` of the exponent `g`, where `ds_q` is the real part
of the differential of the end coordinate. -/
def pairOfPantsQuadraticExponentDeriv (c : Puncture → ℝ) (w : ℂ) : ℂ →L[ℝ] ℝ :=
  ∑ q, (c q * smoothTransition (q.endSign * (q.endCoord w).re - 1)) •
    (reCLM ∘L ContinuousLinearMap.mul ℝ ℂ (-(2 * π * (w - q.endCenter)))⁻¹)

/-- The defining formula of the derivative of the exponent `g`. -/
theorem pairOfPantsQuadraticExponentDeriv_def (c : Puncture → ℝ) (w : ℂ) :
    pairOfPantsQuadraticExponentDeriv c w =
      ∑ q, (c q * smoothTransition (q.endSign * (q.endCoord w).re - 1)) •
        (reCLM ∘L ContinuousLinearMap.mul ℝ ℂ (-(2 * π * (w - q.endCenter)))⁻¹) := by
  rw [pairOfPantsQuadraticExponentDeriv]

/-- On `S` the exponent `g` has derivative `dg = ∑ q, c_q β(±s_q - 1) ds_q`. -/
theorem hasFDerivAt_pairOfPantsQuadraticExponent (c : Puncture → ℝ) {w : ℂ} (hw : w ≠ 0 ∧ w ≠ 1) :
    HasFDerivAt (pairOfPantsQuadraticExponent c) (pairOfPantsQuadraticExponentDeriv c w) w := by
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

end Floer

namespace SymplecticForm

open Floer ThricePuncturedSphere ThricePuncturedSphere.Puncture

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-! ### The perturbation -/

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The pair-of-pants perturbation of the Hamiltonians `(c_q / 2) ‖y‖²`, evaluated on a tangent
vector `v` of `S`, is `a ‖y‖²` for a scalar `a` depending on the point of `S`. -/
theorem pairOfPantsPerturbation_div_two_mul_norm_sq (c : Puncture → ℝ) (w v : ℂ) :
    (fun y : F ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2) w y v) = fun y ↦
      (∑ q, smoothTransition (q.endSign * (q.endCoord w).re - 1) * (c q / 2) *
        q.endAngularForm w v) * ‖y‖ ^ 2 := by
  funext y
  simp only [pairOfPantsPerturbation_def, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-! ### The size of the exponent -/

/-- **The weight on the input ends and at the output end.** If `c_q ≤ 0` on the input ends and
`c_q ≥ -2π` on the output end, then `g ≤ log (1 + |w|)`. -/
private theorem pairOfPantsQuadraticExponent_le_log {c : Puncture → ℝ} (hc₀ : c zero ≤ 0)
    (hc₁ : c one ≤ 0) (hc : -(2 * π) ≤ c inf) (w : ℂ) :
    pairOfPantsQuadraticExponent c w ≤ Real.log (1 + ‖w‖) := by
  -- The output end contributes at most `log (1 + |w|)`, the input ends at most `0`.
  rw [pairOfPantsQuadraticExponent, ← Fintype.sum_ite_eq' inf fun _ ↦ Real.log (1 + ‖w‖)]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rcases q with _ | _ | _
  · simpa using mul_nonpos_of_nonpos_of_nonneg hc₀ (smoothTransitionIntegral_nonneg _)
  · simpa using mul_nonpos_of_nonpos_of_nonneg hc₁ (smoothTransitionIntegral_nonneg _)
  · simpa using neg_mul_smoothTransitionIntegral_endCoord_inf_le_log hc w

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
  refine (floerLinearizationCoeff_mul_norm_sq (pairOfPantsPerturbation_div_two_mul_norm_sq c _ 1)
    (pairOfPantsPerturbation_div_two_mul_norm_sq c _ I) v).trans ?_
  rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← sub_smul]
  congr 2
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [endAngularForm_apply]
  generalize (-(2 * (π : ℂ) * (equivRealProdCLM.symm z - q.endCenter)))⁻¹ = κ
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

/-- **The zeroth-order coefficient as the derivative of an exponent.** Along the constant map `0`,
the zeroth-order part of the linearized operator of the quadratic model pair of pants is
`v ↦ -(∂s g + i ∂t g) v`, for the exponent `g` of `TauCeti.Floer.pairOfPantsQuadraticExponent`. -/
theorem floerLinearizationCoeff_pairOfPants_eq_pairOfPantsQuadraticExponentDeriv (c : Puncture → ℝ)
    (z : ℝ × ℝ) (v : F) :
    (imInnerSymplecticForm F).floerLinearizationCoeff
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
          (equivRealProdCLM.symm z) x I) (fun _ ↦ 0) z v =
      -(pairOfPantsQuadraticExponentDeriv c (equivRealProdCLM.symm z) 1 • v +
        pairOfPantsQuadraticExponentDeriv c (equivRealProdCLM.symm z) I • (I • v)) := by
  rw [floerLinearizationCoeff_pairOfPants_div_two_mul_norm_sq, ← Complex.coe_smul,
    ← Complex.coe_smul, smul_smul, ← add_smul]
  congr 2
  simp only [pairOfPantsQuadraticExponentDeriv_def, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.mul_apply', reCLM_apply,
    smul_eq_mul]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  generalize (-(2 * (π : ℂ) * (equivRealProdCLM.symm z - q.endCenter)))⁻¹ = κ
  apply Complex.ext <;> simp

/-! ### The cokernel of the model operator -/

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
  have hS : thricePuncturedSphereReal = equivRealProdCLM.symm ⁻¹' ({0, 1} : Set ℂ)ᶜ := by
    ext z
    rw [thricePuncturedSphereReal_def, Set.mem_ofPred_eq]
    simp [not_or]
  rw [hS] at hη hD hi ⊢
  exact HolomorphicFunctions.eqOn_zero_preimage_of_integrableOn_sq_norm_of_le_log
    (Set.toFinite _)
    (fun w hw ↦ hasFDerivAt_pairOfPantsQuadraticExponent c (by simpa [not_or] using hw)) hη
    (fun z hz ↦ cauchyRiemann_of_floerLinearizationAdjoint_eq_zero _ (hη z hz)
      (floerLinearizationCoeff_pairOfPants_eq_pairOfPantsQuadraticExponentDeriv c z) (hD z hz))
    (fun w _ ↦ pairOfPantsQuadraticExponent_le_log hc₀ hc₁ hc w) hi

/-! ### The model operator -/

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
    (fun q ↦ contDiff_uncurry_mul_norm_sq ℂ (c q / 2)) hz x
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

/-- The slope `±c` of the end Hamiltonian of an end, read in its positive end chart, is
non-resonant when `c` is. -/
theorem endSign_mul_ne_two_pi_mul_intCast {c : ℝ} (hc : ∀ k : ℤ, c ≠ 2 * π * k) (q : Puncture)
    (k : ℤ) : q.endSign * c ≠ 2 * π * k := by
  rcases q.endSign_eq_one_or_eq_neg_one with h | h
  · rw [h, one_mul]
    exact hc k
  · intro h'
    rw [h] at h'
    exact hc (-k) (by push_cast; linarith)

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
    (s := 0) (t := 1) fun k hk ↦
      endSign_mul_ne_two_pi_mul_intCast (hc' q) q k (by linarith)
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
    (contDiff_uncurry_mul_norm_sq ℂ (q.endSign * c q / 2)) continuous_const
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
  rw [orbitConleyZehnderIndex_congr _ hH continuous_const
    (contDiff_uncurry_mul_norm_sq ℂ (q.endSign * c q / 2)) continuous_const
    (positiveEndHamiltonian_div_two_mul_norm_sq c q) rfl]
  -- The model is `a ‖y‖²` with `a = ±c_q / 2`, in `(-π, 0)` on the input ends and in `(0, π)` on
  -- the output end.
  rcases q.endSign_eq_one_or_eq_neg_one with hq | hq
  · rw [orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo (k := -1) ?_, hq]
    · push_cast
      ring
    · simp only [hq, Set.mem_Ioo]
      constructor <;> push_cast <;> linarith [hc.1, hc.2]
  · rw [orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo (k := 0) ?_, hq]
    · push_cast
      ring
    · simp only [hq, Set.mem_Ioo]
      constructor <;> push_cast <;> linarith [hc.1, hc.2]

/-- A map of the end cylinder that vanishes near a point has vanishing slice defect there for the
end Hamiltonian `(±c_q / 2) ‖y‖²` of the quadratic Hamiltonians. -/
theorem sliceDefect_positiveEndHamiltonian_div_two_mul_norm_sq_eq_zero_of_eventuallyEq_zero
    (c : Puncture → ℝ) (q : Puncture) {v : ℝ × ℝ → F} {ζ : ℝ × ℝ} (h : v =ᶠ[𝓝 ζ] fun _ ↦ 0) :
    sliceDefect (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField
      (positiveEndHamiltonian (fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) q t)) v ζ = 0 :=
  sliceDefect_eq_zero_of_eventuallyEq (x := fun _ ↦ 0)
    (hasDerivAt_zero_positiveEndHamiltonian_div_two_mul_norm_sq c q ζ.2) h

/-- The coefficient field on conformal jets of the linearized operator of the pair-of-pants
perturbation of the quadratic Hamiltonians `(c_q / 2) ‖y‖²`, along the constant map `0`, is
essentially bounded, so that `TauCeti.SymplecticForm.floerConformalSobolevOperator` realizes it. -/
theorem memLp_floerConformalJetCoeff_pairOfPants_div_two_mul_norm_sq (c : Puncture → ℝ) :
    MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)) ∞ (volume.restrict thricePuncturedSphereReal) :=
  memLp_floerConformalJetCoeff_pairOfPants (imInnerSymplecticForm F)
    (H := fun q _ y ↦ c q / 2 * ‖y‖ ^ 2) (fun _ _ ↦ rfl)
    (fun q ↦ contDiff_uncurry_mul_norm_sq ℂ (c q / 2))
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
      (fun _ _ ↦ contDiffAt_const) (memLp_floerConformalJetCoeff_pairOfPants_div_two_mul_norm_sq c)
      hh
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
    (fun q ↦ contDiff_uncurry_mul_norm_sq ℂ (c q / 2))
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

end SymplecticForm

end TauCeti
