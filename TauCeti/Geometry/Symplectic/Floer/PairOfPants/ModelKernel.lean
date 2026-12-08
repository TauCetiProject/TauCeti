/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Operator
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.ExpWeighted
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Integral
import TauCeti.Geometry.Symplectic.Floer.Linearization.Quadratic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.SmoothTransitionIntegral
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity

/-!
# The kernel of the quadratic model pair of pants

Let `F` be a finite-dimensional complex inner product space, with the symplectic form
`ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`) and the complex structure `i`. Put on the three
ends `q` of the pair of pants `S = ℂ ∖ {0, 1}` the quadratic Hamiltonians `(c_q / 2) ‖y‖²`, with
vector fields `-c_q i y`. The constant map `0` of `S` solves the Floer equation of the
pair-of-pants perturbation `TauCeti.Floer.pairOfPantsPerturbation` of these Hamiltonians, and for
`c_q ∉ 2πℤ` its asymptotic orbits, the origin at each end, are nondegenerate. This file proves
that if `c_q ≥ -2π` on the two input ends at `0` and `1` and `c_q ≤ 0` on the output end at `∞`,
the realization `D : W^{1,2}_0(S, F) → L²(S, F)`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the cylindrical weight
`TauCeti.Floer.cylindricalWeight`) of the linearized operator along `0` is injective
(`TauCeti.SymplecticForm.injective_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq`).
This is the kernel term of the index `dim ker D - dim coker D` of the model operator, the
reference computation for the index of the pair-of-pants operator in terms of its asymptotic
operators. The conditions hold in particular for slopes `-2π < c_q < 0` at all three ends, which
are not multiples of `2π`.

**Proof.** The zeroth-order coefficient of `D` is multiplication by the complex scalar
`-(∂s g + i ∂t g)`
(`TauCeti.SymplecticForm.floerLinearizationCoeff_imInnerSymplecticForm_mul_norm_sq`), for the
exponent `g = ∑ q, ±c_q G(±s_q - 1)`, where `s_q` is the longitudinal coordinate of the end `q`
and `G` the primitive of the smooth transition vanishing on `(-∞, 0]`
(`TauCeti.smoothTransitionIntegral`); the derivative of `s_q` is the real part of that of the end
coordinate (`TauCeti.ThricePuncturedSphere.Puncture.hasFDerivAt_re_endCoord`), whose imaginary
part is the angular form `dt_q` carrying the perturbation.

* **Kernel elements are classical solutions.** For an element `(√ρ ξ, ξ_s, ξ_t)` of the kernel,
  `ξ` has a `C¹` representative on `S` solving `∂s ξ + i ∂t ξ = (∂s g + i ∂t g) ξ`, with
  `∫_S ρ ‖ξ‖² < ∞` for the weight `ρ(w) = |w|⁻² + |w - 1|⁻²`, so `D` is injective if such
  solutions vanish (`TauCeti.SymplecticForm.injective_floerConformalSobolevOperator_of_eqOn_zero`).
* **They vanish.** On an input end the term `-c_q G(s_q - 1)` of `-g` is at most
  `-log (2 |w - q|)` when `c_q ≥ -2π`, so that `e^{-2 c_q G(s_q - 1)} ≤ |w - q|⁻²` near the puncture
  (`TauCeti.Floer.exp_two_mul_neg_mul_smoothTransitionIntegral_le_inv_sq`),
  and it vanishes at distance at least `1/2` from the puncture
  (`TauCeti.Floer.smoothTransitionIntegral_re_endCoord_sub_one_eq_zero`);
  the term of the output end is at most `0` when `c_∞ ≤ 0`. Hence `e^{-2g} ≤ (1 + |w|)² ρ`. The
  field `θ = e^{-g} ξ` is holomorphic, and square integrable for the weight `(1 + |w|)⁻²`, so
  `ξ = 0` by the vanishing theorem for `∂_{\bar z} ξ = (∂_{\bar z} g) ξ` in weighted `L²`
  (`TauCeti.HolomorphicFunctions.eqOn_zero_preimage_of_integrableOn_mul_sq_norm_of_exp_le`).

The sign conditions on the slopes enter the proof only through the bound `e^{-2g} ≤ (1 + |w|)² ρ`.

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
open scoped Topology InnerProductSpace ENNReal

namespace TauCeti.SymplecticForm

open Floer ThricePuncturedSphere ThricePuncturedSphere.Puncture

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-! ### The weight conjugating the model operator to the Cauchy–Riemann operator -/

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

/-- The exponent `g = ∑ q, ±c_q G(±s_q - 1)` of the weight `e^{-g}` that conjugates the model
operator to the Cauchy–Riemann operator, in the coordinate `w` of `S`, where `s_q` is the
longitudinal coordinate of the end `q` and `G` the primitive of the smooth transition vanishing on
`(-∞, 0]`. -/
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

/-- If `c_∞ ≤ 0`, the output end contributes at most `0` to `-g`, so `-2g` is at most twice the
sum of the terms `-c_q G(s_q - 1)` of the two input ends. -/
private theorem neg_two_mul_modelWeight_le {c : Puncture → ℝ} (hc : c inf ≤ 0) (w : ℂ) :
    -(2 * modelWeight c w) ≤
      2 * -(c zero * smoothTransitionIntegral ((zero.endCoord w).re - 1)) +
        2 * -(c one * smoothTransitionIntegral ((one.endCoord w).re - 1)) := by
  have hinf : 0 ≤ inf.endSign * c inf *
      smoothTransitionIntegral (inf.endSign * (inf.endCoord w).re - 1) := by
    rw [endSign_inf]
    exact mul_nonneg (by linarith) (smoothTransitionIntegral_nonneg _)
  simp only [modelWeight, Puncture.sum_univ, endSign_zero, endSign_one, one_mul] at hinf ⊢
  linarith

/-- **The weight is dominated by the cylindrical weight.** If `c_q ≥ -2π` on the input ends and
`c_∞ ≤ 0` on the output end, then `e^{-2g} ≤ (1 + |w|)² ρ(w)` on `S`, for the cylindrical weight
`ρ(w) = |w|⁻² + |w - 1|⁻²`. -/
private theorem exp_neg_two_mul_modelWeight_le {c : Puncture → ℝ} (hc₀ : -(2 * π) ≤ c zero)
    (hc₁ : -(2 * π) ≤ c one) (hc : c inf ≤ 0) {w : ℂ} (hw : w ≠ 0 ∧ w ≠ 1) :
    Real.exp (-(2 * modelWeight c w)) ≤
      (1 + ‖w‖) ^ 2 * cylindricalWeight (equivRealProdCLM w) := by
  have hw₀ : 0 < ‖w‖ := norm_pos_iff.2 hw.1
  rw [cylindricalWeight_apply, ContinuousLinearEquiv.symm_apply_apply, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]
  have hg := neg_two_mul_modelWeight_le hc w
  have hρ₀ : (‖w‖ ^ 2)⁻¹ ≤ (1 + ‖w‖) ^ 2 * ((‖w‖ ^ 2)⁻¹ + (‖w - 1‖ ^ 2)⁻¹) := by
    nlinarith [inv_nonneg.2 (sq_nonneg ‖w‖), inv_nonneg.2 (sq_nonneg ‖w - 1‖), norm_nonneg w]
  have hρ₁ : (‖w - 1‖ ^ 2)⁻¹ ≤ (1 + ‖w‖) ^ 2 * ((‖w‖ ^ 2)⁻¹ + (‖w - 1‖ ^ 2)⁻¹) := by
    nlinarith [inv_nonneg.2 (sq_nonneg ‖w‖), inv_nonneg.2 (sq_nonneg ‖w - 1‖), norm_nonneg w]
  -- The two input ends are at distance `1` from each other, so `w` is near at most one of them.
  have htri : 1 ≤ ‖w‖ + ‖w - 1‖ := by
    have h := norm_sub_le w (w - 1)
    rwa [sub_sub_cancel, norm_one] at h
  rcases lt_or_ge ‖w‖ (1 / 2) with hn₀ | hn₀
  · have hz₁ : smoothTransitionIntegral ((one.endCoord w).re - 1) = 0 :=
      smoothTransitionIntegral_re_endCoord_sub_one_eq_zero (q := one) (by decide)
        (by simp only [endCenter_one]; linarith)
    rw [hz₁, mul_zero, neg_zero, mul_zero, add_zero] at hg
    have he := exp_two_mul_neg_mul_smoothTransitionIntegral_le_inv_sq (q := zero) (by decide) hc₀
      (by simpa using hw.1) (by simpa using hn₀)
    rw [endCenter_zero, sub_zero] at he
    exact ((Real.exp_le_exp.2 hg).trans he).trans hρ₀
  rcases lt_or_ge ‖w - 1‖ (1 / 2) with hn₁ | hn₁
  · have hz₀ : smoothTransitionIntegral ((zero.endCoord w).re - 1) = 0 :=
      smoothTransitionIntegral_re_endCoord_sub_one_eq_zero (q := zero) (by decide)
        (by simpa only [endCenter_zero, sub_zero] using hn₀)
    rw [hz₀, mul_zero, neg_zero, mul_zero, zero_add] at hg
    have he := exp_two_mul_neg_mul_smoothTransitionIntegral_le_inv_sq (q := one) (by decide) hc₁
      (by simpa using hw.2) (by simpa using hn₁)
    rw [endCenter_one] at he
    exact ((Real.exp_le_exp.2 hg).trans he).trans hρ₁
  · have hz₀ : smoothTransitionIntegral ((zero.endCoord w).re - 1) = 0 :=
      smoothTransitionIntegral_re_endCoord_sub_one_eq_zero (q := zero) (by decide)
        (by simpa only [endCenter_zero, sub_zero] using hn₀)
    have hz₁ : smoothTransitionIntegral ((one.endCoord w).re - 1) = 0 :=
      smoothTransitionIntegral_re_endCoord_sub_one_eq_zero (q := one) (by decide)
        (by simpa only [endCenter_one] using hn₁)
    rw [hz₀, hz₁] at hg
    simp only [mul_zero, neg_zero, add_zero] at hg
    refine (Real.exp_le_one_iff.2 hg).trans ?_
    calc (1 : ℝ) ≤ (1 + ‖w‖) ^ 2 * (‖w‖ ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div (by positivity)]
          nlinarith
      _ ≤ (1 + ‖w‖) ^ 2 * ((‖w‖ ^ 2)⁻¹ + (‖w - 1‖ ^ 2)⁻¹) := by
          gcongr
          exact le_add_of_nonneg_right (inv_nonneg.2 (sq_nonneg _))

attribute [local instance] InnerProductSpace.complexToReal

/-! ### The data of the model operator -/

/-- The constant complex structure `i` of the model operator. -/
private abbrev modelComplexStructure : ℝ × ℝ → F → F →L[ℝ] F :=
  fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The pair-of-pants perturbation of the Hamiltonians `(c_q / 2) ‖y‖²`, evaluated on the tangent
vector `v` of `S`, in the real coordinates of `ℂ`. -/
private abbrev modelPerturbation (c : Puncture → ℝ) (v : ℂ) : ℝ × ℝ → F → ℝ :=
  fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x v

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The model perturbation at a point of `S` is `a ‖y‖²` for a scalar `a` depending on the
point. -/
private theorem modelPerturbation_apply (c : Puncture → ℝ) (v : ℂ) (z : ℝ × ℝ) :
    modelPerturbation (F := F) c v z = fun y ↦
      (∑ q, smoothTransition (q.endSign * (q.endCoord (equivRealProdCLM.symm z)).re - 1) *
        (c q / 2) * q.endAngularForm (equivRealProdCLM.symm z) v) * ‖y‖ ^ 2 :=
  pairOfPantsPerturbation_div_two_mul_norm_sq c _ v

variable (F) in
/-- The realization `D : W^{1,2}_0(S, F) → L²(S, F)` of the linearized operator of the quadratic
model pair of pants along the constant map `0`. -/
private abbrev modelOperator (c : Puncture → ℝ) :=
  (imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
    cylindricalWeight modelComplexStructure (modelPerturbation c 1) (modelPerturbation c I)
    (fun _ ↦ 0)

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The model perturbation on the tangent vector `v` is `-(dg(i v) / 2) ‖y‖²`, for the derivative
`dg = ∑ q, c_q β(±s_q - 1) ds_q` of the exponent: the angular form `dt_q(v) = -ds_q(i v)` of the
end `q` carries the term `c_q β(±s_q - 1) / 2` of the perturbation. -/
private theorem modelPerturbation_eq_modelSlope (c : Puncture → ℝ) (v : ℂ) :
    modelPerturbation (F := F) c v =
      fun z y ↦ -modelSlope c (equivRealProdCLM.symm z) (I * v) / 2 * ‖y‖ ^ 2 := by
  funext z
  rw [modelPerturbation_apply]
  funext y
  congr 1
  simp only [modelSlope, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.mul_apply',
    reCLM_apply, smul_eq_mul, endAngularForm_apply, mul_left_comm _ I, I_mul_re,
    ← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- **The zeroth-order coefficient of the model operator.** Along the constant map `0` it is
`C v = -(∂s g + i ∂t g) v`, multiplication by the complex scalar `-(dg(1) + i dg(i))`. -/
private theorem floerLinearizationCoeff_eq_modelSlope (c : Puncture → ℝ) (z : ℝ × ℝ) (v : F) :
    (imInnerSymplecticForm F).floerLinearizationCoeff modelComplexStructure
        (modelPerturbation c 1) (modelPerturbation c I) (fun _ ↦ 0) z v =
      -(modelSlope c (equivRealProdCLM.symm z) 1 • v +
        modelSlope c (equivRealProdCLM.symm z) I • (I • v)) := by
  rw [modelPerturbation_eq_modelSlope, modelPerturbation_eq_modelSlope,
    floerLinearizationCoeff_imInnerSymplecticForm_mul_norm_sq]
  simp only [mul_one, I_mul_I, map_neg, neg_neg]
  module

omit [FiniteDimensional ℂ F] in
/-- The perturbation data of the model operator are smooth on `S`, jointly in the point of `S`
and the target point. -/
private theorem contDiffAt_uncurry_modelPerturbation (c : Puncture → ℝ) (v : ℂ) {n : ℕ∞}
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : F) :
    ContDiffAt ℝ n (uncurry (modelPerturbation c v)) (z, x) := by
  have hP := contDiffAt_pairOfPantsPerturbation_prod (n := n)
    (H := fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) (fun _ ↦ fun _ ↦ rfl)
    (fun q ↦ contDiff_uncurry_div_two_mul_norm_sq ℂ (c := fun _ : ℝ ↦ c q) contDiff_const) hz x
  have hm : ContDiffAt ℝ n (fun p : (ℝ × ℝ) × F ↦ (equivRealProdCLM.symm p.1, p.2)) (z, x) :=
    ((equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.comp contDiff_fst).prodMk
      contDiff_snd |>.contDiffAt
  have h2 := ContDiffAt.comp (g := fun p : ℂ × F ↦ pairOfPantsPerturbation
      (fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) p.1 p.2) (z, x) hP hm
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp (z, x) h2

/-- The constant map `0` is a solution for the model data: its perturbed derivative vanishes. -/
private theorem perturbedFDeriv_model (c : Puncture → ℝ) (z : ℝ × ℝ) :
    (imInnerSymplecticForm F).perturbedFDeriv (modelPerturbation c 1) (modelPerturbation c I)
      (fun _ ↦ 0) z = 0 := by
  have h (v : ℂ) : (imInnerSymplecticForm F).hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) y v) 0 = 0 := by
    rw [pairOfPantsPerturbation_div_two_mul_norm_sq,
      hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq]
    exact smul_zero _
  rw [perturbedFDeriv_fun_const, neg_eq_zero]
  ext <;> simp [hamiltonianOneForm_apply, h]

/-- Along the constant orbit `0`, the slice defect of the end Hamiltonian vanishes. -/
private theorem sliceDefect_model (c : Puncture → ℝ) (q : Puncture) (ζ : ℝ × ℝ) :
    sliceDefect (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField
      (positiveEndHamiltonian (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2) q t))
      ((fun _ ↦ (0 : F)) ∘ positiveEndChart q) ζ = 0 := by
  have hH : positiveEndHamiltonian (fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) q =
      fun _ y ↦ q.endSign * c q / 2 * ‖y‖ ^ 2 := by
    funext t y
    rw [positiveEndHamiltonian_apply]
    ring
  rw [sliceDefect_def, hH, hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq]
  simp [Function.comp_def]

/-- The coefficient field of the quadratic model operator on conformal jets is essentially
bounded. -/
private theorem memLp_floerConformalJetCoeff_model (c : Puncture → ℝ) :
    MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff cylindricalWeight
      modelComplexStructure (modelPerturbation c 1) (modelPerturbation c I) (fun _ ↦ 0)) ∞
      (volume.restrict thricePuncturedSphereReal) :=
  memLp_floerConformalJetCoeff_pairOfPants (imInnerSymplecticForm F)
    (H := fun q _ y ↦ c q / 2 * ‖y‖ ^ 2) (fun _ _ ↦ rfl)
    (fun q ↦ contDiff_uncurry_div_two_mul_norm_sq ℂ (c := fun _ : ℝ ↦ c q) contDiff_const)
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ _ ↦ contDiffAt_const)
    (fun _ hz ↦ contDiffAt_uncurry_modelPerturbation c 1 hz 0)
    (fun _ hz ↦ contDiffAt_uncurry_modelPerturbation c I hz 0) contDiffOn_const
    (Jq := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ ↦ contDiff_const) le_rfl
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ ζ _ ↦ by
      rw [perturbedFDeriv_model, ContinuousLinearMap.toLinearMap_zero]
      exact isComplexLinearMap_zero _ _) (Cu := 0) (Cδ := 0)
    (fun _ _ _ _ ↦ by simp) (fun q ζ _ _ ↦ by rw [sliceDefect_model, norm_zero])

/-! ### Kernel elements -/

/-- The zeroth-order part `C` of the model operator is smooth on `S`. -/
private theorem contDiffOn_floerLinearizationCoeff_model (c : Puncture → ℝ) :
    ContDiffOn ℝ 1 ((imInnerSymplecticForm F).floerLinearizationCoeff
      modelComplexStructure (modelPerturbation c 1) (modelPerturbation c I) (fun _ ↦ 0))
      thricePuncturedSphereReal := fun _ hz ↦
  ((imInnerSymplecticForm F).contDiffAt_floerLinearizationCoeff (n := 1) contDiffAt_const
    ((contDiffAt_uncurry_modelPerturbation c 1 hz (0 : F) (n := 3)).of_le (by norm_num))
    ((contDiffAt_uncurry_modelPerturbation c I hz (0 : F) (n := 3)).of_le (by norm_num))
    contDiffAt_const).contDiffWithinAt

omit [FiniteDimensional ℂ F] in
/-- **Square-integrable kernel fields vanish.** A `C¹` field on `S`, square integrable for the
cylindrical weight and solving `∂s ξ + i ∂t ξ = (∂s g + i ∂t g) ξ` for the quadratic model with
`c_q ≥ -2π` on the input ends and `c_∞ ≤ 0` on the output end, vanishes on `S`: the weighted
field `e^{-g} ξ` is holomorphic, and square integrable for the weight `(1 + |w|)⁻²` by
`exp_neg_two_mul_modelWeight_le`. -/
private theorem eqOn_zero_of_modelSlope {c : Puncture → ℝ} (hc₀ : -(2 * π) ≤ c zero)
    (hc₁ : -(2 * π) ≤ c one) (hc : c inf ≤ 0) {ξ : ℝ × ℝ → F}
    (hξ : ContDiffOn ℝ 1 ξ thricePuncturedSphereReal)
    (hD : ∀ z ∈ thricePuncturedSphereReal, fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1) =
      modelSlope c (equivRealProdCLM.symm z) 1 • ξ z +
        modelSlope c (equivRealProdCLM.symm z) I • (I • ξ z))
    (hi : IntegrableOn (fun z ↦ cylindricalWeight z * ‖ξ z‖ ^ 2) thricePuncturedSphereReal) :
    EqOn ξ 0 thricePuncturedSphereReal := by
  have hU : thricePuncturedSphereReal = equivRealProdCLM.symm ⁻¹' ({0, 1} : Set ℂ)ᶜ := by
    ext z
    simp [mem_thricePuncturedSphereReal_iff, not_or]
  have hw (w : ℂ) (hw : w ∉ ({0, 1} : Set ℂ)) : w ≠ 0 ∧ w ≠ 1 := by simpa [not_or] using hw
  have hzU (z : ℝ × ℝ) (hz : equivRealProdCLM.symm z ∉ ({0, 1} : Set ℂ)) :
      z ∈ thricePuncturedSphereReal := by
    rw [hU]
    exact hz
  rw [hU] at hi ⊢
  refine HolomorphicFunctions.eqOn_zero_preimage_of_integrableOn_mul_sq_norm_of_exp_le
    (Set.toFinite _) (fun w hw' ↦ hasFDerivAt_modelWeight c (hw w hw'))
    (fun z hz ↦ (hξ.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
      (hzU z hz))).differentiableAt one_ne_zero) (fun z hz ↦ hD z (hzU z hz)) (K := 1)
    (fun z hz ↦ ?_) hi
  have hb := exp_neg_two_mul_modelWeight_le hc₀ hc₁ hc (hw _ hz)
  rwa [ContinuousLinearEquiv.apply_symm_apply, ← one_mul ((1 + _) ^ 2)] at hb

/-! ### The model operator -/

/-- **The kernel of the quadratic model pair of pants vanishes.** Let `F` be a finite-dimensional
complex inner product space with the symplectic form `Im ⟪·, ·⟫` and the complex structure `i`. If
`c_q ≥ -2π` on the input ends at `0` and `1` and `c_q ≤ 0` on the output end at `∞`, the
realization `D : W^{1,2}_0(S, F) → L²(S, F)` of the linearized operator of the pair-of-pants
perturbation of the Hamiltonians `(c_q / 2) ‖y‖²`, along the constant map `0`, is injective. -/
theorem injective_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq
    {c : Puncture → ℝ} (hc₀ : -(2 * π) ≤ c zero) (hc₁ : -(2 * π) ≤ c one) (hc : c inf ≤ 0) :
    Injective ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)) := by
  -- The statement spells out the private abbreviation `modelOperator F c`.
  change Injective (modelOperator F c)
  refine injective_floerConformalSobolevOperator_of_eqOn_zero isWeight_cylindricalWeight
    (memLp_floerConformalJetCoeff_model c) contDiffOn_const
    (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toContinuousLinearMap_mul_self)
    (contDiffOn_floerLinearizationCoeff_model c)
    fun ξ hξ hD hi ↦ eqOn_zero_of_modelSlope hc₀ hc₁ hc hξ (fun z hz ↦ ?_) hi
  have h := hD z hz
  rw [floerLinearizationCoeff_eq_modelSlope] at h
  simp only [LinearMap.coe_toContinuousLinearMap', AlmostComplexStructure.ofComplexModule_apply]
    at h
  linear_combination (norm := module) h

end TauCeti.SymplecticForm
