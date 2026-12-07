/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Operator
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Removable
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Integral
import TauCeti.Analysis.Sobolev.Conformal.Regularity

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
`-(∂s g + i ∂t g)`, for the exponent `g = ∑ q, ±c_q G(±s_q - 1)`, where `s_q` is the longitudinal
coordinate of the end `q` and `G` the primitive of the smooth transition vanishing on `(-∞, 0]`
(`TauCeti.smoothTransitionIntegral`); the derivative of `s_q` is the real part of that of the end
coordinate (`TauCeti.ThricePuncturedSphere.Puncture.hasFDerivAt_re_endCoord`), whose imaginary
part is the angular form `dt_q` carrying the perturbation.

* **Kernel elements are classical solutions.** For an element `(√ρ ξ, ξ_s, ξ_t)` of the kernel,
  `ξ` has a `C¹` representative on `S` solving `∂s ξ + i ∂t ξ = (∂s g + i ∂t g) ξ`
  (`TauCeti.ConformalSobolev.exists_contDiffOn_ae_eq_of_ae_cauchyRiemann`), with
  `∫_S ρ ‖ξ‖² < ∞` for the weight `ρ(w) = |w|⁻² + |w - 1|⁻²`.
* **The weighted components are holomorphic.** The field `θ = e^{-g} ξ` satisfies the
  Cauchy–Riemann equation `∂s θ + i ∂t θ = 0`, so for every vector `v` the function
  `w ↦ ⟪v, θ(w)⟫` is holomorphic on `ℂ ∖ {0, 1}`.
* **They vanish.** On an input end the term `-c_q G(s_q - 1)` of `-g` is at most
  `-log (2 |w - q|)` when `c_q ≥ -2π`, and it vanishes at distance at least `1/2` from the
  puncture; the term of the output end is at most `0` when `c_∞ ≤ 0`. Hence
  `e^{-2g} ≤ (1 + |w|)² ρ`, so `⟪v, θ⟫` is square integrable for the weight `(1 + |w|)⁻²`, and it
  vanishes by Liouville's theorem in weighted `L²` off a finite set
  (`TauCeti.HolomorphicFunctions.eqOn_zero_of_integrableOn_sq_norm_div_one_add_norm_sq`). Hence
  `ξ = 0`.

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

/-- Beyond distance `1/2` from the center of an input end, its term of the exponent vanishes:
the longitudinal coordinate is nonpositive there. -/
private theorem smoothTransitionIntegral_re_endCoord_sub_one_eq_zero {q : Puncture}
    (hq : q ≠ inf) {w : ℂ} (hw : 1 / 2 ≤ ‖w - q.endCenter‖) :
    smoothTransitionIntegral ((q.endCoord w).re - 1) = 0 :=
  smoothTransitionIntegral_of_nonpos
    (by linarith [re_endCoord_nonpos_of_le_norm_sub_endCenter hq hw])

/-- **The weight on an input end.** Near the center of an input end, at distance `0 < r < 1/2`,
the term `-c G(s - 1)` of `-g` is at most `-log (2 r)` when `c ≥ -2π`: there `2π s = -log (2 r)`
and `0 ≤ G(s - 1) ≤ s`. -/
private theorem neg_mul_smoothTransitionIntegral_le {q : Puncture} (hq : q ≠ inf) {c : ℝ}
    (hc : -(2 * π) ≤ c) (w : ℂ) :
    -(c * smoothTransitionIntegral ((q.endCoord w).re - 1)) ≤
      max (-Real.log (2 * ‖w - q.endCenter‖)) 0 := by
  -- `2π s = -log (2 r)`.
  have hs : 2 * π * (q.endCoord w).re = -Real.log (2 * ‖w - q.endCenter‖) := by
    rw [re_endCoord, norm_div, norm_endScale hq, div_div_eq_mul_div, div_one, mul_comm ‖_‖ 2]
    field_simp
  set G := smoothTransitionIntegral ((q.endCoord w).re - 1)
  have hG0 : 0 ≤ G := smoothTransitionIntegral_nonneg _
  have hGs : G ≤ max ((q.endCoord w).re) 0 :=
    (smoothTransitionIntegral_le_max _).trans (max_le_max (by linarith) le_rfl)
  rcases le_total 0 c with hc0 | -
  · exact (neg_nonpos.2 (mul_nonneg hc0 hG0)).trans (le_max_right _ _)
  · calc -(c * G) ≤ 2 * π * G := by nlinarith [mul_le_mul_of_nonneg_right hc hG0]
      _ ≤ 2 * π * max ((q.endCoord w).re) 0 := by gcongr
      _ = max (-Real.log (2 * ‖w - q.endCenter‖)) 0 := by
          rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, hs]

/-- On an input end, the bound `-c G(s - 1) ≤ max (-log (2 r)) 0` gives `e^{-2 c G(s - 1)} ≤ r⁻²`
at distance `r < 1/2` from the center. -/
private theorem exp_neg_two_mul_le_inv_sq {r a : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2)
    (ha : a ≤ max (-Real.log (2 * r)) 0) : Real.exp (2 * a) ≤ (r ^ 2)⁻¹ := by
  have hlog : 0 ≤ -Real.log (2 * r) :=
    neg_nonneg.2 (Real.log_nonpos (by positivity) (by linarith))
  rw [max_eq_left hlog] at ha
  have he : Real.exp (-Real.log (2 * r)) = (2 * r)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
  calc Real.exp (2 * a) ≤ Real.exp (2 * -Real.log (2 * r)) := Real.exp_le_exp.2 (by linarith)
    _ = ((2 * r) * (2 * r))⁻¹ := by
        rw [two_mul, Real.exp_add, he]
        ring
    _ ≤ (r ^ 2)⁻¹ := by
        gcongr
        nlinarith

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
  have hw₁ : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hw.2)
  rw [cylindricalWeight_apply, ContinuousLinearEquiv.symm_apply_apply, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]
  have hg := neg_two_mul_modelWeight_le hc w
  have h₀ := neg_mul_smoothTransitionIntegral_le (q := zero) (by decide) hc₀ w
  have h₁ := neg_mul_smoothTransitionIntegral_le (q := one) (by decide) hc₁ w
  simp only [endCenter_zero, endCenter_one, sub_zero] at h₀ h₁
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
      smoothTransitionIntegral_re_endCoord_sub_one_eq_zero (by decide)
        (by simp only [endCenter_one]; linarith)
    rw [hz₁, mul_zero, neg_zero, mul_zero, add_zero] at hg
    exact ((Real.exp_le_exp.2 hg).trans (exp_neg_two_mul_le_inv_sq hw₀ hn₀ h₀)).trans hρ₀
  rcases lt_or_ge ‖w - 1‖ (1 / 2) with hn₁ | hn₁
  · have hz₀ : smoothTransitionIntegral ((zero.endCoord w).re - 1) = 0 :=
      smoothTransitionIntegral_re_endCoord_sub_one_eq_zero (by decide)
        (by simpa only [endCenter_zero, sub_zero] using hn₀)
    rw [hz₀, mul_zero, neg_zero, mul_zero, zero_add] at hg
    exact ((Real.exp_le_exp.2 hg).trans (exp_neg_two_mul_le_inv_sq hw₁ hn₁ h₁)).trans hρ₁
  · have hz₀ : smoothTransitionIntegral ((zero.endCoord w).re - 1) = 0 :=
      smoothTransitionIntegral_re_endCoord_sub_one_eq_zero (by decide)
        (by simpa only [endCenter_zero, sub_zero] using hn₀)
    have hz₁ : smoothTransitionIntegral ((one.endCoord w).re - 1) = 0 :=
      smoothTransitionIntegral_re_endCoord_sub_one_eq_zero (by decide)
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

/-- **The zeroth-order coefficient of the model operator.** Along the constant map `0` it is
`C v = -(∂s g + i ∂t g) v`, multiplication by the complex scalar
`-∑ q, c_q β(±s_q - 1) conj (1 / (-2π (w - p_q)))` for the longitudinal coordinate `s_q` and the
center `p_q` of the end `q`. -/
private theorem floerLinearizationCoeff_eq_modelSlope (c : Puncture → ℝ) (z : ℝ × ℝ) (v : F) :
    (imInnerSymplecticForm F).floerLinearizationCoeff modelComplexStructure
        (modelPerturbation c 1) (modelPerturbation c I) (fun _ ↦ 0) z v =
      -(modelSlope c (equivRealProdCLM.symm z) 1 • v +
        modelSlope c (equivRealProdCLM.symm z) I • (I • v)) := by
  set w := equivRealProdCLM.symm z
  -- The Hamiltonian vector fields of the two components are complex multiples of the identity.
  have hcoeff : (imInnerSymplecticForm F).floerLinearizationCoeff modelComplexStructure
        (modelPerturbation c 1) (modelPerturbation c I) (fun _ ↦ 0) z v =
      -((∑ q, ((c q * smoothTransition (q.endSign * (q.endCoord w).re - 1) : ℝ) : ℂ) *
        (starRingEnd ℂ) ((-(2 * π * (w - q.endCenter)))⁻¹)) • v) := by
    rw [floerLinearizationCoeff_apply, modelPerturbation_apply c 1, modelPerturbation_apply c I,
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
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [endAngularForm_apply]
    generalize (-(2 * (π : ℂ) * (w - q.endCenter)))⁻¹ = κ
    apply Complex.ext <;> simp <;> ring
  rw [hcoeff, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
  congr 2
  simp only [modelSlope, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.mul_apply',
    reCLM_apply, smul_eq_mul]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  generalize (-(2 * (π : ℂ) * (w - q.endCenter)))⁻¹ = κ
  apply Complex.ext <;> simp

omit [FiniteDimensional ℂ F] in
/-- The quadratic Hamiltonians are smooth. -/
private theorem contDiff_div_two_mul_norm_sq (c : Puncture → ℝ) (q : Puncture) {n : ℕ∞} :
    ContDiff ℝ n (uncurry fun (_ : ℝ) (y : F) ↦ c q / 2 * ‖y‖ ^ 2) :=
  contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd)

omit [FiniteDimensional ℂ F] in
/-- The perturbation data of the model operator are smooth on `S`, jointly in the point of `S`
and the target point. -/
private theorem contDiffAt_uncurry_modelPerturbation (c : Puncture → ℝ) (v : ℂ) {n : ℕ∞}
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : F) :
    ContDiffAt ℝ n (uncurry (modelPerturbation c v)) (z, x) := by
  have hP := contDiffAt_pairOfPantsPerturbation_prod (n := n)
    (H := fun q _ (y : F) ↦ c q / 2 * ‖y‖ ^ 2) (fun _ ↦ fun _ ↦ rfl)
    (fun q ↦ contDiff_div_two_mul_norm_sq c q) hz x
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
    (H := fun q _ y ↦ c q / 2 * ‖y‖ ^ 2) (fun _ _ ↦ rfl) (fun q ↦ contDiff_div_two_mul_norm_sq c q)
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

/-- **Kernel elements are classical solutions.** An element `x = (√ρ ξ, ξ_s, ξ_t)` of the kernel
of the model operator has a representative of `ξ` which is `C¹` on `S` and solves
`∂s ξ + i ∂t ξ = (∂s g + i ∂t g) ξ` there
(`TauCeti.ConformalSobolev.exists_contDiffOn_ae_eq_of_ae_cauchyRiemann`). -/
private theorem exists_contDiffOn_ae_eq_of_modelOperator_eq_zero (c : Puncture → ℝ)
    {x : ConformalSobolev.H1 F thricePuncturedSphereReal cylindricalWeight}
    (hx : modelOperator F c x = 0) :
    ∃ ξ : ℝ × ℝ → F, ContDiffOn ℝ 1 ξ thricePuncturedSphereReal ∧
      (fun z ↦ (√(cylindricalWeight z))⁻¹ • ((x : Lp (F × F × F) 2
        (volume.restrict thricePuncturedSphereReal)) z).1) =ᵐ[volume.restrict
          thricePuncturedSphereReal] ξ ∧
      ∀ z ∈ thricePuncturedSphereReal, fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1) =
        modelSlope c (equivRealProdCLM.symm z) 1 • ξ z +
          modelSlope c (equivRealProdCLM.symm z) I • (I • ξ z) := by
  -- The zeroth-order part `C` of the operator is smooth on `S`.
  have hC : ContDiffOn ℝ 1 ((imInnerSymplecticForm F).floerLinearizationCoeff
      modelComplexStructure (modelPerturbation c 1) (modelPerturbation c I) (fun _ ↦ 0))
      thricePuncturedSphereReal := fun z hz ↦
    ((imInnerSymplecticForm F).contDiffAt_floerLinearizationCoeff (n := 1) contDiffAt_const
      ((contDiffAt_uncurry_modelPerturbation c 1 hz (0 : F) (n := 3)).of_le (by norm_num))
      ((contDiffAt_uncurry_modelPerturbation c I hz (0 : F) (n := 3)).of_le (by norm_num))
      contDiffAt_const).contDiffWithinAt
  -- `D x = 0` is the weak equation `ξ_s + i ξ_t + C ξ = 0`.
  have hCR : ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      ((x : Lp (F × F × F) 2 (volume.restrict thricePuncturedSphereReal)) z).2.1 +
        modelComplexStructure z 0
          ((x : Lp (F × F × F) 2 (volume.restrict thricePuncturedSphereReal)) z).2.2 +
        (imInnerSymplecticForm F).floerLinearizationCoeff modelComplexStructure
          (modelPerturbation c 1) (modelPerturbation c I) (fun _ ↦ 0) z
          ((√(cylindricalWeight z))⁻¹ •
            ((x : Lp (F × F × F) 2 (volume.restrict thricePuncturedSphereReal)) z).1) = 0 := by
    have h := (imInnerSymplecticForm F).coeFn_floerConformalSobolevOperator
      (memLp_floerConformalJetCoeff_model c) x
    rw [hx] at h
    filter_upwards [h.symm.trans (Lp.coeFn_zero F 2 (volume.restrict thricePuncturedSphereReal))]
      with z hz
    rw [floerConformalJetCoeff_apply] at hz
    rw [map_smul]
    exact hz
  obtain ⟨ξ, hξ, hξae, hD⟩ := ConformalSobolev.exists_contDiffOn_ae_eq_of_ae_cauchyRiemann
    isWeight_cylindricalWeight x.property le_rfl (J := fun _ ↦ modelComplexStructure 0 0)
    contDiffOn_const hC
    (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toContinuousLinearMap_mul_self) hCR
  refine ⟨ξ, hξ, hξae, fun z hz ↦ ?_⟩
  have h := hD z hz
  rw [floerLinearizationCoeff_eq_modelSlope] at h
  simp only [LinearMap.coe_toContinuousLinearMap', AlmostComplexStructure.ofComplexModule_apply]
    at h
  linear_combination (norm := module) h

omit [FiniteDimensional ℂ F] in
/-- **The weighted components of a kernel element are holomorphic.** If `ξ` is `C¹` on `S` and
solves `∂s ξ + i ∂t ξ = (∂s g + i ∂t g) ξ` there, then for every vector `v` the function
`w ↦ e^{-g(w)} ⟪v, ξ(w)⟫` is holomorphic on `ℂ ∖ {0, 1}`. -/
private theorem differentiableOn_exp_neg_mul_inner (c : Puncture → ℝ) {ξ : ℝ × ℝ → F}
    (hξ : ContDiffOn ℝ 1 ξ thricePuncturedSphereReal)
    (hD : ∀ z ∈ thricePuncturedSphereReal, fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1) =
      modelSlope c (equivRealProdCLM.symm z) 1 • ξ z +
        modelSlope c (equivRealProdCLM.symm z) I • (I • ξ z)) (v : F) :
    DifferentiableOn ℂ (fun w : ℂ ↦
      (Real.exp (-modelWeight c w) : ℂ) * ⟪v, ξ (equivRealProdCLM w)⟫_ℂ) ({0, 1} : Set ℂ)ᶜ := by
  intro w hw
  have hw' : w ≠ 0 ∧ w ≠ 1 := by simpa [not_or] using hw
  have hz : equivRealProdCLM w ∈ thricePuncturedSphereReal := by
    rw [mem_thricePuncturedSphereReal_iff, equivRealProdCLM.symm_apply_apply]
    exact hw'
  have hξd : DifferentiableAt ℝ ξ (equivRealProdCLM w) :=
    (hξ.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)).differentiableAt one_ne_zero
  set L : F →L[ℝ] ℂ := (innerSL ℂ v).restrictScalars ℝ
  -- The real derivative of `w ↦ e^{-g(w)} ⟪v, ξ(w)⟫`.
  have hE : HasFDerivAt (fun w ↦ ((Real.exp (-modelWeight c w) : ℝ) : ℂ))
      (ofRealCLM ∘L (Real.exp (-modelWeight c w) • -modelSlope c w)) w :=
    ofRealCLM.hasFDerivAt.comp w (hasFDerivAt_modelWeight c hw').neg.exp
  have hL : HasFDerivAt (fun w ↦ L (ξ (equivRealProdCLM w)))
      (L ∘L fderiv ℝ ξ (equivRealProdCLM w) ∘L (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) w :=
    L.hasFDerivAt.comp w (hξd.hasFDerivAt.comp w equivRealProdCLM.hasFDerivAt)
  have hφ := hE.mul hL
  refine ((differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero
    hφ.differentiableAt).2 ?_).differentiableWithinAt
  rw [conjWirtingerDeriv_apply, hφ.fderiv]
  have he1 : (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) 1 = (1, 0) := by simp [equivRealProdCLM_apply]
  have heI : (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) I = (0, 1) := by
    simp [equivRealProdCLM_apply]
  -- The Cauchy–Riemann equation of `e^{-g} ξ`, read through the complex linear form `⟪v, ·⟫`.
  have h := congrArg (innerSL ℂ v) (hD _ hz)
  simp only [equivRealProdCLM.symm_apply_apply, ← Complex.coe_smul, map_add, map_smul,
    innerSL_apply_apply, smul_eq_mul] at h
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ofRealCLM_apply, mul_one, he1, heI, L, ContinuousLinearMap.coe_restrictScalars',
    innerSL_apply_apply, smul_eq_mul, neg_apply, Complex.ofReal_mul, Complex.ofReal_neg]
  linear_combination (2⁻¹ * (Real.exp (-modelWeight c w) : ℂ)) * h

omit [FiniteDimensional ℂ F] in
/-- **Square-integrable kernel fields vanish.** A `C¹` field on `S`, square integrable for the
cylindrical weight and solving `∂s ξ + i ∂t ξ = (∂s g + i ∂t g) ξ` for the quadratic model with
`c_q ≥ -2π` on the input ends and `c_∞ ≤ 0` on the output end, vanishes on `S`. -/
private theorem eqOn_zero_of_modelSlope {c : Puncture → ℝ} (hc₀ : -(2 * π) ≤ c zero)
    (hc₁ : -(2 * π) ≤ c one) (hc : c inf ≤ 0) {ξ : ℝ × ℝ → F}
    (hξ : ContDiffOn ℝ 1 ξ thricePuncturedSphereReal)
    (hD : ∀ z ∈ thricePuncturedSphereReal, fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1) =
      modelSlope c (equivRealProdCLM.symm z) 1 • ξ z +
        modelSlope c (equivRealProdCLM.symm z) I • (I • ξ z))
    (hi : IntegrableOn (fun z ↦ cylindricalWeight z * ‖ξ z‖ ^ 2) thricePuncturedSphereReal) :
    EqOn ξ 0 thricePuncturedSphereReal := by
  have hpre : equivRealProdCLM ⁻¹' thricePuncturedSphereReal = ({0, 1} : Set ℂ)ᶜ := by
    ext w
    rw [Set.mem_preimage, mem_thricePuncturedSphereReal_iff, equivRealProdCLM.symm_apply_apply]
    simp [not_or]
  have hiℂ : IntegrableOn (fun w : ℂ ↦ cylindricalWeight (equivRealProdCLM w) *
      ‖ξ (equivRealProdCLM w)‖ ^ 2) ({0, 1} : Set ℂ)ᶜ := by
    rw [← hpre]
    exact (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      equivRealProdCLM.toHomeomorph.measurableEmbedding).2 hi
  have hm : MeasurableSet ({0, 1} : Set ℂ)ᶜ :=
    ((Set.toFinite _).isClosed.isOpen_compl).measurableSet
  intro z hz
  set f := fun w : ℂ ↦ (Real.exp (-modelWeight c w) : ℂ) * ⟪ξ z, ξ (equivRealProdCLM w)⟫_ℂ
  have hf := differentiableOn_exp_neg_mul_inner c hξ hD (ξ z)
  -- `f` is square integrable for the weight `(1 + |w|)⁻²`.
  have hint : IntegrableOn (fun w ↦ ‖f w‖ ^ 2 / (1 + ‖w‖) ^ 2) ({0, 1} : Set ℂ)ᶜ := by
    refine (hiℂ.const_mul (‖ξ z‖ ^ 2)).mono'
      (((hf.continuousOn.norm.pow 2).div
        (by fun_prop : Continuous fun w : ℂ ↦ (1 + ‖w‖) ^ 2).continuousOn
        fun w _ ↦ by positivity).aestronglyMeasurable hm) ?_
    refine (ae_restrict_iff' hm).2 (Eventually.of_forall fun w hw ↦ ?_)
    have hw' : w ≠ 0 ∧ w ≠ 1 := by simpa [not_or] using hw
    have hb := exp_neg_two_mul_modelWeight_le hc₀ hc₁ hc hw'
    have hf2 : ‖f w‖ ^ 2 ≤ Real.exp (-(2 * modelWeight c w)) * (‖ξ z‖ ^ 2 *
        ‖ξ (equivRealProdCLM w)‖ ^ 2) := by
      have hexp : Real.exp (-modelWeight c w) ^ 2 = Real.exp (-(2 * modelWeight c w)) := by
        rw [← Real.exp_natCast_mul]
        push_cast
        ring_nf
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, hexp,
        ← mul_pow]
      gcongr
      exact norm_inner_le_norm _ _
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    calc ‖f w‖ ^ 2 ≤ Real.exp (-(2 * modelWeight c w)) * (‖ξ z‖ ^ 2 *
          ‖ξ (equivRealProdCLM w)‖ ^ 2) := hf2
      _ ≤ (1 + ‖w‖) ^ 2 * cylindricalWeight (equivRealProdCLM w) * (‖ξ z‖ ^ 2 *
          ‖ξ (equivRealProdCLM w)‖ ^ 2) := by gcongr
      _ = ‖ξ z‖ ^ 2 * (cylindricalWeight (equivRealProdCLM w) *
          ‖ξ (equivRealProdCLM w)‖ ^ 2) * (1 + ‖w‖) ^ 2 := by ring
  have h0 := HolomorphicFunctions.eqOn_zero_of_integrableOn_sq_norm_div_one_add_norm_sq
    (Set.toFinite _) hf hint (x := equivRealProdCLM.symm z)
    (by rw [← hpre]; simpa using hz)
  simp only [equivRealProdCLM.apply_symm_apply, Pi.zero_apply, mul_eq_zero,
    Complex.ofReal_eq_zero, Real.exp_ne_zero, false_or, inner_self_eq_zero] at h0
  exact h0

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
  set U := thricePuncturedSphereReal
  have hU : IsOpen U := isOpen_thricePuncturedSphereReal
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨ξ, hξ, hξae, hD⟩ := exists_contDiffOn_ae_eq_of_modelOperator_eq_zero c hx
  set X : Lp (F × F × F) 2 (volume.restrict U) := x.val
  have hX1 : MemLp (fun z ↦ (X z).1) 2 (volume.restrict U) :=
    (ContinuousLinearMap.fst ℝ F (F × F)).comp_memLp' (Lp.memLp X)
  -- `x₁ = √ρ ξ` almost everywhere on `S`.
  have hX1ξ := ConformalSobolev.fst_ae_eq_sqrt_smul_of_ae_eq isWeight_cylindricalWeight hξae
  -- So `∫_S ρ ‖ξ‖² = ‖x₁‖² < ∞`.
  have hi : IntegrableOn (fun z ↦ cylindricalWeight z * ‖ξ z‖ ^ 2) U := by
    refine ((memLp_two_iff_integrable_sq_norm hX1.aestronglyMeasurable).1 hX1).congr ?_
    filter_upwards [hX1ξ, ae_restrict_mem hU.measurableSet] with z hz hzU
    rw [hz, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (isWeight_cylindricalWeight.pos z hzU).le]
  have hξ0 := eqOn_zero_of_modelSlope hc₀ hc₁ hc hξ hD hi
  -- The weighted value of `x` vanishes, hence so does `x`.
  refine ConformalSobolev.weightedValueL_injective isWeight_cylindricalWeight ?_
  rw [map_zero]
  refine Lp.ext ?_
  filter_upwards [ConformalSobolev.coeFn_weightedValueL x, Lp.coeFn_zero F 2 _, hX1ξ,
    ae_restrict_mem hU.measurableSet] with z h₁ h₂ h₃ hzU
  rw [h₁, h₂, h₃, hξ0 hzU]
  simp

end TauCeti.SymplecticForm
