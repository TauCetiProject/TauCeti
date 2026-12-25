/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.ODE.DysonSeries.Reflection
import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.ChangeEnd
import TauCeti.Geometry.Symplectic.Floer.Plane.Index
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.EndLift
import TauCeti.Geometry.Symplectic.Floer.Sobolev.BandChart
import TauCeti.Geometry.Symplectic.Floer.Sobolev.PathOfLoops
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.UniformSpace.UniformConvergence.Rate

/-!
# The index of a Cauchy–Riemann operator on a PSS plane with a nondegenerate asymptotic loop

Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, with the
symplectic form `ω = Im ⟪·, ·⟫`, and let `p` be the positive or the negative PSS plane, with end
sign `ε = ±1` and end lift `φ(s, t) = exp (2π ε (s + i t))`. This file proves the index formula for
a first-order operator

`D ξ = ∂s ξ + i ∂t ξ + C(z) ξ`

on the plane whose zeroth-order term, read along `φ` as `conj(φ') C(φ)`, approaches `-i S(t)` for a
nondegenerate loop `S`, so that `D` read along `φ` is asymptotic to `∂s + i (∂t - S(t))`: its
realization `W^{1,2}(ℂ, F) → L²(ℂ, F)`, for the cylindrical weight of the plane, is Fredholm, of
index

`ind D = n + ε CZ(Ψ)`,

where `Ψ` is the propagator on `[0, 1]` of `ζ' = S(t) ζ`
(`isFredholm_jetOperator_comp_subtypeL_and_index_eq_finrank_add_endSign_mul_conleyZehnderIndex`,
in the namespace `TauCeti.Floer.PSSPlane`). The index is `n + CZ(Ψ)` for the positive plane and
`n - CZ(Ψ)` for the negative one, and the two add up to `2n`, the index on the sphere obtained by
gluing the two planes along the loop.

Since `φ` is holomorphic, `D` read along `φ` is, up to the factor `conj φ'`, the operator
`∂s + i ∂t + conj(φ') C(φ)`, so the hypothesis on the end says that `i conj(φ'(s, t)) C(φ(s, t))`
converges to `S(t)` as `ε s → ∞`, uniformly in `t`. The loop `S` need only be continuous, and
nothing else is assumed of `C` beyond the essential boundedness of the coefficient field of `D`,
which is automatic for continuous `C`
(`TauCeti.Floer.PSSPlane.memLp_inv_sqrt_cylindricalWeight_smul_of_tendstoUniformlyOn`). In
particular `D` need not be the linearization of a Hamiltonian perturbation along a map into `F`:
this is the form the linearized Floer operator along a PSS plane in a symplectic manifold takes in
a unitary frame of the pulled-back tangent bundle. For planes in `F` itself the formula is in
`TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder`.

For the positive plane, the proof changes the end of the quadratic model plane of `(π / 2) ‖y‖²`,
whose operator has index `0` and whose asymptotic loop `-π i` has Conley–Zehnder index `-n`. By
`TauCeti.ConformalBandChart.isFredholm_and_index_eq_add_of_tendsto_end` this adds the index of the
cylinder operator of a path of loops from `-π i` to `S`, which is `CZ(Ψ) + n`
(`TauCeti.Floer.index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub`). The end lift of the
negative plane is that of the positive one run backwards, which replaces `S(t)` by `-S(-t)` and
changes the sign of the Conley–Zehnder index.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  index of the planes of the PSS maps.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of Cauchy–Riemann operators on surfaces with cylindrical ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Appendix C, on the Riemann–Roch theorem for real
  Cauchy–Riemann operators.
-/

public section

noncomputable section

open Complex Function Set Filter MeasureTheory
open Real (smoothTransition pi_pos two_pi_pos)
open TauCeti.Complex (realChart realChart_apply realChart_mk)
open scoped Topology ENNReal InnerProductSpace Real ComplexConjugate

namespace TauCeti.Floer.PSSPlane

open StripSobolev SymplecticForm

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

local notation "𝐢" => AlmostComplexStructure.ofComplexModule F
local notation "𝐢L" =>
  LinearMap.toContinuousLinearMap (AlmostComplexStructure.toLinearMap (𝐢))

/-! ### The operator read in the end lift -/

/-- **The operator read in the end lift.** The coefficient field at `φ(ζ)` of `∂s + i ∂t + C`,
composed with the jet coefficient of the transfer along the end lift `φ`, is the rotation of the end
lift composed with the coefficient field of `∂s + i (∂t - S)`, for `S = i conj(φ') C`. -/
private theorem firstOrderJetCoeff_comp_transferCoeff (C : F →L[ℝ] F) (ζ : ℝ × ℝ) :
    (firstOrderJetCoeff 𝐢L ((√(cylindricalWeight (endLiftBandChart.chart ζ)))⁻¹ • C)).comp
        (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) =
      (endRotation 𝐢 ζ.2).comp (stationaryJetCoeff (fun _ ↦ 𝐢)
        (fun _ ↦ (I * conj (deriv positive.cylindricalEndLift (ζ.1 + ζ.2 * I))) • C) ζ) := by
  have hd : conj (deriv positive.cylindricalEndLift (ζ.1 + ζ.2 * I)) =
      ((fderiv ℝ endLiftBandChart.chart ζ (1, 0)).1 : ℂ) -
        (fderiv ℝ endLiftBandChart.chart ζ (1, 0)).2 * I := by
    rw [endLiftBandChart_chart, TauCeti.Complex.fderiv_realChart_apply
      ((positive.hasDerivAt_cylindricalEndLift _).differentiableAt.hasDerivAt)]
    apply Complex.ext <;> simp [equivRealProdCLM_symm_apply, equivRealProdCLM_apply]
  rw [endLiftBandChart.firstOrderJetCoeff_comp_transferCoeff
    (isWeight_cylindricalWeight.pos _ (mem_univ _)) (fun _ ↦ 𝐢) C, hd]
  simp only [ConformalBandChart.rotation_def, endLiftBandChart_scale, endLiftBandChart_chart,
    endLiftScale_inv_smul_fderiv_realChart_positive, stationaryJetCoeff_eq_firstOrderJetCoeff]
  congr 2
  ext v
  simp only [← Complex.coe_smul (E := F), sub_apply, smul_apply, neg_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    AlmostComplexStructure.ofComplexModule_apply, smul_smul, ← sub_smul, ← neg_smul]
  congr 1
  -- The scalar identity `w = -(i (i w))`, for `w = a - b i` and `(a, b) = ∂s φ`, is `i² = -1`.
  linear_combination
    (((fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).1 : ℂ) -
      (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).2 * I) * I_sq

/-! ### The interpolating cylinder -/

/-- The coefficient field, at the angle `t`, of the operator `∂s + i (∂t - S_t)` followed by the
rotation of the end lift: the limit at the end of the operators of the plane read in the end
lift. -/
private abbrev endModel (S : ℝ → F →L[ℝ] F) (t : ℝ) : F × F × F →L[ℝ] F :=
  (endRotation 𝐢 t).comp (stationaryJetCoeff (fun _ ↦ 𝐢) S (0, t))

omit [FiniteDimensional ℂ F] in
/-- A loop on the circle is infinitesimally symplectic when its lift to the line is. -/
private theorem im_inner_apply_add_im_inner_apply_eq_zero {T : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    {S : ℝ → F →L[ℝ] F} (hT : ∀ t : ℝ, T t = S t)
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) (θ : AddCircle (1 : ℝ)) (v w : F) :
    (⟪T θ v, w⟫_ℂ).im + (⟪v, T θ w⟫_ℂ).im = 0 := by
  induction θ using QuotientAddGroup.induction_on with | H t => ?_
  rw [hT]
  exact hS t v w

/-- **The interpolating cylinder operator.** For two nondegenerate loops `S₀` and `S` of
infinitesimally symplectic maps, the operator on the cylinder whose coefficient field interpolates
between the end models of `S₀` and `S` is bounded and Fredholm, of index `CZ(Ψ) - CZ(Ψ₀)`: up to the
rotation of the end lift, it is the operator of the path of loops `S₀ + β(s) (S - S₀)`. -/
private theorem memLp_and_isFredholm_and_index_interpolation {S₀ S : ℝ → F →L[ℝ] F}
    {B₀ B : F →L[ℝ] F} (hS₀c : Continuous S₀) (hSc : Continuous S) (hS₀p : Periodic S₀ 1)
    (hSp : Periodic S 1)
    (hS₀ω : ∀ t v w, (⟪S₀ t v, w⟫_ℂ).im + (⟪v, S₀ t w⟫_ℂ).im = 0)
    (hSω : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0)
    (hnd₀ : ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S₀ 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hnd : ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (Ψ₀ : Path 1 B₀) (Ψ : Path 1 B)
    (hΨ₀ : ∀ t u v, imInnerSymplecticForm F (Ψ₀ t u) (Ψ₀ t v) = imInnerSymplecticForm F u v)
    (hΨ : ∀ t u v, imInnerSymplecticForm F (Ψ t u) (Ψ t v) = imInnerSymplecticForm F u v)
    (hΨ₀f : ∀ t : unitInterval, Ψ₀ t = dysonSeriesLeft S₀ t)
    (hΨf : ∀ t : unitInterval, Ψ t = dysonSeriesLeft S t) :
    MemLp (loopInterpolation (endModel S₀) (endModel S)) ∞ stripMeasure ∧
    ((jetOperator 2 stripMeasure (loopInterpolation (endModel S₀) (endModel S))).comp
      (CylinderSobolev.H1 F).subtypeL).IsFredholm ∧
    (((jetOperator 2 stripMeasure (loopInterpolation (endModel S₀) (endModel S))).comp
      (CylinderSobolev.H1 F).subtypeL).index : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψ hΨ -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψ₀ hΨ₀ := by
  -- The loops descend to the circle, and the interpolating cylinder is a path of loops.
  let T₀ : C(AddCircle (1 : ℝ), F →L[ℝ] F) :=
    ⟨hS₀p.lift, (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hS₀c⟩
  let T₁ : C(AddCircle (1 : ℝ), F →L[ℝ] F) :=
    ⟨hSp.lift, (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hSc⟩
  have hT₀ (t : ℝ) : T₀ t = S₀ t := hS₀p.lift_coe t
  have hT₁ (t : ℝ) : T₁ t = S t := hSp.lift_coe t
  let 𝒮 := smoothSegmentPath T₀ T₁
  have h𝒮c : Continuous 𝒮 := continuous_smoothSegmentPath T₀ T₁
  have hbot : Tendsto 𝒮 atBot (𝓝 T₀) := tendsto_smoothSegmentPath_atBot T₀ T₁
  have htop : Tendsto 𝒮 atTop (𝓝 T₁) := tendsto_smoothSegmentPath_atTop T₀ T₁
  -- The coefficient field before the rotation.
  set N : ℝ × ℝ → F × F × F →L[ℝ] F := fun ζ ↦ stationaryJetCoeff (fun _ ↦ 𝐢)
    (fun t ↦ S₀ t + smoothTransition ζ.1 • (S t - S₀ t)) ζ
  have hNv : ∀ᵐ ζ ∂stripMeasure, ∀ v, N ζ v = v.2.1 + I • (v.2.2 - 𝒮 ζ.1 ζ.2 v.1) :=
    ae_of_all _ fun ζ v ↦ by
      simp only [N, 𝒮, smoothSegmentPath_def, stationaryJetCoeff_apply,
        AlmostComplexStructure.ofComplexModule_apply, add_apply, smul_apply, sub_apply, hT₀, hT₁]
  have heq : loopInterpolation (endModel S₀) (endModel S) =
      fun ζ ↦ (endRotation 𝐢 ζ.2).comp (N ζ) := by
    funext ⟨s, t⟩
    rw [loopInterpolation_apply, smoothSegmentPath_def]
    unfold endModel
    rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_smul,
      ← ContinuousLinearMap.comp_add]
    congr 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [N, add_apply, smul_apply, sub_apply, stationaryJetCoeff_apply,
      AlmostComplexStructure.ofComplexModule_apply]
    module
  have hN : MemLp N ∞ stripMeasure := memLp_jetCoeff_of_tendsto h𝒮c hbot htop hNv
  have hω₀ := im_inner_apply_add_im_inner_apply_eq_zero hT₀ hS₀ω
  have hω₁ := im_inner_apply_add_im_inner_apply_eq_zero hT₁ hSω
  have hF := isFredholm_jetOperator_comp_subtypeL_of_tendsto h𝒮c hbot htop hω₀ hω₁
    (by simpa only [hT₀] using hnd₀) (by simpa only [hT₁] using hnd) hNv
  have hind := index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub h𝒮c hbot htop hω₀ hω₁
    (by simpa only [hT₀] using hnd₀) (by simpa only [hT₁] using hnd) hNv Ψ₀ Ψ hΨ₀ hΨ
    (by simpa only [hT₀] using hΨ₀f) (by simpa only [hT₁] using hΨf)
  obtain ⟨hF', hind'⟩ := isFredholm_and_index_jetOperator_endRotation_comp (L := fun _ ↦ 𝐢)
    (memLp_endRotation _) (memLp_endRotation _) hN hF
  rw [heq]
  exact ⟨MemLp.clm_comp ∞ (memLp_endRotation _) hN, hF', by rw [hind', hind]⟩

/-! ### The quadratic model plane -/

/-- Beyond the height `2`, the zeroth-order term `C₀` of the positive plane of `(π / 2) ‖y‖²` along
the constant map `0`, read along the end lift `φ` as `i conj(φ') C₀(φ)`, is the constant `-π i`. -/
private theorem smul_floerLinearizationCoeff_positive_div_two_mul_norm_sq {s : ℝ} (hs : 2 ≤ s)
    (t : ℝ) :
    (I * conj (deriv positive.cylindricalEndLift (s + t * I))) •
      (imInnerSymplecticForm F).floerLinearizationCoeff (fun _ _ ↦ 𝐢L)
        (fun z x ↦ positive.perturbation (fun _ y ↦ π / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation (fun _ y ↦ π / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
        (fun _ ↦ 0) (realChart positive.cylindricalEndLift (s, t)) =
      (((-π : ℝ) : ℂ) * I) • ContinuousLinearMap.id ℝ F := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  -- Beyond the height `2` the cutoff of the Hamiltonian is `1`.
  have hχ : smoothTransition ((s + t * I).re - 1) = 1 :=
    smoothTransition.one_of_one_le (by simpa using (by linarith : 1 ≤ s - 1))
  simp only [smul_apply, floerLinearizationCoeff_positive_div_two_mul_norm_sq, realChart_mk,
    ContinuousLinearEquiv.symm_apply_apply, re_endCoord_cylindricalEndLift, hχ,
    deriv_cylindricalEndLift, smul_smul, ContinuousLinearMap.id_apply]
  congr 1
  -- What remains is an identity of rational functions of `w = φ(s + t i) ≠ 0`.
  have hφ := positive.cylindricalEndLift_ne_zero (s + t * I)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_pos.ne'
  generalize positive.cylindricalEndLift (s + t * I) = w at hφ ⊢
  have hw := (map_ne_zero (starRingEnd ℂ)).2 hφ
  simp only [endSign_positive, map_mul, map_inv₀, conj_ofReal]
  push_cast
  field_simp

/-- **The model operator.** There is an operator `∂s + i ∂t + C₀` on the plane, with essentially
bounded coefficient field, which is Fredholm of index `0` and whose zeroth-order term is, beyond the
height `2` of the end, that of a nondegenerate constant loop `S₀` of Conley–Zehnder index `-n`: the
linearized operator of the positive plane of `(π / 2) ‖y‖²` along the constant map `0`, with
`S₀ = -π i`. -/
private theorem exists_model :
    ∃ (C₀ : ℝ × ℝ → F →L[ℝ] F) (S₀ : ℝ → F →L[ℝ] F) (Ψ₀ : Path 1 (dysonSeriesLeft S₀ 1))
      (hΨ₀ : ∀ t u v, imInnerSymplecticForm F (Ψ₀ t u) (Ψ₀ t v) = imInnerSymplecticForm F u v),
      Continuous S₀ ∧ Periodic S₀ 1 ∧
      (∀ t v w, (⟪S₀ t v, w⟫_ℂ).im + (⟪v, S₀ t w⟫_ℂ).im = 0) ∧
      (¬ Module.End.HasEigenvalue ((dysonSeriesLeft S₀ 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1) ∧
      (∀ t : unitInterval, Ψ₀ t = dysonSeriesLeft S₀ t) ∧
      (imInnerSymplecticForm F).conleyZehnderIndex Ψ₀ hΨ₀ = -Module.finrank ℂ F ∧
      (∀ s t : ℝ, 2 ≤ s → (I * conj (deriv positive.cylindricalEndLift (s + t * I))) •
        C₀ (realChart positive.cylindricalEndLift (s, t)) = S₀ t) ∧
      MemLp (fun z ↦ firstOrderJetCoeff 𝐢L ((√(cylindricalWeight z))⁻¹ • C₀ z)) ∞
        (volume.restrict univ) ∧
      ((jetOperator 2 (volume.restrict univ) fun z ↦
        firstOrderJetCoeff 𝐢L ((√(cylindricalWeight z))⁻¹ • C₀ z)).comp
          (ConformalSobolev.H1 F univ cylindricalWeight).subtypeL).IsFredholm ∧
      ((jetOperator 2 (volume.restrict univ) fun z ↦
        firstOrderJetCoeff 𝐢L ((√(cylindricalWeight z))⁻¹ • C₀ z)).comp
          (ConformalSobolev.H1 F univ cylindricalWeight).subtypeL).index = 0 := by
  set ω := imInnerSymplecticForm F
  have hπ2 : π < 2 * π := by linarith [pi_pos]
  have hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ π / 2 * ‖y‖ ^ 2) :=
    contDiff_uncurry_mul_norm_sq ℂ (π / 2)
  have hx (t : ℝ) := hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq (G := F) (π / 2) t
  have hres : ∀ k : ℤ, π ≠ 2 * π * k := ne_mul_intCast_of_mem_Ioo two_pi_pos (m := 0)
    ⟨by simpa using pi_pos, by simpa using hπ2⟩
  have hF := isFredholm_floerConformalSobolevOperator_positive_div_two_mul_norm_sq (F := F) hres
  have hind := index_floerConformalSobolevOperator_positive_div_two_mul_norm_sq (F := F) pi_pos hπ2
  have hM := memLp_floerConformalJetCoeff_positive_div_two_mul_norm_sq (F := F) π
  have hM₀ := funext <| ω.floerConformalJetCoeff_def cylindricalWeight (fun _ _ ↦ 𝐢L)
    (fun z x ↦ positive.perturbation (fun _ y ↦ π / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ positive.perturbation (fun _ y ↦ π / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
    (fun _ ↦ 0)
  rw [floerConformalSobolevOperator_def, hM₀] at hF hind
  rw [hM₀] at hM
  have hS₀ : fderiv ℝ (ω.hamiltonianVectorField fun y ↦ π / 2 * ‖y‖ ^ 2) 0 =
      (((-π : ℝ) : ℂ) * I) • ContinuousLinearMap.id ℝ F := by
    rw [fderiv_hamiltonianVectorField_mul_norm_sq, show -2 * (π / 2) = -π by ring]
  refine ⟨_, fun _ ↦ fderiv ℝ (ω.hamiltonianVectorField fun y ↦ π / 2 * ‖y‖ ^ 2) 0,
    ω.linearizedFlowPath hH (x := fun _ ↦ 0) continuous_const,
    ω.apply_linearizedFlowPath_apply hH continuous_const, continuous_const, fun _ ↦ rfl,
    fun t v w ↦ ?_, ?_, fun t ↦ ω.linearizedFlowPath_apply hH continuous_const t, ?_,
    fun s t hs ↦ ?_, hM, hF, hind⟩
  · rw [hS₀]
    simp [inner_smul_left, inner_smul_right]
  · have h := ω.eigenspace_linearizedFlowPath_one_eq_bot hH
      (lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq (π / 2)) hx
      (isNondegenerateFixedPt_timeDependentHamiltonianFlow_div_two_mul_norm_sq_zero _ hres)
    rw [Module.End.hasEigenvalue_iff, not_not]
    simpa only [Path.target] using h
  · rw [← orbitConleyZehnderIndex_def, orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo (k := 0)
      ⟨by simpa using pi_pos, by simpa using (by linarith [pi_pos] : π / 2 < π)⟩]
    simp
  · rw [hS₀]
    exact smul_floerLinearizationCoeff_positive_div_two_mul_norm_sq hs t

/-! ### The index formula -/

/-- **The end of the operator.** If `i conj(φ') C(φ)` converges to the loop `S` at the end, then the
coefficient field of `∂s + i ∂t + C`, read along the end lift `φ` through the jet coefficient of the
transfer, converges to the end model of `S`. -/
private theorem tendstoUniformlyOn_comp_transferCoeff {C : ℝ × ℝ → F →L[ℝ] F} {S : ℝ → F →L[ℝ] F}
    (hend : TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (deriv positive.cylindricalEndLift (s + t * I))) •
        C (realChart positive.cylindricalEndLift (s, t))) S atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ (firstOrderJetCoeff 𝐢L
        ((√(cylindricalWeight (endLiftBandChart.chart (s, t))))⁻¹ •
          C (endLiftBandChart.chart (s, t)))).comp
      (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) (endModel S)
      atTop (Icc 0 1) := by
  refine TendstoUniformlyOn.of_norm_sub_le_mul_norm_sub (β := F × F × F →L[ℝ] F)
    (γ := F →L[ℝ] F) (K := 1 + ‖(𝐢L : F →L[ℝ] F)‖) hend (.of_forall fun s t _ ↦ ?_)
  rw [firstOrderJetCoeff_comp_transferCoeff, endModel,
    stationaryJetCoeff_eq_of_snd_eq (z := (0, t)) (z' := (s, t)) rfl,
    ← ContinuousLinearMap.comp_sub, endLiftBandChart_chart]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  gcongr
  · rw [endRotation_def]
    exact AlmostComplexStructure.norm_rotation_le _ (Real.cos_sq_add_sin_sq _)
  · exact norm_stationaryJetCoeff_sub_le _ _ _

variable {C : ℝ × ℝ → F →L[ℝ] F} {S : ℝ → F →L[ℝ] F} {B : F →L[ℝ] F}

/-- **The index formula for the positive plane**, which changes the end of the model operator from
the loop `-π i` to `S`. -/
private theorem isFredholm_and_index_eq_finrank_add_positive
    (hC : MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ • C z) ∞ (volume.restrict univ))
    (hSc : Continuous S) (hSp : Periodic S 1)
    (hSω : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0)
    (hnd : ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hend : TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (deriv positive.cylindricalEndLift (s + t * I))) •
        C (realChart positive.cylindricalEndLift (s, t))) S atTop (Icc 0 1))
    (Ψ : Path 1 B)
    (hΨ : ∀ t u v, imInnerSymplecticForm F (Ψ t u) (Ψ t v) = imInnerSymplecticForm F u v)
    (hΨf : ∀ t : unitInterval, Ψ t = dysonSeriesLeft S t) :
    ((jetOperator 2 (volume.restrict univ) fun z ↦
      firstOrderJetCoeff 𝐢L ((√(cylindricalWeight z))⁻¹ • C z)).comp
        (ConformalSobolev.H1 F univ cylindricalWeight).subtypeL).IsFredholm ∧
    (((jetOperator 2 (volume.restrict univ) fun z ↦
      firstOrderJetCoeff 𝐢L ((√(cylindricalWeight z))⁻¹ • C z)).comp
        (ConformalSobolev.H1 F univ cylindricalWeight).subtypeL).index : ℝ) =
      Module.finrank ℂ F + (imInnerSymplecticForm F).conleyZehnderIndex Ψ hΨ := by
  obtain ⟨C₀, S₀, Ψ₀, hΨ₀, hS₀c, hS₀p, hS₀ω, hnd₀, hΨ₀f, hCZ₀, hC₀, hM₀, hF₀, hind₀⟩ :=
    exists_model (F := F)
  obtain ⟨hN, hFN, hindN⟩ := memLp_and_isFredholm_and_index_interpolation hS₀c hSc hS₀p hSp hS₀ω
    hSω hnd₀ hnd Ψ₀ Ψ hΨ₀ hΨ hΨ₀f hΨf
  have hend₀ : TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (deriv positive.cylindricalEndLift (s + t * I))) •
        C₀ (realChart positive.cylindricalEndLift (s, t))) S₀ atTop (Icc 0 1) := by
    refine TendstoUniformlyOn.const_left.congr ?_
    filter_upwards [eventually_ge_atTop 2] with s hs t _ using (hC₀ s t hs).symm
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := F)
  have hM := memLp_top_firstOrderJetCoeff
    (memLp_top_const (μ := volume.restrict (univ : Set (ℝ × ℝ))) (𝐢L : F →L[ℝ] F)) hC
  obtain ⟨hF, hind⟩ := endLiftBandChart.isFredholm_and_index_eq_add_of_tendsto_end
    isWeight_cylindricalWeight continuous_cylindricalWeight.measurable
    contDiff_endLiftBandChart_chart
    (fun K _ hK ↦ exists_forall_le_fst_endLiftBandChart_chart_notMem K hK)
    coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
    (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
    (fun _ hζ ↦ one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith))
    hM₀ hM (ae_of_all _ fun z b c ↦ by simp [firstOrderJetCoeff_apply])
    (fun ε hε T ↦ ⟨_, isCompact_setOf_norm_equivRealProdCLM_symm_le (Real.exp (2 * π * T)),
      subset_univ _, ae_of_all _ fun z hz hzT ↦ absurd hzT (by
        simpa [endBandCoord_apply] using (lt_fst_endLiftCoord_of_exp_lt_norm (not_le.1 hz)).le)⟩)
    (tendstoUniformlyOn_comp_transferCoeff hend₀) (tendstoUniformlyOn_comp_transferCoeff hend)
    hN hF₀ hFN
  refine ⟨hF, ?_⟩
  rw [hind, hind₀, zero_add, hindN, hCZ₀, sub_neg_eq_add, add_comm]

omit [FiniteDimensional ℂ F] in
/-- **Reversing the end of the negative plane.** If `i conj(φ₋') C(φ₋)` converges to the
one-periodic loop `S` at the end of the negative plane, then `i conj(φ₊') C(φ₊)` converges to
`t ↦ -S(-t)` at the end of the positive plane, since `φ₊(s, t) = φ₋(-s, -t)`. -/
private theorem tendstoUniformlyOn_positive_of_negative (hSp : Periodic S 1)
    (hend : TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (deriv negative.cylindricalEndLift ((negative.endSign * s : ℝ) + t * I))) •
        C (realChart negative.cylindricalEndLift (negative.endSign * s, t))) S atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (deriv positive.cylindricalEndLift (s + t * I))) •
        C (realChart positive.cylindricalEndLift (s, t))) (fun t ↦ -S (-t)) atTop (Icc 0 1) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hend ε hε] with s hs t ht
  have h := hs (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hφ : negative.cylindricalEndLift ((-s : ℝ) + (1 - t : ℝ) * I) =
      positive.cylindricalEndLift (s + t * I) := by
    have := negative.periodic_cylindricalEndLift (-s) (-t)
    dsimp only at this
    rw [sub_eq_neg_add, this, cylindricalEndLift_negative]
    congr 1
    push_cast
    ring
  rw [realChart_mk, deriv_cylindricalEndLift] at h ⊢
  rw [endSign_negative, neg_one_mul, hφ, ← dist_neg_neg, ← neg_smul] at h
  rw [show S (-t) = S (1 - t) by rw [sub_eq_neg_add, hSp]]
  convert h using 3
  simp

/-- **The index of a Cauchy–Riemann operator on a PSS plane with a nondegenerate asymptotic
loop.** Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, let
`p` be a PSS plane with end sign `ε` and end lift `φ(s, t) = exp (2π ε (s + i t))`, and let
`D = ∂s + i ∂t + C(z)` be a first-order operator on the plane whose zeroth-order term
`(√ρ)⁻¹ C` on conformal jets, for the cylindrical weight `ρ`, is essentially bounded. Let `S` be a
one-periodic continuous loop of infinitesimally symplectic maps for `Im ⟪·, ·⟫` whose return map
`Ψ(1)` has no eigenvalue `1`, and suppose that `i conj(φ'(s, t)) C(φ(s, t))` converges to `S(t)` as
`ε s → ∞`, uniformly over `t ∈ [0, 1]`. Then the realization `W^{1,2}(ℂ, F) → L²(ℂ, F)` of `D` is
Fredholm, of index `n + ε CZ(Ψ)`, for the propagator `Ψ` on `[0, 1]` of `ζ' = S(t) ζ`: the index is
`n + CZ(Ψ)` for the positive plane and `n - CZ(Ψ)` for the negative one. -/
theorem isFredholm_jetOperator_comp_subtypeL_and_index_eq_finrank_add_endSign_mul_conleyZehnderIndex
    (p : PSSPlane)
    (hC : MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ • C z) ∞ (volume.restrict univ))
    (hSc : Continuous S) (hSp : Periodic S 1)
    (hSω : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0)
    (hnd : ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hend : TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (deriv p.cylindricalEndLift ((p.endSign * s : ℝ) + t * I))) •
        C (realChart p.cylindricalEndLift (p.endSign * s, t))) S atTop (Icc 0 1))
    (Ψ : Path 1 B)
    (hΨ : ∀ t u v, imInnerSymplecticForm F (Ψ t u) (Ψ t v) = imInnerSymplecticForm F u v)
    (hΨf : ∀ t : unitInterval, Ψ t = dysonSeriesLeft S t) :
    ((jetOperator 2 (volume.restrict univ) fun z ↦ firstOrderJetCoeff
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
      ((√(cylindricalWeight z))⁻¹ • C z)).comp
        (ConformalSobolev.H1 F univ cylindricalWeight).subtypeL).IsFredholm ∧
    (((jetOperator 2 (volume.restrict univ) fun z ↦ firstOrderJetCoeff
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
      ((√(cylindricalWeight z))⁻¹ • C z)).comp
        (ConformalSobolev.H1 F univ cylindricalWeight).subtypeL).index : ℝ) =
      Module.finrank ℂ F + p.endSign * (imInnerSymplecticForm F).conleyZehnderIndex Ψ hΨ := by
  cases p with
  | positive =>
    simp only [endSign_positive, one_mul] at hend ⊢
    exact isFredholm_and_index_eq_finrank_add_positive hC hSc hSp hSω hnd hend Ψ hΨ hΨf
  | negative =>
    -- Read in the end lift of the positive plane, the loop at the end is `S∨(t) = -S(-t)`.
    set S' : ℝ → F →L[ℝ] F := fun t ↦ -S (-t)
    have hS'c : Continuous S' := (hSc.comp continuous_neg).neg
    have hS'ω (t : ℝ) (v w : F) : (⟪S' t v, w⟫_ℂ).im + (⟪v, S' t w⟫_ℂ).im = 0 := by
      have h := hSω (-t) v w
      simp only [S', neg_apply, inner_neg_left, inner_neg_right, neg_im]
      linarith
    -- The propagator of the reversed loop is a path of symplectic maps.
    let Ψ' : Path (1 : F →L[ℝ] F) (dysonSeriesLeft S' 1) :=
      { toFun := fun t ↦ dysonSeriesLeft S' t
        continuous_toFun := (continuous_dysonSeriesLeft hS'c).comp continuous_subtypeVal
        source' := by simp
        target' := by simp }
    have hΨ'f (t : unitInterval) : Ψ' t = dysonSeriesLeft S' t := rfl
    have hΨ' (t : unitInterval) (u v : F) :
        imInnerSymplecticForm F (Ψ' t u) (Ψ' t v) = imInnerSymplecticForm F u v := by
      simpa only [zero_smul, sub_zero, hΨ'f] using apply_dysonSeriesLeft_sub_smul_apply
        (J := fun _ ↦ 𝐢) hS'c continuous_const (fun _ ↦ imInnerSymplecticForm_compatible.invariant)
        (by simpa only [imInnerSymplecticForm_apply] using hS'ω) 0 t u v
    have hCZ : (imInnerSymplecticForm F).conleyZehnderIndex Ψ' hΨ' =
        -(imInnerSymplecticForm F).conleyZehnderIndex Ψ hΨ := by
      refine conleyZehnderIndex_eq_neg_of_apply_apply_eq _ Ψ Ψ' hΨ hΨ' rfl fun t v ↦ ?_
      have hB : B = dysonSeriesLeft S 1 := by simpa using hΨf 1
      rw [hΨf, unitInterval.coe_symm_eq, hB, hΨ'f, ← mul_apply_eq_comp,
        dysonSeriesLeft_neg_comp_neg_mul_of_periodic hSc hSp]
    obtain ⟨hF, hind⟩ := isFredholm_and_index_eq_finrank_add_positive hC hS'c
      (hSp.comp_neg.comp Neg.neg) hS'ω
      ((hasEigenvalue_one_dysonSeriesLeft_neg_comp_neg_iff_of_periodic hSc hSp).not.2 hnd)
      (tendstoUniformlyOn_positive_of_negative hSp hend) Ψ' hΨ' hΨ'f
    exact ⟨hF, by rw [hind, hCZ, endSign_negative, neg_one_mul]⟩

end TauCeti.Floer.PSSPlane
