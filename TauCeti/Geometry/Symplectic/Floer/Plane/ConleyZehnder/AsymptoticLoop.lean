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
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.ODE.DysonSeries.Reflection
import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
import TauCeti.Geometry.Symplectic.Floer.Plane.Index
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.EndLift
import TauCeti.Geometry.Symplectic.Floer.Sobolev.BandChart.AsymptoticLoop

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
`TauCeti.ConformalBandChart.isFredholm_and_index_eq_add_conleyZehnderIndex_sub` this adds
`CZ(Ψ) + n` to the index. The end lift of the negative plane is that of the positive one run
backwards, which replaces `S(t)` by `-S(-t)` and changes the sign of the Conley–Zehnder index.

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

/-! ### The derivative of the end lift -/

/-- The derivative `∂s φ` of the end lift of the positive plane, as a real map and read in `ℂ`, is
its complex derivative `φ'`. -/
private theorem equivRealProdCLM_symm_fderiv_endLiftBandChart_chart (s t : ℝ) :
    equivRealProdCLM.symm (fderiv ℝ endLiftBandChart.chart (s, t) (1, 0)) =
      deriv positive.cylindricalEndLift (s + t * I) := by
  rw [endLiftBandChart_chart, TauCeti.Complex.fderiv_realChart_apply
    ((positive.hasDerivAt_cylindricalEndLift _).differentiableAt.hasDerivAt)]
  simp [equivRealProdCLM_symm_apply]

/-- The unit tangent of the end lift of the positive plane is `(cos (2π t), sin (2π t))`. -/
private theorem inv_scale_smul_fderiv_endLiftBandChart_chart (ζ : ℝ × ℝ) :
    (endLiftBandChart.scale ζ)⁻¹ • fderiv ℝ endLiftBandChart.chart ζ (1, 0) =
      (Real.cos (2 * π * ζ.2), Real.sin (2 * π * ζ.2)) := by
  have hr := (endLiftScale_pos ζ).ne'
  rw [endLiftBandChart_chart, endLiftBandChart_scale, fderiv_realChart_positive_one_zero,
    Prod.smul_mk, smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hr, inv_mul_cancel_left₀ hr]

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

/-- **The model operator.** The linearized operator of the positive plane of `(π / 2) ‖y‖²` along
the constant map `0` is an operator `∂s + i ∂t + C₀` on the plane with essentially bounded
coefficient field, Fredholm of index `0`, whose zeroth-order term is, beyond the height `2` of the
end, that of the constant loop `-π i`. -/
private theorem exists_model :
    ∃ C₀ : ℝ × ℝ → F →L[ℝ] F,
      (∀ s t : ℝ, 2 ≤ s → (I * conj (deriv positive.cylindricalEndLift (s + t * I))) •
        C₀ (realChart positive.cylindricalEndLift (s, t)) =
          (((-2 * (π / 2) : ℝ) : ℂ) * I) • ContinuousLinearMap.id ℝ F) ∧
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ • C₀ z) ∞ (volume.restrict univ) ∧
      ((jetOperator 2 (volume.restrict univ) fun z ↦
        firstOrderJetCoeff 𝐢L ((√(cylindricalWeight z))⁻¹ • C₀ z)).comp
          (ConformalSobolev.H1 F univ cylindricalWeight).subtypeL).IsFredholm ∧
      ((jetOperator 2 (volume.restrict univ) fun z ↦
        firstOrderJetCoeff 𝐢L ((√(cylindricalWeight z))⁻¹ • C₀ z)).comp
          (ConformalSobolev.H1 F univ cylindricalWeight).subtypeL).index = 0 := by
  have hπ2 : π < 2 * π := by linarith [pi_pos]
  have hF := isFredholm_floerConformalSobolevOperator_positive_div_two_mul_norm_sq (F := F)
    (ne_mul_intCast_of_mem_Ioo two_pi_pos (m := 0) ⟨by simpa using pi_pos, by simpa using hπ2⟩)
  have hind := index_floerConformalSobolevOperator_positive_div_two_mul_norm_sq (F := F) pi_pos hπ2
  rw [floerConformalSobolevOperator_def, funext (floerConformalJetCoeff_def _ _ _ _ _ _)]
    at hF hind
  have hC₀ (s t : ℝ) (hs : 2 ≤ s) :=
    smul_floerLinearizationCoeff_positive_div_two_mul_norm_sq (F := F) hs t
  have hK (v : ℂ) := positive.contDiff_uncurry_perturbation (n := 2) (fun _ ↦ rfl)
    (contDiff_uncurry_mul_norm_sq (G := F) ℂ (π / 2)) v
  refine ⟨_, fun s t hs ↦ ?_, ?_, hF, hind⟩
  · rw [hC₀ s t hs, show -2 * (π / 2) = -π by ring]
  · refine positive.memLp_inv_sqrt_cylindricalWeight_smul_of_tendstoUniformlyOn
      (continuous_iff_continuousAt.2 fun z ↦ continuousAt_floerLinearizationCoeff _
        contDiffAt_const (hK 1).contDiffAt (hK I).contDiffAt contDiffAt_const)
      (S := fun _ ↦ (((-π : ℝ) : ℂ) * I) • ContinuousLinearMap.id ℝ F)
      (TendstoUniformlyOn.const_left.congr ?_)
    filter_upwards [eventually_ge_atTop 2] with s hs t _
    simpa only [endSign_positive, one_mul, const_apply] using (hC₀ s t hs).symm

/-! ### The index formula -/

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
  obtain ⟨C₀, hC₀, hM₀, hF₀, hind₀⟩ := exists_model (F := F)
  have hπ : ∀ k : ℤ, 2 * (π / 2) ≠ 2 * π * k := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact ne_mul_intCast_of_mem_Ioo two_pi_pos (m := 0)
      ⟨by simpa using pi_pos, by simpa using (by linarith [pi_pos] : π < 2 * π)⟩
  have hCZ₀ := conleyZehnderIndex_propagatorPath_const_mul_I (G := F) (a := π / 2) (k := 0)
    ⟨by simpa using pi_pos, by simpa using (by linarith [pi_pos] : π / 2 < π)⟩
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := F)
  simp only [← equivRealProdCLM_symm_fderiv_endLiftBandChart_chart, ← endLiftBandChart_chart]
    at hC₀ hend
  obtain ⟨hF, hind⟩ := endLiftBandChart.isFredholm_and_index_eq_add_conleyZehnderIndex_sub
    isWeight_cylindricalWeight continuous_cylindricalWeight.measurable
    contDiff_endLiftBandChart_chart
    (fun K _ hK ↦ exists_forall_le_fst_endLiftBandChart_chart_notMem K hK)
    coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
    (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
    (fun _ hζ ↦ one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith))
    (θ := fun t ↦ (Real.cos (2 * π * t), Real.sin (2 * π * t)))
    inv_scale_smul_fderiv_endLiftBandChart_chart hM₀ hC
    (fun ε hε T ↦ ⟨_, isCompact_setOf_norm_equivRealProdCLM_symm_le (Real.exp (2 * π * T)),
      subset_univ _, ae_of_all _ fun z hz hzT ↦ absurd hzT (by
        simpa [endBandCoord_apply] using (lt_fst_endLiftCoord_of_exp_lt_norm (not_le.1 hz)).le)⟩)
    continuous_const hSc (fun _ ↦ rfl) hSp (fun _ ↦ im_inner_mul_I_smul_id_add_eq_zero _) hSω
    (not_hasEigenvalue_dysonSeriesLeft_const_mul_I hπ) hnd
    (TendstoUniformlyOn.const_left.congr (by
      filter_upwards [eventually_ge_atTop 2] with s hs t _ using (hC₀ s t hs).symm)) hend
    (propagatorPath continuous_const) Ψ
    (imInnerSymplecticForm_propagatorPath_apply continuous_const
      fun _ ↦ im_inner_mul_I_smul_id_add_eq_zero _) hΨ (propagatorPath_apply _) hΨf hF₀
  refine ⟨hF, ?_⟩
  rw [hind, hind₀, hCZ₀]
  push_cast
  ring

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
    let Ψ' := propagatorPath hS'c
    have hΨ'f (t : unitInterval) : Ψ' t = dysonSeriesLeft S' t := propagatorPath_apply hS'c t
    have hΨ' := imInnerSymplecticForm_propagatorPath_apply hS'c hS'ω
    have hCZ : (imInnerSymplecticForm F).conleyZehnderIndex Ψ' hΨ' =
        -(imInnerSymplecticForm F).conleyZehnderIndex Ψ hΨ := by
      refine conleyZehnderIndex_eq_neg_of_apply_apply_eq _ Ψ Ψ' hΨ hΨ' rfl fun t v ↦ ?_
      have hB : B = dysonSeriesLeft S 1 := by simpa using hΨf 1
      rw [hΨf, unitInterval.coe_symm_eq, hB, hΨ'f, ← mul_apply_eq_comp,
        dysonSeriesLeft_neg_comp_neg_mul_of_periodic hSc hSp]
    obtain ⟨hF, hind⟩ := isFredholm_and_index_eq_finrank_add_positive hC hS'c
      (hSp.comp_neg.comp Neg.neg) hS'ω
      (by simpa [S'] using
        (hasEigenvalue_dysonSeriesLeft_neg_comp_neg_iff_of_periodic hSc hSp 1).not.2 (by simpa))
      (tendstoUniformlyOn_positive_of_negative hSp hend) Ψ' hΨ' hΨ'f
    exact ⟨hF, by rw [hind, hCZ, endSign_negative, neg_one_mul]⟩

end TauCeti.Floer.PSSPlane
