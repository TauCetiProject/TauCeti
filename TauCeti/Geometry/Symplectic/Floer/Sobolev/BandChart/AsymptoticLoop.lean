/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.ChangeEnd
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Propagator
public import TauCeti.Geometry.Symplectic.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.BandChart
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import TauCeti.Geometry.Symplectic.Floer.Sobolev.PathOfLoops
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.UniformSpace.UniformConvergence.Rate

/-!
# Changing the asymptotic loop of a Cauchy–Riemann operator at an end

Let `F` be a finite-dimensional complex inner product space, with the symplectic form
`Im ⟪·, ·⟫`, let `U` be a planar domain with a weight `ρ`, and let `φ` be a conformal band chart of
an end of `U` (`TauCeti.ConformalBandChart`). An operator `D ξ = ∂s ξ + i ∂t ξ + C(z) ξ` on `U`
has the coefficient field `(√ρ)⁻¹ C` on conformal jets. Since `φ` is holomorphic, `D` read along
`φ` is, up to the factor `conj φ'`, the operator `∂s + i (∂t - S)` for `S = i conj(φ') C(φ)`. This
file proves that if this field of maps converges to a nondegenerate loop `S(t)` far out on the end,
then changing the loop changes the index of `D` by the difference of the Conley–Zehnder indices
(`TauCeti.ConformalBandChart.isFredholm_and_index_eq_add_conleyZehnderIndex_sub`):

`ind D = ind D₀ + CZ(Ψ) - CZ(Ψ₀)`,

for operators `D₀` and `D` whose zeroth-order terms come together off compact sets away from the
end, with the asymptotic loops `S₀` and `S` of propagators `Ψ₀` and `Ψ`. The loops need only be
continuous, and the operators need not be linearizations of a Floer equation along a map. This
reduces the index on a surface with cylindrical ends to that of a model operator, one end at a
time.

The proof reads the coefficient field along `φ`: it is the rotation `φ' / |φ'|` composed with the
coefficient field of `∂s + i (∂t - S)`
(`TauCeti.ConformalBandChart.firstOrderJetCoeff_comp_transferCoeff_eq_rotation_comp`). When the
rotation depends only on the angle `t`, as on the ends `exp (2π (s + i t))`, the cylinder operator
that interpolates between the two loops is Fredholm of index `CZ(Ψ) - CZ(Ψ₀)`
(`TauCeti.Floer.index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub`), and
`TauCeti.ConformalBandChart.isFredholm_and_index_eq_add_of_tendsto_end` adds it to the index.

The loops of the model operators to which this is applied are the constant loops of the quadratic
Hamiltonians `a ‖y‖²` (`TauCeti.not_hasEigenvalue_dysonSeriesLeft_const_mul_I`,
`TauCeti.conleyZehnderIndex_propagatorPath_const_mul_I`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Chapter 10 and Appendix C, on the index of real
  Cauchy–Riemann operators and its additivity under gluing.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of Cauchy–Riemann operators on surfaces with cylindrical ends.
-/

public section

noncomputable section

open Complex Function Set Filter MeasureTheory
open Real (smoothTransition)
open scoped Topology ENNReal InnerProductSpace Real ComplexConjugate

namespace TauCeti

open Floer StripSobolev SymplecticForm

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U)

local notation "𝐢" => AlmostComplexStructure.ofComplexModule F
local notation "𝐢L" =>
  LinearMap.toContinuousLinearMap (AlmostComplexStructure.toLinearMap (𝐢))

/-! ### The zeroth-order term read along the chart -/

variable [FiniteDimensional ℂ F]

/-- **A Cauchy–Riemann operator read along a conformal band chart.** The coefficient field at `φ(ζ)`
of `∂s + i ∂t + C`, composed with the jet coefficient of the transfer along `φ`, is the rotation of
the chart composed with the coefficient field of `∂s + i (∂t - S)`, for `S = i conj(φ') C`. -/
theorem firstOrderJetCoeff_comp_transferCoeff_eq_rotation_comp {ρ : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ}
    (hρ : 0 < ρ (Φ.chart ζ)) (C : F →L[ℝ] F) :
    (firstOrderJetCoeff 𝐢L ((√(ρ (Φ.chart ζ)))⁻¹ • C)).comp
        (Φ.transferCoeff ρ (fun _ ↦ 1) ζ) =
      (Φ.rotation (fun _ ↦ 𝐢) ζ).comp (stationaryJetCoeff (fun _ ↦ 𝐢)
        (fun _ ↦ (I * conj (equivRealProdCLM.symm (fderiv ℝ Φ.chart ζ (1, 0)))) • C) ζ) := by
  have hd : conj (equivRealProdCLM.symm (fderiv ℝ Φ.chart ζ (1, 0))) =
      ((fderiv ℝ Φ.chart ζ (1, 0)).1 : ℂ) - (fderiv ℝ Φ.chart ζ (1, 0)).2 * I := by
    apply Complex.ext <;> simp [equivRealProdCLM_symm_apply]
  rw [Φ.firstOrderJetCoeff_comp_transferCoeff hρ (fun _ ↦ 𝐢) C, hd,
    stationaryJetCoeff_eq_firstOrderJetCoeff]
  congr 2
  ext v
  simp only [← Complex.coe_smul (E := F), sub_apply, smul_apply, neg_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    AlmostComplexStructure.ofComplexModule_apply, smul_smul, ← sub_smul, ← neg_smul]
  congr 1
  -- The scalar identity `w = -(i (i w))`, for `w = a - b i` and `(a, b) = ∂s φ`, is `i² = -1`.
  linear_combination (((fderiv ℝ Φ.chart ζ (1, 0)).1 : ℂ) -
    (fderiv ℝ Φ.chart ζ (1, 0)).2 * I) * I_sq

/-! ### The interpolating cylinder -/

/-- The rotation of the chart along a fixed almost complex structure depends only on the unit
tangent `φ' / |φ'|` of the chart. -/
private theorem rotation_const_eq_of_inv_scale_smul_eq (J : AlmostComplexStructure F) {ζ ζ' : ℝ × ℝ}
    (h : (Φ.scale ζ)⁻¹ • fderiv ℝ Φ.chart ζ (1, 0) =
      (Φ.scale ζ')⁻¹ • fderiv ℝ Φ.chart ζ' (1, 0)) :
    Φ.rotation (fun _ ↦ J) ζ = Φ.rotation (fun _ ↦ J) ζ' := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
  simp only [rotation_def, smul_add, smul_smul, h₁, h₂]

/-- The coefficient field, at the angle `t`, of the operator `∂s + i (∂t - S_t)` followed by the
rotation of the chart at `(0, t)`: the limit, far out on an end whose rotation depends only on the
angle, of the operators read along the chart. -/
private abbrev endModel (S : ℝ → F →L[ℝ] F) (t : ℝ) : F × F × F →L[ℝ] F :=
  (Φ.rotation (fun _ ↦ 𝐢) (0, t)).comp (stationaryJetCoeff (fun _ ↦ 𝐢) S (0, t))

/-- **The interpolating cylinder operator.** For two nondegenerate loops `S₀` and `S` of
infinitesimally symplectic maps, the operator on the cylinder whose coefficient field interpolates
between the end models of `S₀` and `S` is bounded and Fredholm, of index `CZ(Ψ) - CZ(Ψ₀)`: up to the
rotation of the chart, it is the operator of the path of loops `S₀ + β(s) (S - S₀)`. -/
private theorem memLp_and_isFredholm_and_index_interpolation
    (hrot : ∀ s t : ℝ, Φ.rotation (fun _ ↦ 𝐢) (s, t) = Φ.rotation (fun _ ↦ 𝐢) (0, t))
    {S₀ S : ℝ → F →L[ℝ] F} {B₀ B : F →L[ℝ] F} (hS₀c : Continuous S₀) (hSc : Continuous S)
    (hS₀p : Periodic S₀ 1) (hSp : Periodic S 1)
    (hS₀ω : ∀ t v w, (⟪S₀ t v, w⟫_ℂ).im + (⟪v, S₀ t w⟫_ℂ).im = 0)
    (hSω : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0)
    (hnd₀ : ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S₀ 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hnd : ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (Ψ₀ : Path 1 B₀) (Ψ : Path 1 B)
    (hΨ₀ : ∀ t u v, imInnerSymplecticForm F (Ψ₀ t u) (Ψ₀ t v) = imInnerSymplecticForm F u v)
    (hΨ : ∀ t u v, imInnerSymplecticForm F (Ψ t u) (Ψ t v) = imInnerSymplecticForm F u v)
    (hΨ₀f : ∀ t : unitInterval, Ψ₀ t = dysonSeriesLeft S₀ t)
    (hΨf : ∀ t : unitInterval, Ψ t = dysonSeriesLeft S t) :
    MemLp (loopInterpolation (Φ.endModel S₀) (Φ.endModel S)) ∞ stripMeasure ∧
    ((jetOperator 2 stripMeasure (loopInterpolation (Φ.endModel S₀) (Φ.endModel S))).comp
      (CylinderSobolev.H1 F).subtypeL).IsFredholm ∧
    (((jetOperator 2 stripMeasure (loopInterpolation (Φ.endModel S₀) (Φ.endModel S))).comp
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
  have heq : loopInterpolation (Φ.endModel S₀) (Φ.endModel S) =
      fun ζ ↦ (Φ.rotation (fun _ ↦ 𝐢) ζ).comp (N ζ) := by
    funext ⟨s, t⟩
    rw [loopInterpolation_apply, smoothSegmentPath_def]
    unfold endModel
    rw [hrot s t, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_smul,
      ← ContinuousLinearMap.comp_add]
    congr 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [N, add_apply, smul_apply, sub_apply, stationaryJetCoeff_apply,
      AlmostComplexStructure.ofComplexModule_apply]
    module
  have hN : MemLp N ∞ stripMeasure := memLp_jetCoeff_of_tendsto h𝒮c hbot htop hNv
  -- The loops on the circle are infinitesimally symplectic, as their lifts to the line are.
  have hω₀ : ∀ θ v w, (⟪T₀ θ v, w⟫_ℂ).im + (⟪v, T₀ θ w⟫_ℂ).im = 0 :=
    QuotientAddGroup.mk_surjective.forall.2 fun t ↦ by simpa only [hT₀] using hS₀ω t
  have hω₁ : ∀ θ v w, (⟪T₁ θ v, w⟫_ℂ).im + (⟪v, T₁ θ w⟫_ℂ).im = 0 :=
    QuotientAddGroup.mk_surjective.forall.2 fun t ↦ by simpa only [hT₁] using hSω t
  have hF := isFredholm_jetOperator_comp_subtypeL_of_tendsto h𝒮c hbot htop hω₀ hω₁
    (by simpa only [hT₀] using hnd₀) (by simpa only [hT₁] using hnd) hNv
  have hind := index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub h𝒮c hbot htop hω₀ hω₁
    (by simpa only [hT₀] using hnd₀) (by simpa only [hT₁] using hnd) hNv Ψ₀ Ψ hΨ₀ hΨ
    (by simpa only [hT₀] using hΨ₀f) (by simpa only [hT₁] using hΨf)
  have hR : MemLp (Φ.rotation fun _ ↦ 𝐢) ∞ stripMeasure :=
    Φ.memLp_rotation aestronglyMeasurable_const fun _ ↦ le_rfl
  have hR' : MemLp (Φ.rotation fun _ ↦ -𝐢) ∞ stripMeasure :=
    Φ.memLp_rotation aestronglyMeasurable_const fun _ ↦ le_rfl
  obtain ⟨hF', hind'⟩ := Φ.isFredholm_and_index_jetOperator_rotation_comp hR hR' hN hF
  rw [heq]
  exact ⟨hR.clm_comp ∞ hN, hF', by rw [hind', hind]⟩

/-! ### Changing the loop at an end -/

/-- **The end of the operator.** If `i conj(φ') C(φ)` converges to the loop `S` far out on the end,
then the coefficient field of `∂s + i ∂t + C`, read along `φ` through the jet coefficient of the
transfer, converges to the end model of `S`. -/
private theorem tendstoUniformlyOn_comp_transferCoeff {ρ : ℝ × ℝ → ℝ} {a : ℝ}
    (hrot : ∀ s t : ℝ, Φ.rotation (fun _ ↦ 𝐢) (s, t) = Φ.rotation (fun _ ↦ 𝐢) (0, t))
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    {C : ℝ × ℝ → F →L[ℝ] F} {S : ℝ → F →L[ℝ] F}
    (hend : TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (equivRealProdCLM.symm (fderiv ℝ Φ.chart (s, t) (1, 0)))) • C (Φ.chart (s, t)))
      S atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ (firstOrderJetCoeff 𝐢L
        ((√(ρ (Φ.chart (s, t))))⁻¹ • C (Φ.chart (s, t)))).comp
      (Φ.transferCoeff ρ (fun _ ↦ 1) (s, t))) (Φ.endModel S) atTop (Icc 0 1) := by
  refine TendstoUniformlyOn.of_norm_sub_le_mul_norm_sub (β := F × F × F →L[ℝ] F)
    (γ := F →L[ℝ] F) (K := 1 + ‖(𝐢L : F →L[ℝ] F)‖) hend ?_
  filter_upwards [eventually_ge_atTop a] with s hs t _
  have hpos : 0 < ρ (Φ.chart (s, t)) := Real.sqrt_pos.1 <|
    pos_of_mul_pos_right (one_pos.trans_le (hρ (s, t) hs)) (Φ.scale_pos _).le
  rw [Φ.firstOrderJetCoeff_comp_transferCoeff_eq_rotation_comp hpos, hrot s t, endModel,
    stationaryJetCoeff_eq_of_snd_eq (z := (0, t)) (z' := (s, t)) rfl,
    ← ContinuousLinearMap.comp_sub]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  gcongr
  · exact Φ.norm_rotation_le (fun _ ↦ 𝐢) (0, t)
  · exact norm_stationaryJetCoeff_sub_le _ _ _

variable {ρ β : ℝ × ℝ → ℝ} {Tr : CylinderSobolev.H1 F →L[ℝ] ConformalSobolev.H1 F U ρ} {τ a : ℝ}
  {θ : ℝ → ℝ × ℝ} {C₀ C : ℝ × ℝ → F →L[ℝ] F} {S₀ S : ℝ → F →L[ℝ] F} {B₀ B : F →L[ℝ] F}

/-- **Changing the asymptotic loop of a Cauchy–Riemann operator at an end.** Let the chart `φ` of
the end, the weight `ρ` and the far-end transfer `Tr` satisfy the hypotheses of
`TauCeti.ConformalBandChart.isFredholm_and_index_eq_add_of_tendsto_end`, and let the unit tangent
`φ' / |φ'|` of the chart be a function `θ` of the angle `t` alone. Let `D₀ = ∂s + i ∂t + C₀` and
`D = ∂s + i ∂t + C` be operators on `U` with essentially bounded zeroth-order terms on conformal
jets, which come together off compact sets away from the end: for all `ε > 0` and `T`, off some
compact subset of `U` they are within `ε` of each other where the height of the end is below `T`.
Suppose that `i conj(φ') C₀(φ)` and `i conj(φ') C(φ)` converge far out on the end, uniformly over
`t ∈ [0, 1]`, to one-periodic continuous loops `S₀` and `S` of infinitesimally symplectic maps for
`Im ⟪·, ·⟫`, whose propagators `Ψ₀` and `Ψ` have no eigenvalue `1` at time `1`. If `D₀` is
Fredholm, then so is `D`, and `ind D = ind D₀ + (CZ(Ψ) - CZ(Ψ₀))`. -/
theorem isFredholm_and_index_eq_add_conleyZehnderIndex_sub (hρw : ConformalSobolev.IsWeight U ρ)
    (hρm : Measurable ρ) (hφ : ContDiff ℝ 2 Φ.chart)
    (hφK : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → Φ.chart ζ ∉ K)
    (hTr : ∀ x, (Tr x : Lp (F × F × F) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (F × F × F) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := F) ρ β) ∞ stripMeasure)
    (hτ : ∀ ζ, ‖Φ.transferCoeff (V := F) ρ β ζ‖ ≤ τ)
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := F) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hrot : ∀ ζ : ℝ × ℝ, (Φ.scale ζ)⁻¹ • fderiv ℝ Φ.chart ζ (1, 0) = θ ζ.2)
    (hC₀ : MemLp (fun z ↦ (√(ρ z))⁻¹ • C₀ z) ∞ (volume.restrict U))
    (hC : MemLp (fun z ↦ (√(ρ z))⁻¹ • C z) ∞ (volume.restrict U))
    (hlim : ∀ ε > 0, ∀ T : ℝ, ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ᵐ z ∂volume.restrict U, z ∉ K →
      (Φ.bandCoord z).1 < T → ‖(√(ρ z))⁻¹ • (C₀ z - C z)‖ ≤ ε)
    (hS₀c : Continuous S₀) (hSc : Continuous S) (hS₀p : Periodic S₀ 1) (hSp : Periodic S 1)
    (hS₀ω : ∀ t v w, (⟪S₀ t v, w⟫_ℂ).im + (⟪v, S₀ t w⟫_ℂ).im = 0)
    (hSω : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0)
    (hnd₀ : ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S₀ 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hnd : ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hend₀ : TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (equivRealProdCLM.symm (fderiv ℝ Φ.chart (s, t) (1, 0)))) • C₀ (Φ.chart (s, t)))
      S₀ atTop (Icc 0 1))
    (hend : TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (equivRealProdCLM.symm (fderiv ℝ Φ.chart (s, t) (1, 0)))) • C (Φ.chart (s, t)))
      S atTop (Icc 0 1))
    (Ψ₀ : Path 1 B₀) (Ψ : Path 1 B)
    (hΨ₀ : ∀ t u v, imInnerSymplecticForm F (Ψ₀ t u) (Ψ₀ t v) = imInnerSymplecticForm F u v)
    (hΨ : ∀ t u v, imInnerSymplecticForm F (Ψ t u) (Ψ t v) = imInnerSymplecticForm F u v)
    (hΨ₀f : ∀ t : unitInterval, Ψ₀ t = dysonSeriesLeft S₀ t)
    (hΨf : ∀ t : unitInterval, Ψ t = dysonSeriesLeft S t)
    (hD₀ : ((jetOperator 2 (volume.restrict U) fun z ↦ firstOrderJetCoeff
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
      ((√(ρ z))⁻¹ • C₀ z)).comp (ConformalSobolev.H1 F U ρ).subtypeL).IsFredholm) :
    ((jetOperator 2 (volume.restrict U) fun z ↦ firstOrderJetCoeff
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
      ((√(ρ z))⁻¹ • C z)).comp (ConformalSobolev.H1 F U ρ).subtypeL).IsFredholm ∧
    (((jetOperator 2 (volume.restrict U) fun z ↦ firstOrderJetCoeff
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
      ((√(ρ z))⁻¹ • C z)).comp (ConformalSobolev.H1 F U ρ).subtypeL).index : ℝ) =
      ((jetOperator 2 (volume.restrict U) fun z ↦ firstOrderJetCoeff
        (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
        ((√(ρ z))⁻¹ • C₀ z)).comp (ConformalSobolev.H1 F U ρ).subtypeL).index +
      ((imInnerSymplecticForm F).conleyZehnderIndex Ψ hΨ -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψ₀ hΨ₀) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have hR (s t : ℝ) : Φ.rotation (fun _ ↦ 𝐢) (s, t) = Φ.rotation (fun _ ↦ 𝐢) (0, t) :=
    Φ.rotation_const_eq_of_inv_scale_smul_eq _ ((hrot (s, t)).trans (hrot (0, t)).symm)
  obtain ⟨hN, hFN, hindN⟩ := Φ.memLp_and_isFredholm_and_index_interpolation hR hS₀c hSc hS₀p hSp
    hS₀ω hSω hnd₀ hnd Ψ₀ Ψ hΨ₀ hΨ hΨ₀f hΨf
  have hi := memLp_top_const (μ := volume.restrict U) (𝐢L : F →L[ℝ] F)
  obtain ⟨hF, hind⟩ := Φ.isFredholm_and_index_eq_add_of_tendsto_end hρw hρm hφ hφK hTr hβN hτ hβ1
    hρ (memLp_top_firstOrderJetCoeff hi hC₀) (memLp_top_firstOrderJetCoeff hi hC)
    (ae_of_all _ fun z b c ↦ by simp [firstOrderJetCoeff_apply])
    (fun ε hε T ↦ (hlim ε hε T).imp fun K ⟨hK, hKU, h⟩ ↦ ⟨hK, hKU, h.mono fun z hz hzK hzT ↦
      (norm_firstOrderJetCoeff_sub_firstOrderJetCoeff_le _ _ _).trans
        (by simpa only [← smul_sub] using hz hzK hzT)⟩)
    (Φ.tendstoUniformlyOn_comp_transferCoeff hR hρ hend₀)
    (Φ.tendstoUniformlyOn_comp_transferCoeff hR hρ hend) hN hD₀ hFN
  exact ⟨hF, by rw [hind, Int.cast_add, hindN]⟩

end ConformalBandChart

end TauCeti
