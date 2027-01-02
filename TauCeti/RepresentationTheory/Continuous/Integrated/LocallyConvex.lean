/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Basic
public import TauCeti.MeasureTheory.Integral.LocallyConvex.CompactSupport
public import TauCeti.RepresentationTheory.Continuous.Integrated.CompactSupport
public import TauCeti.RepresentationTheory.Compact.LocallyConvex.Integrated.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import TauCeti.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Compactly supported functions acting on a locally convex representation

Let `π` be a representation of a topological monoid `G` on a complete Hausdorff locally convex space
`V`, for instance a Fréchet space, such that `(g, v) ↦ π g v` is continuous, and let `μ` be a
measure on `G` which is finite on compact sets. A continuous function `f` with compact support acts
on `V` by the integral `π(f) v = ∫ f g • π g v ∂μ` of the weighted orbit
(`ContinuousMap.compactSupportIntegral`). Joint continuity of the action makes `π(f)` a continuous
operator.

This generalizes two constructions. For a Banach space, `π(f)` is the Bochner integral
`ContRepresentation.integratedOperatorCc`, which needs only a strongly continuous action. For a
compact group with its normalized Haar measure it is
`ContRepresentation.locallyConvexIntegratedOperator`.

## Main definitions

* `ContRepresentation.locallyConvexIntegratedOperatorCc`: the operators `π(f)`, linear in `f`.

## Main results

* `ContinuousLinearMap.apply_locallyConvexIntegratedOperatorCc`: a continuous linear map to a Banach
  space commutes with the integral.
* `ContRepresentation.eq_locallyConvexIntegratedOperatorCc_apply_iff`: the continuous functionals
  characterize `π(f) v`.
* `Seminorm.apply_locallyConvexIntegratedOperatorCc_le`: `p (π(f) v) ≤ ∫ ‖f g‖ * p (π g v) ∂μ`.
* `ContRepresentation.locallyConvexIntegratedOperatorCc_apply_mem`: a closed subspace which contains
  the translates of `v` by the support of `f` contains `π(f) v`.
* `ContRepresentation.locallyConvexIntegratedOperatorCc_eq_comp_of_mconvolution`: convolution acts
  by composition.
* `ContRepresentation.tendsto_locallyConvexIntegratedOperatorCc`: along an approximate identity
  `f i` the vectors `π(f i) v` tend to `v`.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., Theorem 3.27, for the integral.
* G. Warner, *Harmonic Analysis on Semi-Simple Lie Groups I*, §4.1.1.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti Topology
open scoped CompactlySupported ComplexOrder

namespace ContRepresentation

section Monoid

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [AddCommGroup V] [Module 𝕜 V] [Module ℝ V] [UniformSpace V]
  [IsUniformAddGroup V] [ContinuousSMul 𝕜 V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
  [CompleteSpace V] [T2Space V]
  (π : ContRepresentation 𝕜 G V) (hπ : Continuous fun p : G × V ↦ π p.1 p.2) (μ : Measure G)
  [IsFiniteMeasureOnCompacts μ]

/-- The weighted orbit `g ↦ f g • π g v`, as a continuous map. -/
private def weightedOrbit (f : C_c(G, 𝕜)) (v : V) : C(G, V) :=
  ⟨fun g ↦ f g • π g v, f.continuous.smul (continuous_apply_of_continuous_apply_prod hπ v)⟩

omit [MeasurableSpace G] [OpensMeasurableSpace G] [Module ℝ V] [ContinuousSMul ℝ V]
  [LocallyConvexSpace ℝ V] [CompleteSpace V] [T2Space V] in
private theorem weightedOrbit_apply (f : C_c(G, 𝕜)) (v : V) (g : G) :
    weightedOrbit π hπ f v g = f g • π g v :=
  rfl

omit [MeasurableSpace G] [OpensMeasurableSpace G] [Module ℝ V] [ContinuousSMul ℝ V]
  [LocallyConvexSpace ℝ V] [CompleteSpace V] [T2Space V] in
private theorem hasCompactSupport_weightedOrbit (f : C_c(G, 𝕜)) (v : V) :
    HasCompactSupport (weightedOrbit π hπ f v) :=
  f.hasCompactSupport.smul_right

/-- **The integrated operators of a locally convex representation.** A continuous function `f` with
compact support acts on a complete Hausdorff locally convex space, on which `G` acts jointly
continuously, by `π(f) v = ∫ f g • π g v ∂μ`. -/
def locallyConvexIntegratedOperatorCc : C_c(G, 𝕜) →ₗ[𝕜] V →L[𝕜] V where
  toFun f :=
    { toFun v := (weightedOrbit π hπ f v).compactSupportIntegral μ
        (hasCompactSupport_weightedOrbit π hπ f v)
      map_add' v w := by
        rw [← ContinuousMap.compactSupportIntegral_add]
        congr 1
        ext g
        simp [weightedOrbit_apply]
      map_smul' c v := by
        rw [RingHom.id_apply, ← ContinuousMap.compactSupportIntegral_smul]
        congr 1
        ext g
        simp [weightedOrbit_apply, smul_comm (f g) c]
      cont := by
        have h (v : V) := ContinuousMap.compactSetIntegral_eq_compactSupportIntegral μ
          (weightedOrbit π hπ f v) f.hasCompactSupport (isClosed_tsupport _).measurableSet
          (closure_mono (Function.support_smul_subset_left _ _))
        simp only [← h]
        exact ContinuousMap.continuous_compactSetIntegral_of_continuous_uncurry μ _ _
          ((f.continuous.comp (continuous_subtypeVal.comp continuous_snd)).smul
            (hπ.comp ((continuous_subtypeVal.comp continuous_snd).prodMk continuous_fst))) }
  map_add' f f' := by
    ext v
    refine Eq.trans ?_ (ContinuousMap.compactSupportIntegral_add μ
      (hasCompactSupport_weightedOrbit π hπ f v) (hasCompactSupport_weightedOrbit π hπ f' v))
    simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    ext g
    simp [weightedOrbit_apply, add_smul]
  map_smul' c f := by
    ext v
    refine Eq.trans ?_ (ContinuousMap.compactSupportIntegral_smul μ c _
      (hasCompactSupport_weightedOrbit π hπ f v))
    simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    ext g
    simp [weightedOrbit_apply, mul_smul]

/-- The defining integral formula for `π(f)`. -/
theorem locallyConvexIntegratedOperatorCc_apply (f : C_c(G, 𝕜)) (v : V) :
    locallyConvexIntegratedOperatorCc π hπ μ f v = ContinuousMap.compactSupportIntegral μ
      ⟨fun g ↦ f g • π g v, f.continuous.smul (continuous_apply_of_continuous_apply_prod hπ v)⟩
      (hasCompactSupport_def.2 f.hasCompactSupport.smul_right) :=
  (rfl)

/-- **A continuous linear map to a Banach space commutes with the integral defining `π(f) v`.** -/
theorem _root_.ContinuousLinearMap.apply_locallyConvexIntegratedOperatorCc {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F] (L : V →L[𝕜] F)
    (f : C_c(G, 𝕜)) (v : V) :
    L (locallyConvexIntegratedOperatorCc π hπ μ f v) = ∫ g, f g • L (π g v) ∂μ := by
  simp [locallyConvexIntegratedOperatorCc_apply, L.apply_compactSupportIntegral μ]

/-- **The vector `π(f) v` is characterized by the continuous linear functionals.** -/
theorem eq_locallyConvexIntegratedOperatorCc_apply_iff {f : C_c(G, 𝕜)} {v w : V} :
    w = locallyConvexIntegratedOperatorCc π hπ μ f v ↔
      ∀ ℓ : V →L[𝕜] 𝕜, ℓ w = ∫ g, f g * ℓ (π g v) ∂μ := by
  have : IsScalarTower ℝ 𝕜 V := inferInstance
  refine ⟨fun h ℓ ↦ ?_, fun h ↦ (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ ↦ ?_⟩
  · simpa [h] using ℓ.apply_locallyConvexIntegratedOperatorCc π hπ μ f v
  · have h' := h (ℓ.extendRCLike (𝕜 := 𝕜))
    simp only [← smul_eq_mul, ← ContinuousLinearMap.apply_locallyConvexIntegratedOperatorCc π hπ μ]
      at h'
    simpa using congr(RCLike.re $h')

/-- **The seminorm estimate**: `p (π(f) v) ≤ ∫ ‖f g‖ * p (π g v) ∂μ` for a continuous seminorm
`p`. -/
theorem _root_.Seminorm.apply_locallyConvexIntegratedOperatorCc_le {p : Seminorm 𝕜 V}
    (hp : Continuous p) (f : C_c(G, 𝕜)) (v : V) :
    p (locallyConvexIntegratedOperatorCc π hπ μ f v) ≤ ∫ g, ‖f g‖ * p (π g v) ∂μ := by
  have : IsScalarTower ℝ 𝕜 V := inferInstance
  rw [locallyConvexIntegratedOperatorCc_apply]
  refine ((p.restrictScalars ℝ).apply_compactSupportIntegral_le μ hp _ _).trans_eq ?_
  simp [map_smul_eq_mul]

/-- If a closed subspace contains the translates of `v` by the elements of the support of `f`, then
it contains `π(f) v`. The subspace need not be invariant. -/
theorem locallyConvexIntegratedOperatorCc_apply_mem {W : Submodule 𝕜 V} (hW : IsClosed (W : Set V))
    {f : C_c(G, 𝕜)} {v : V} (h : ∀ g ∈ tsupport f, π g v ∈ W) :
    locallyConvexIntegratedOperatorCc π hπ μ f v ∈ W := by
  have : IsScalarTower ℝ 𝕜 V := inferInstance
  rw [locallyConvexIntegratedOperatorCc_apply, ← Submodule.restrictScalars_mem ℝ]
  refine ContinuousMap.compactSupportIntegral_mem μ (by simpa using hW) _ fun g ↦ ?_
  rw [Submodule.restrictScalars_mem, ContinuousMap.coe_mk]
  by_cases hg : g ∈ tsupport f
  · exact W.smul_mem _ (h g hg)
  · simp [image_eq_zero_of_notMem_tsupport hg]

/-- **The integrated operators commute with intertwining maps.** -/
theorem _root_.ContIntertwiningMap.apply_locallyConvexIntegratedOperatorCc {W : Type*}
    [AddCommGroup W] [Module 𝕜 W] [Module ℝ W] [UniformSpace W] [IsUniformAddGroup W]
    [ContinuousSMul 𝕜 W] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W] [CompleteSpace W]
    [T2Space W] {π : ContRepresentation 𝕜 G V} {σ : ContRepresentation 𝕜 G W} (T : π →ⁱL σ)
    (hπ : Continuous fun p : G × V ↦ π p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (f : C_c(G, 𝕜)) (v : V) :
    T (locallyConvexIntegratedOperatorCc π hπ μ f v) =
      locallyConvexIntegratedOperatorCc σ hσ μ f (T v) := by
  refine (eq_locallyConvexIntegratedOperatorCc_apply_iff σ hσ μ).2 fun ℓ ↦ ?_
  simpa [T.isIntertwining] using
    (ℓ ∘L T.toContinuousLinearMap).apply_locallyConvexIntegratedOperatorCc π hπ μ f v

/-- On a trivial representation `f` acts by the scalar `∫ f ∂μ`. -/
@[simp]
theorem locallyConvexIntegratedOperatorCc_trivial
    (h : Continuous fun p : G × V ↦ trivial 𝕜 G V p.1 p.2) (f : C_c(G, 𝕜)) (v : V) :
    locallyConvexIntegratedOperatorCc (trivial 𝕜 G V) h μ f v = (∫ g, f g ∂μ) • v :=
  .symm <| (eq_locallyConvexIntegratedOperatorCc_apply_iff _ h μ).2 fun ℓ ↦ by
    simp [integral_mul_const]

/-- The distance from `π(f) v` to `(∫ f ∂μ) • v` is bounded by the oscillation of the orbit of `v`
on the support of `f`. -/
theorem _root_.Seminorm.apply_locallyConvexIntegratedOperatorCc_sub_le {p : Seminorm 𝕜 V}
    (hp : Continuous p) (f : C_c(G, 𝕜)) (v : V) :
    p (locallyConvexIntegratedOperatorCc π hπ μ f v - (∫ g, f g ∂μ) • v) ≤
      ∫ g, ‖f g‖ * p (π g v - v) ∂μ := by
  have : IsScalarTower ℝ 𝕜 V := inferInstance
  have ht : Continuous fun p : G × V ↦ trivial 𝕜 G V p.1 p.2 := by simpa using continuous_snd
  have h₁ := hasCompactSupport_weightedOrbit π hπ f v
  have h₂ := hasCompactSupport_weightedOrbit (trivial 𝕜 G V) ht f v
  have h := (p.restrictScalars ℝ).apply_compactSupportIntegral_le μ hp
    (weightedOrbit π hπ f v - weightedOrbit (trivial 𝕜 G V) ht f v) (h₁.sub h₂)
  rw [ContinuousMap.compactSupportIntegral_sub μ h₁ h₂] at h
  rw [← locallyConvexIntegratedOperatorCc_trivial μ ht f v]
  refine h.trans_eq ?_
  simp [weightedOrbit_apply, ← smul_sub, map_smul_eq_mul]

/-- **Approximate identities.** If the integrals of the functions `f i` tend to `1` and the measures
`‖f i‖ μ` tend to the unit mass at `1`, when tested on continuous functions, then `π(f i) v`
tends to `v` for every vector `v`. -/
theorem tendsto_locallyConvexIntegratedOperatorCc {ι : Type*} {l : Filter ι} {f : ι → C_c(G, 𝕜)}
    (h₁ : Tendsto (fun i ↦ ∫ g, f i g ∂μ) l (𝓝 1))
    (h : ∀ φ : G → ℝ, Continuous φ → Tendsto (fun i ↦ ∫ g, ‖f i g‖ * φ g ∂μ) l (𝓝 (φ 1))) (v : V) :
    Tendsto (fun i ↦ locallyConvexIntegratedOperatorCc π hπ μ (f i) v) l (𝓝 v) := by
  have : LocallyConvexSpace 𝕜 V := locallyConvexSpace_RCLike_iff.2 ‹_›
  suffices Tendsto (fun i ↦ locallyConvexIntegratedOperatorCc π hπ μ (f i) v -
      (∫ g, f i g ∂μ) • v) l (𝓝 0) by
    simpa using this.add (h₁.smul_const v)
  refine (PolynormableSpace.withSeminorms 𝕜 V).tendsto_nhds_iff_tendsto_zero.2 fun p ↦ ?_
  have hφ : Continuous fun g ↦ p.val (π g v - v) :=
    p.property.comp ((continuous_apply_of_continuous_apply_prod hπ v).sub continuous_const)
  refine squeeze_zero (fun _ ↦ apply_nonneg _ _) (fun i ↦ ?_) (by simpa using h _ hφ)
  simpa using p.val.apply_locallyConvexIntegratedOperatorCc_sub_le π hπ μ p.property (f i) v

end Monoid

/-! ### Comparison with the Bochner integral -/

section Banach

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V]
  [CompleteSpace V]
  (π : ContRepresentation 𝕜 G V) (hπ : Continuous fun p : G × V ↦ π p.1 p.2) (μ : Measure G)
  [IsFiniteMeasureOnCompacts μ]

/-- On a Banach space the integrated operators are the Bochner integrals of the weighted orbits. -/
theorem locallyConvexIntegratedOperatorCc_eq_integratedOperatorCc :
    locallyConvexIntegratedOperatorCc π hπ μ =
      integratedOperatorCc π (continuous_apply_of_continuous_apply_prod hπ) μ := by
  ext f v
  simpa [integratedOperatorCc_apply] using
    (ContinuousLinearMap.id 𝕜 V).apply_locallyConvexIntegratedOperatorCc π hπ μ f v

end Banach

/-! ### Comparison with the integrated operators of a compact group -/

section Compact

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [AddCommGroup V] [Module 𝕜 V] [Module ℝ V]
  [UniformSpace V] [IsUniformAddGroup V] [ContinuousSMul 𝕜 V] [ContinuousSMul ℝ V]
  [LocallyConvexSpace ℝ V] [CompleteSpace V] [T2Space V]
  (π : ContRepresentation 𝕜 G V) (hπ : Continuous fun p : G × V ↦ π p.1 p.2)

/-- For a compact group with its normalized Haar measure the integrated operators are those of
`ContRepresentation.locallyConvexIntegratedOperator`. -/
theorem locallyConvexIntegratedOperatorCc_haarProb (f : C_c(G, 𝕜)) :
    locallyConvexIntegratedOperatorCc π hπ (haarProb G) f =
      locallyConvexIntegratedOperator π hπ f.toContinuousMap := by
  have : IsScalarTower ℝ 𝕜 V := inferInstance
  ext v
  refine .symm <| (eq_locallyConvexIntegratedOperatorCc_apply_iff π hπ _).2 fun ℓ ↦ ?_
  rw [locallyConvexIntegratedOperator_apply, ℓ.apply_compactIntegral]
  simp

end Compact

/-! ### Translation and convolution -/

section Group

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [AddCommGroup V] [Module 𝕜 V] [Module ℝ V] [UniformSpace V]
  [IsUniformAddGroup V] [ContinuousSMul 𝕜 V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
  [CompleteSpace V] [T2Space V]
  (π : ContRepresentation 𝕜 G V) (hπ : Continuous fun p : G × V ↦ π p.1 p.2) (μ : Measure G)
  [IsFiniteMeasureOnCompacts μ]

/-- **Translation.** If left multiplication by `h` preserves `μ`, then `π h (π(f) v) = π(f') v` for
the left translate `f' = f (h⁻¹ * ·)`. -/
theorem apply_locallyConvexIntegratedOperatorCc {h : G} (hμ : MeasurePreserving (h * ·) μ μ)
    {f f' : C_c(G, 𝕜)} (hf' : ∀ g, f' g = f (h⁻¹ * g)) (v : V) :
    π h (locallyConvexIntegratedOperatorCc π hπ μ f v) =
      locallyConvexIntegratedOperatorCc π hπ μ f' v := by
  refine (eq_locallyConvexIntegratedOperatorCc_apply_iff π hπ μ).2 fun ℓ ↦ ?_
  have hc : Continuous fun g ↦ f' g * ℓ (π g v) :=
    f'.continuous.mul (ℓ.continuous.comp (continuous_apply_of_continuous_apply_prod hπ v))
  have hi : Integrable (fun g ↦ f' g * ℓ (π g v)) μ :=
    hc.integrable_of_hasCompactSupport f'.hasCompactSupport.mul_right
  have hl := (ℓ ∘L π h).apply_locallyConvexIntegratedOperatorCc π hπ μ f v
  conv_rhs => rw [← hμ.map_eq]
  rw [integral_map hμ.aemeasurable (hμ.map_eq.symm ▸ hi.aestronglyMeasurable)]
  simpa [hf', mul_apply_eq_comp] using hl

/-- **Convolution acts by composition**: if `f = f₁ ⋆ f₂` for a left-invariant measure, then
`π(f) = π(f₁) ∘ π(f₂)`. -/
theorem locallyConvexIntegratedOperatorCc_eq_comp_of_mconvolution [IsTopologicalGroup G]
    [MeasurableMul G] [μ.IsMulLeftInvariant] {f f₁ f₂ : C_c(G, 𝕜)}
    (hf : ∀ g, f g = (f₁ ⋆ₘ[μ] f₂) g) :
    locallyConvexIntegratedOperatorCc π hπ μ f = locallyConvexIntegratedOperatorCc π hπ μ f₁ ∘L
      locallyConvexIntegratedOperatorCc π hπ μ f₂ := by
  ext v
  refine ((eq_locallyConvexIntegratedOperatorCc_apply_iff π hπ μ).2 fun ℓ ↦ ?_).symm
  have hc : Continuous fun g ↦ ℓ (π g v) :=
    ℓ.continuous.comp (continuous_apply_of_continuous_apply_prod hπ v)
  have h := integral_mconvolution_smul_of_hasCompactSupport (μ := μ) (ν := μ)
    (map_continuous f₁) f₁.hasCompactSupport (map_continuous f₂) f₂.hasCompactSupport hc
  simp only [hf, ← smul_eq_mul, h, ContinuousLinearMap.comp_apply,
    ℓ.apply_locallyConvexIntegratedOperatorCc π hπ μ]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simpa [mul_apply_eq_comp] using
    congr(f₁ g • $((ℓ ∘L π g).apply_locallyConvexIntegratedOperatorCc π hπ μ f₂ v))

end Group

end ContRepresentation
