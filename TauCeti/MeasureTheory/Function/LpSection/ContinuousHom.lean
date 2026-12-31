/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.MeasureTheory.Function.LpSection.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.MeasureTheory.Function.LpSection.BundleMap
import TauCeti.Topology.VectorBundle.BundleMap.Hom
import TauCeti.Topology.VectorBundle.FiniteDimensional
import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian.OpNorm

/-!
# The action of a continuous section of `Hom(E, E')` on `Lᵖ` sections

Let `E` and `E'` be vector bundles over a compact space, over `ℝ` or `ℂ`, with continuous fibre
norms (`TauCeti.ContinuousFiberNorm`) and with `E` of finite rank; for instance continuous
Riemannian bundles, or complex bundles with continuous Hermitian metrics. A continuous section `K`
of `Hom(E, E')` is bounded in operator norm
(`TauCeti.exists_forall_opNorm_le_of_continuous_bundle`), so `s ↦ (x ↦ K x (s x))` is a bounded
operator `Lᵖ(E, μ) → Lᵖ(E', μ)` for every `1 ≤ p ≤ ∞` (`TauCeti.LpSection.clmApplyL`), of norm at
most any `C ≥ 0` with `‖K x‖ ≤ C` for all `x` (`TauCeti.LpSection.norm_clmApplyL_le`). It is the
transport along the bundle map `K` over the identity (`TauCeti.LpSection.compBundleMap`).

If `G x : E x ≃L[𝕜] E' x` is a bundle isomorphism, then
`s ↦ (x ↦ G x (s x))` is a continuous linear equivalence `Lᵖ(E, μ) ≃L Lᵖ(E', μ)`
(`TauCeti.LpSection.clmEquivL`). When `E` and `E'` are one bundle with two continuous metrics and
`G` is the identity, this says that the `Lᵖ` norms for the two metrics are equivalent
(`TauCeti.LpSection.exists_norm_clmEquivL_le_and_le`).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ENNReal

namespace TauCeti.LpSection

variable {𝕜 : Type*} [RCLike 𝕜] {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E' : M → Type*} [TopologicalSpace (TotalSpace F' E')]
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace 𝕜 (E' x)]
  [FiberBundle F' E'] [VectorBundle 𝕜 F' E'] [ContinuousFiberNorm F' E']
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure M} {K : ∀ x, E x →L[𝕜] E' x}

omit [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M] in
private theorem exists_ae_norm_le [MeasurableSpace M] (μ : Measure M)
    (hK : Continuous fun x ↦
      TotalSpace.mk' (F →L[𝕜] F') (E := fun x ↦ E x →L[𝕜] E' x) x (K x)) :
    ∃ C, ∀ᵐ x ∂μ, ‖K x‖ ≤ C :=
  let ⟨C, _, hC⟩ := exists_forall_opNorm_le_of_continuous_bundle hK
  ⟨C, .of_forall hC⟩

omit [CompactSpace M] [FiniteDimensional 𝕜 F] [ContinuousFiberNorm F E]
  [ContinuousFiberNorm F' E'] in
private theorem aestronglyMeasurableBundleMap_of_continuous_hom (μ : Measure M)
    (hK : Continuous fun x ↦
      TotalSpace.mk' (F →L[𝕜] F') (E := fun x ↦ E x →L[𝕜] E' x) x (K x)) :
    AEStronglyMeasurableBundleMap 𝕜 F F' id μ K :=
  (isContinuousBundleMap_id_of_continuous_hom hK).aestronglyMeasurableBundleMap aemeasurable_id

variable (p μ K) in
/-- The bounded operator `s ↦ (x ↦ K x (s x))` from `Lᵖ(E, μ)` to `Lᵖ(E', μ)` of a continuous
section `K` of `Hom(E, E')` over a compact base. -/
def clmApplyL (hK : Continuous fun x ↦
      TotalSpace.mk' (F →L[𝕜] F') (E := fun x ↦ E x →L[𝕜] E' x) x (K x)) :
    LpSection 𝕜 F E p μ →L[𝕜] LpSection 𝕜 F' E' p μ :=
  compBundleMap p (.id μ) K (aestronglyMeasurableBundleMap_of_continuous_hom μ hK)
    (exists_ae_norm_le μ hK)

/-- The action of `K` on an `Lᵖ` section is fibrewise, almost everywhere. -/
theorem coeFn_clmApplyL (hK : Continuous fun x ↦
      TotalSpace.mk' (F →L[𝕜] F') (E := fun x ↦ E x →L[𝕜] E' x) x (K x))
    (s : LpSection 𝕜 F E p μ) : ∀ᵐ x ∂μ, clmApplyL p μ K hK s x = K x (s x) :=
  coeFn_compBundleMap (.id μ) (aestronglyMeasurableBundleMap_of_continuous_hom μ hK)
    (exists_ae_norm_le μ hK) s

/-- If `‖K x‖ ≤ C` for almost every `x`, then `K` acts on `Lᵖ` sections with norm at most `C`. -/
theorem norm_clmApplyL_le (hK : Continuous fun x ↦
      TotalSpace.mk' (F →L[𝕜] F') (E := fun x ↦ E x →L[𝕜] E' x) x (K x))
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ᵐ x ∂μ, ‖K x‖ ≤ C) : ‖clmApplyL p μ K hK‖ ≤ C :=
  norm_compBundleMap_le (.id μ) (aestronglyMeasurableBundleMap_of_continuous_hom μ hK)
    (exists_ae_norm_le μ hK) hC₀ hC

section Equiv

variable {G : ∀ x, E x ≃L[𝕜] E' x}

omit [CompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
  [ContinuousFiberNorm F E] [ContinuousFiberNorm F' E'] in
private theorem continuous_hom_mk
    (hG : Continuous fun z : TotalSpace F E ↦ TotalSpace.mk' F' z.proj (G z.proj z.snd)) :
    Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F') (E := fun x ↦ E x →L[𝕜] E' x) x
      (G x : E x →L[𝕜] E' x) :=
  (continuous_hom_bundle_iff fun x ↦ (G x : E x →L[𝕜] E' x)).2 hG

omit [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M] in
private theorem exists_norm_symm_le
    (hG : Continuous fun z : TotalSpace F E ↦ TotalSpace.mk' F' z.proj (G z.proj z.snd)) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖((G x).symm : E' x →L[𝕜] E x)‖ ≤ C := by
  rcases isEmpty_or_nonempty M with _ | ⟨⟨x⟩⟩
  · exact ⟨0, le_rfl, fun x ↦ isEmptyElim x⟩
  · have : FiniteDimensional 𝕜 (E x) := VectorBundle.finiteDimensional 𝕜 F E x
    have : FiniteDimensional 𝕜 F' :=
      (VectorBundle.finiteDimensional_iff 𝕜 F' E' x).1 (G x).toLinearEquiv.finiteDimensional
    exact exists_forall_opNorm_le_of_continuous_bundle
      (continuous_hom_mk (G := fun x ↦ (G x).symm) (continuous_bundle_symm G hG))

omit [CompactSpace M] [ContinuousFiberNorm F E] [ContinuousFiberNorm F' E'] in
private theorem aestronglyMeasurableBundleMap_symm (μ : Measure M)
    (hG : Continuous fun z : TotalSpace F E ↦ TotalSpace.mk' F' z.proj (G z.proj z.snd)) :
    AEStronglyMeasurableBundleMap 𝕜 F' F id μ fun x ↦ ((G x).symm : E' x →L[𝕜] E x) :=
  (isContinuousBundleMap_id_of_continuous
    (continuous_bundle_symm G hG)).aestronglyMeasurableBundleMap aemeasurable_id

variable (p μ) in
/-- The bounded operator `t ↦ (x ↦ (G x)⁻¹ (t x))` from `Lᵖ(E', μ)` to `Lᵖ(E, μ)`. -/
private def clmSymmL
    (hG : Continuous fun z : TotalSpace F E ↦ TotalSpace.mk' F' z.proj (G z.proj z.snd)) :
    LpSection 𝕜 F' E' p μ →L[𝕜] LpSection 𝕜 F E p μ :=
  compBundleMap p (.id μ) (fun x ↦ ((G x).symm : E' x →L[𝕜] E x))
    (aestronglyMeasurableBundleMap_symm μ hG)
    ((exists_norm_symm_le hG).imp fun _ hC ↦ .of_forall hC.2)

private theorem coeFn_clmSymmL
    (hG : Continuous fun z : TotalSpace F E ↦ TotalSpace.mk' F' z.proj (G z.proj z.snd))
    (t : LpSection 𝕜 F' E' p μ) : ∀ᵐ x ∂μ, clmSymmL p μ hG t x = (G x).symm (t x) :=
  coeFn_compBundleMap (.id μ) (aestronglyMeasurableBundleMap_symm μ hG)
    ((exists_norm_symm_le hG).imp fun _ hC ↦ .of_forall hC.2) t

private theorem norm_clmSymmL_le
    (hG : Continuous fun z : TotalSpace F E ↦ TotalSpace.mk' F' z.proj (G z.proj z.snd))
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ x, ‖((G x).symm : E' x →L[𝕜] E x)‖ ≤ C) :
    ‖clmSymmL p μ hG‖ ≤ C :=
  norm_compBundleMap_le (.id μ) (aestronglyMeasurableBundleMap_symm μ hG)
    ((exists_norm_symm_le hG).imp fun _ hC ↦ .of_forall hC.2) hC₀ (.of_forall hC)

variable (p μ) in
/-- **Bundle isomorphisms act invertibly on `Lᵖ` sections.** The continuous linear equivalence
`s ↦ (x ↦ G x (s x))` from `Lᵖ(E, μ)` to `Lᵖ(E', μ)` of a continuous bundle isomorphism `G` between
bundles of finite rank over a compact base. Its inverse is `t ↦ (x ↦ (G x)⁻¹ (t x))`. -/
def clmEquivL
    (hG : Continuous fun z : TotalSpace F E ↦ TotalSpace.mk' F' z.proj (G z.proj z.snd)) :
    LpSection 𝕜 F E p μ ≃L[𝕜] LpSection 𝕜 F' E' p μ :=
  .ofContinuousLinearMap (clmApplyL p μ (fun x ↦ (G x : E x →L[𝕜] E' x)) (continuous_hom_mk hG))
    (clmSymmL p μ hG)
    (ContinuousLinearMap.ext fun t ↦ (ext_iff _ _).2 <| by
      filter_upwards [coeFn_clmApplyL (continuous_hom_mk hG) (clmSymmL p μ hG t),
        coeFn_clmSymmL hG t] with x h₁ h₂
      rw [ContinuousLinearMap.comp_apply, h₁, h₂, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.id_apply])
    (ContinuousLinearMap.ext fun s ↦ (ext_iff _ _).2 <| by
      filter_upwards [coeFn_clmSymmL hG (clmApplyL p μ _ (continuous_hom_mk hG) s),
        coeFn_clmApplyL (continuous_hom_mk hG) s] with x h₁ h₂
      rw [ContinuousLinearMap.comp_apply, h₁, h₂, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.id_apply])

variable (hG : Continuous fun z : TotalSpace F E ↦ TotalSpace.mk' F' z.proj (G z.proj z.snd))

/-- The image of `s` under `TauCeti.LpSection.clmEquivL` is `x ↦ G x (s x)`, almost everywhere. -/
theorem coeFn_clmEquivL (s : LpSection 𝕜 F E p μ) :
    ∀ᵐ x ∂μ, clmEquivL p μ hG s x = G x (s x) :=
  coeFn_clmApplyL (continuous_hom_mk hG) s

/-- The image of `t` under the inverse of `TauCeti.LpSection.clmEquivL` is `x ↦ (G x)⁻¹ (t x)`,
almost everywhere. -/
theorem coeFn_clmEquivL_symm (t : LpSection 𝕜 F' E' p μ) :
    ∀ᵐ x ∂μ, (clmEquivL p μ hG).symm t x = (G x).symm (t x) :=
  coeFn_clmSymmL hG t

/-- **Equivalence of the `Lᵖ` norms.** Over a compact base, a continuous bundle isomorphism between
bundles of finite rank changes `Lᵖ` norms at most by a constant factor in each direction. For one
bundle with two continuous metrics and `G` the identity, the `Lᵖ` norms of the two metrics are
equivalent. The constant depends neither on `p` nor on `μ`. -/
theorem exists_norm_clmEquivL_le_and_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure M) (s : LpSection 𝕜 F E p μ),
      C⁻¹ * ‖s‖ ≤ ‖clmEquivL p μ hG s‖ ∧ ‖clmEquivL p μ hG s‖ ≤ C * ‖s‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_opNorm_le_of_continuous_bundle (continuous_hom_mk hG)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_symm_le hG
  have hC : 0 < C₁ + C₂ + 1 := by positivity
  refine ⟨C₁ + C₂ + 1, hC, fun p _ μ s ↦ ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ hC]
    calc ‖s‖ = ‖clmSymmL p μ hG (clmEquivL p μ hG s)‖ :=
          congrArg norm ((clmEquivL p μ hG).symm_apply_apply s).symm
      _ ≤ C₂ * ‖clmEquivL p μ hG s‖ :=
          (clmSymmL p μ hG).le_of_opNorm_le (norm_clmSymmL_le hG hC₂ h₂) _
      _ ≤ (C₁ + C₂ + 1) * ‖clmEquivL p μ hG s‖ := by gcongr; linarith
  · calc ‖clmEquivL p μ hG s‖ ≤ C₁ * ‖s‖ :=
          (clmApplyL p μ _ (continuous_hom_mk hG)).le_of_opNorm_le
            (norm_clmApplyL_le (continuous_hom_mk hG) hC₁ (.of_forall h₁)) s
      _ ≤ (C₁ + C₂ + 1) * ‖s‖ := by gcongr; linarith

end Equiv

end TauCeti.LpSection
