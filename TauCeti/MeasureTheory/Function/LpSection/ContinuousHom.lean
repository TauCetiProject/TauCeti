/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.MeasureTheory.Function.LpSection.Basic
public import TauCeti.MeasureTheory.Function.LpSection.BundleMap
public import TauCeti.Topology.VectorBundle.BundleMap.Hom
public import TauCeti.Topology.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Topology.VectorBundle.FiniteDimensional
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
(`TauCeti.LpSection.clmEquivL`). It is the case of a continuous bundle map over a compact base of
`TauCeti.LpSection.compBundleMapEquivL`. When `E` and `E'` are one bundle with two continuous
metrics and `G` is the identity, this says that the `Lᵖ` norms for the two metrics are equivalent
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

omit [Fact (1 ≤ p)] in
/-- A continuous section `K` of `Hom(E, E')` over a compact base carries sections with
`p`-integrable fibre norm to sections with `p`-integrable fibre norm. -/
theorem memLp_norm_clm_apply (hK : Continuous fun x ↦
      TotalSpace.mk' (F →L[𝕜] F') (E := fun x ↦ E x →L[𝕜] E' x) x (K x))
    {s : ∀ x, E x} (hs : AEStronglyMeasurableSection 𝕜 F μ s) (hsp : MemLp (fun x ↦ ‖s x‖) p μ) :
    MemLp (fun x ↦ ‖K x (s x)‖) p μ :=
  memLp_norm_comp_bundleMap (aestronglyMeasurableBundleMap_of_continuous_hom μ hK) (.id μ)
    (exists_ae_norm_le μ hK).choose_spec hs hsp

/-- `TauCeti.LpSection.clmApplyL` sends the class of a section `s` to the class of
`x ↦ K x (s x)`. -/
@[simp]
theorem clmApplyL_mk (hK : Continuous fun x ↦
      TotalSpace.mk' (F →L[𝕜] F') (E := fun x ↦ E x →L[𝕜] E' x) x (K x))
    {s : ∀ x, E x} (hs : AEStronglyMeasurableSection 𝕜 F μ s) (hsp : MemLp (fun x ↦ ‖s x‖) p μ) :
    clmApplyL p μ K hK (mk s hs hsp) = mk (fun x ↦ K x (s x))
      (hs.comp_bundleMap ((isContinuousBundleMap_id_of_continuous_hom
        hK).aestronglyMeasurableBundleMap aemeasurable_id) (.id μ))
      (memLp_norm_clm_apply hK hs hsp) :=
  compBundleMap_mk (.id μ) _ _ hs hsp

/-- If `‖K x‖ ≤ C` for almost every `x`, then `K` acts on `Lᵖ` sections with norm at most `C`. -/
theorem norm_clmApplyL_le (hK : Continuous fun x ↦
      TotalSpace.mk' (F →L[𝕜] F') (E := fun x ↦ E x →L[𝕜] E' x) x (K x))
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ᵐ x ∂μ, ‖K x‖ ≤ C) : ‖clmApplyL p μ K hK‖ ≤ C :=
  norm_compBundleMap_le (.id μ) (aestronglyMeasurableBundleMap_of_continuous_hom μ hK)
    (exists_ae_norm_le μ hK) hC₀ hC

section Equiv

variable {G : ∀ x, E x ≃L[𝕜] E' x}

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
      ((continuous_hom_bundle_iff fun x ↦ ((G x).symm : E' x →L[𝕜] E x)).2
        (continuous_bundle_symm G hG))

omit [Fact (1 ≤ p)] in
/-- The inverses of a continuous bundle isomorphism over a compact base carry sections with
`p`-integrable fibre norm to sections with `p`-integrable fibre norm. -/
theorem memLp_norm_continuousLinearEquiv_symm_apply
    (hG : Continuous fun z : TotalSpace F E ↦ TotalSpace.mk' F' z.proj (G z.proj z.snd))
    {t : ∀ x, E' x} (ht : AEStronglyMeasurableSection 𝕜 F' μ t)
    (htp : MemLp (fun x ↦ ‖t x‖) p μ) : MemLp (fun x ↦ ‖(G x).symm (t x)‖) p μ :=
  memLp_norm_comp_bundleMap ((isContinuousBundleMap_id_of_continuous
    (A := fun x ↦ ((G x).symm : E' x →L[𝕜] E x))
    (continuous_bundle_symm G hG)).aestronglyMeasurableBundleMap aemeasurable_id) (.id μ)
    (.of_forall (exists_norm_symm_le hG).choose_spec.2) ht htp

variable (p μ) in
/-- **Bundle isomorphisms act invertibly on `Lᵖ` sections.** The continuous linear equivalence
`s ↦ (x ↦ G x (s x))` from `Lᵖ(E, μ)` to `Lᵖ(E', μ)` of a continuous bundle isomorphism `G` between
bundles of finite rank over a compact base. Its inverse is `t ↦ (x ↦ (G x)⁻¹ (t x))`. It is the case
of a continuous `G` of `TauCeti.LpSection.compBundleMapEquivL`, which asks only that `G` and its
inverse be a.e.-strongly measurable and essentially bounded. -/
def clmEquivL
    (hG : Continuous fun z : TotalSpace F E ↦ TotalSpace.mk' F' z.proj (G z.proj z.snd)) :
    LpSection 𝕜 F E p μ ≃L[𝕜] LpSection 𝕜 F' E' p μ :=
  compBundleMapEquivL p (.id μ) (.id μ) (fun x ↦ (G x : E x →L[𝕜] E' x))
    (fun x ↦ ((G x).symm : E' x →L[𝕜] E x))
    ((isContinuousBundleMap_id_of_continuous hG).aestronglyMeasurableBundleMap aemeasurable_id)
    ((isContinuousBundleMap_id_of_continuous
      (continuous_bundle_symm G hG)).aestronglyMeasurableBundleMap aemeasurable_id)
    (exists_ae_norm_le μ ((continuous_hom_bundle_iff fun x ↦ (G x : E x →L[𝕜] E' x)).2 hG))
    ((exists_norm_symm_le hG).imp fun _ hC ↦ .of_forall hC.2)
    (fun s x ↦ (G x).symm_apply_apply (s x)) (fun t x ↦ (G x).apply_symm_apply (t x))

variable (hG : Continuous fun z : TotalSpace F E ↦ TotalSpace.mk' F' z.proj (G z.proj z.snd))

/-- As a bounded operator, `TauCeti.LpSection.clmEquivL` is the action
`TauCeti.LpSection.clmApplyL` of `G`, a continuous section of `Hom(E, E')`. -/
theorem clmEquivL_toContinuousLinearMap :
    (clmEquivL p μ hG : LpSection 𝕜 F E p μ →L[𝕜] LpSection 𝕜 F' E' p μ) =
      clmApplyL p μ (fun x ↦ (G x : E x →L[𝕜] E' x))
        ((continuous_hom_bundle_iff fun x ↦ (G x : E x →L[𝕜] E' x)).2 hG) :=
  DFunLike.coe_injective (coe_compBundleMapEquivL ..)

/-- The image of `s` under `TauCeti.LpSection.clmEquivL` is `x ↦ G x (s x)`, almost everywhere. -/
theorem coeFn_clmEquivL (s : LpSection 𝕜 F E p μ) :
    ∀ᵐ x ∂μ, clmEquivL p μ hG s x = G x (s x) :=
  coeFn_compBundleMapEquivL _ _ _ _ _ _ _ _ s

/-- The image of `t` under the inverse of `TauCeti.LpSection.clmEquivL` is `x ↦ (G x)⁻¹ (t x)`,
almost everywhere. -/
theorem coeFn_clmEquivL_symm (t : LpSection 𝕜 F' E' p μ) :
    ∀ᵐ x ∂μ, (clmEquivL p μ hG).symm t x = (G x).symm (t x) :=
  coeFn_compBundleMapEquivL_symm _ _ _ _ _ _ _ _ t

/-- `TauCeti.LpSection.clmEquivL` sends the class of a section `s` to the class of
`x ↦ G x (s x)`. -/
@[simp]
theorem clmEquivL_mk {s : ∀ x, E x} (hs : AEStronglyMeasurableSection 𝕜 F μ s)
    (hsp : MemLp (fun x ↦ ‖s x‖) p μ) :
    clmEquivL p μ hG (mk s hs hsp) =
      mk (fun x ↦ G x (s x))
        (hs.comp_bundleMap ((isContinuousBundleMap_id_of_continuous
          (A := fun x ↦ (G x : E x →L[𝕜] E' x)) hG).aestronglyMeasurableBundleMap
          aemeasurable_id) (.id μ))
        (memLp_norm_clm_apply
          ((continuous_hom_bundle_iff fun x ↦ (G x : E x →L[𝕜] E' x)).2 hG) hs hsp) :=
  (congrFun (coe_compBundleMapEquivL ..) _).trans <| compBundleMap_mk (.id μ) _ _ hs hsp

/-- The inverse of `TauCeti.LpSection.clmEquivL` sends the class of a section `t` to the class of
`x ↦ (G x)⁻¹ (t x)`. -/
@[simp]
theorem clmEquivL_symm_mk {t : ∀ x, E' x} (ht : AEStronglyMeasurableSection 𝕜 F' μ t)
    (htp : MemLp (fun x ↦ ‖t x‖) p μ) :
    (clmEquivL p μ hG).symm (mk t ht htp) =
      mk (fun x ↦ (G x).symm (t x))
        (ht.comp_bundleMap ((isContinuousBundleMap_id_of_continuous
          (A := fun x ↦ ((G x).symm : E' x →L[𝕜] E x))
          (continuous_bundle_symm G hG)).aestronglyMeasurableBundleMap aemeasurable_id) (.id μ))
        (memLp_norm_continuousLinearEquiv_symm_apply hG ht htp) :=
  (congrFun (coe_compBundleMapEquivL_symm ..) _).trans <| compBundleMap_mk (.id μ) _ _ ht htp

/-- **Equivalence of the `Lᵖ` norms.** Over a compact base, a continuous bundle isomorphism between
bundles of finite rank changes `Lᵖ` norms at most by a constant factor in each direction. For one
bundle with two continuous metrics and `G` the identity, the `Lᵖ` norms of the two metrics are
equivalent. The constant depends neither on `p` nor on `μ`. -/
theorem exists_norm_clmEquivL_le_and_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure M) (s : LpSection 𝕜 F E p μ),
      C⁻¹ * ‖s‖ ≤ ‖clmEquivL p μ hG s‖ ∧ ‖clmEquivL p μ hG s‖ ≤ C * ‖s‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_opNorm_le_of_continuous_bundle
    ((continuous_hom_bundle_iff fun x ↦ (G x : E x →L[𝕜] E' x)).2 hG)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_symm_le hG
  have hC : 0 < C₁ + C₂ + 1 := by positivity
  refine ⟨C₁ + C₂ + 1, hC, fun p _ μ s ↦ ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ hC]
    calc ‖s‖ ≤ C₂ * ‖clmEquivL p μ hG s‖ :=
          norm_le_mul_norm_compBundleMapEquivL_apply _ _ _ _ _ _ _ _ hC₂ (.of_forall h₂) s
      _ ≤ (C₁ + C₂ + 1) * ‖clmEquivL p μ hG s‖ := by gcongr; linarith
  · calc ‖clmEquivL p μ hG s‖ ≤ C₁ * ‖s‖ :=
          norm_compBundleMapEquivL_apply_le _ _ _ _ _ _ _ _ hC₁ (.of_forall h₁) s
      _ ≤ (C₁ + C₂ + 1) * ‖s‖ := by gcongr; linarith

end Equiv

end TauCeti.LpSection
