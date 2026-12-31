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

end TauCeti.LpSection
