/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.MeasureTheory.Function.LpSection.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.MeasureTheory.Function.LpSection.BundleMap
import TauCeti.Topology.VectorBundle.BundleMap.Hom
import TauCeti.Topology.VectorBundle.Riemannian.OpNorm

/-!
# The action of a continuous section of `Hom(E, E')` on `Lᵖ` sections

Let `E` and `E'` be continuous Riemannian vector bundles over a compact space, with `E` of finite
rank. A continuous section `K` of `Hom(E, E')` is bounded in operator norm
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

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M]
  [OpensMeasurableSpace M] [SecondCountableTopology M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : M → Type*} [TopologicalSpace (TotalSpace F' E')]
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [FiberBundle F' E'] [VectorBundle ℝ F' E'] [IsContinuousRiemannianBundle F' E']
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure M} {K : ∀ x, E x →L[ℝ] E' x}

omit [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M] in
private theorem exists_ae_norm_le [MeasurableSpace M] (μ : Measure M)
    (hK : Continuous fun x ↦
      TotalSpace.mk' (F →L[ℝ] F') (E := fun x ↦ E x →L[ℝ] E' x) x (K x)) :
    ∃ C, ∀ᵐ x ∂μ, ‖K x‖ ≤ C :=
  let ⟨C, _, hC⟩ := exists_forall_opNorm_le_of_continuous_bundle hK
  ⟨C, .of_forall hC⟩

variable (p μ K) in
/-- The bounded operator `s ↦ (x ↦ K x (s x))` from `Lᵖ(E, μ)` to `Lᵖ(E', μ)` of a continuous
section `K` of `Hom(E, E')` over a compact base. -/
def clmApplyL (hK : Continuous fun x ↦
      TotalSpace.mk' (F →L[ℝ] F') (E := fun x ↦ E x →L[ℝ] E' x) x (K x)) :
    LpSection ℝ F E p μ →L[ℝ] LpSection ℝ F' E' p μ :=
  compBundleMap p (.id μ) K (isContinuousBundleMap_id_of_continuous_hom hK) (exists_ae_norm_le μ hK)

/-- The action of `K` on an `Lᵖ` section is fibrewise, almost everywhere. -/
theorem coeFn_clmApplyL (hK : Continuous fun x ↦
      TotalSpace.mk' (F →L[ℝ] F') (E := fun x ↦ E x →L[ℝ] E' x) x (K x))
    (s : LpSection ℝ F E p μ) : ∀ᵐ x ∂μ, clmApplyL p μ K hK s x = K x (s x) :=
  coeFn_compBundleMap (.id μ) (isContinuousBundleMap_id_of_continuous_hom hK)
    (exists_ae_norm_le μ hK) s

/-- If `‖K x‖ ≤ C` for almost every `x`, then `K` acts on `Lᵖ` sections with norm at most `C`. -/
theorem norm_clmApplyL_le (hK : Continuous fun x ↦
      TotalSpace.mk' (F →L[ℝ] F') (E := fun x ↦ E x →L[ℝ] E' x) x (K x))
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ᵐ x ∂μ, ‖K x‖ ≤ C) : ‖clmApplyL p μ K hK‖ ≤ C :=
  norm_compBundleMap_le (.id μ) (isContinuousBundleMap_id_of_continuous_hom hK)
    (exists_ae_norm_le μ hK) hC₀ hC

end TauCeti.LpSection
