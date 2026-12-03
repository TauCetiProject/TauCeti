/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.Basic

/-!
# Extending operators on smooth sections to the little Hölder spaces

Let `V → M` and `V' → M` be smooth real vector bundles over a smooth manifold without boundary,
with finite bundle atlases `A` and `A'`, and let `T : Γ(V) → Γ(V')` be a linear map between their
smooth sections, such as a differential or pseudodifferential operator. The little Hölder space
`h^{k,α}(V)` (`TauCeti.HolderSection.littleHolder`) is the closure of the smooth sections in the
Hölder space `C^{k,α}(V)`, so `T` has at most one continuous extension
`h^{k,α}(V) → h^{k',α'}(V')`. It has one exactly when it satisfies an a priori estimate

`‖T s‖_{C^{k',α'}} ≤ C ‖s‖_{C^{k,α}}`

on smooth sections. Given the estimate, this file constructs the extension
(`TauCeti.HolderSection.littleHolderExtension`): it agrees with `T` on smooth sections
(`TauCeti.HolderSection.littleHolderExtension_ofContMDiffSection`), and it is the only continuous
operator doing so (`TauCeti.HolderSection.littleHolderExtension_eq`).

The extension is that of Mathlib's `ContinuousLinearMap.extend`, along the inclusion of the smooth
elements of `C^{k,α}(V)` (`TauCeti.HolderSection.smoothSections`) in `h^{k,α}(V)`: by the estimate,
`T` is continuous on the smooth elements, which are dense in `h^{k,α}(V)`. The subspaces of
`C^{k,α}(V)` carry the uniform additive group structure of `C^{k,α}(V)`
(`TauCeti.HolderSection.instIsUniformAddGroup`, `TauCeti.HolderSection.instContinuousAdd`), which
instance search does not find through their norms.

This is how bounded operators on the Hölder scale restrict to the little Hölder spaces using only
their action on smooth sections: the little Hölder spaces are the completions of the smooth
sections in the Hölder norms.

## Main definitions

* `TauCeti.HolderSection.littleHolderExtension`: the continuous extension of `T` to
  `h^{k,α}(V) → h^{k',α'}(V')`, for `T` satisfying an a priori estimate.

## Main results

* `TauCeti.HolderSection.littleHolderExtension_ofContMDiffSection`: it agrees with `T` on smooth
  sections.
* `TauCeti.HolderSection.littleHolderExtension_eq`: uniqueness.

## References

* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser
  (1995), Chapter 0, for little Hölder spaces as closures of smooth functions.
-/

public section

noncomputable section

open Bundle
open scoped NNReal Manifold ContDiff

universe u

namespace TauCeti

namespace HolderSection

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] {V' : M → Type*}
  [TopologicalSpace (TotalSpace F' V')] [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)]
  [∀ x, TopologicalSpace (V' x)] [FiberBundle F' V'] [VectorBundle ℝ F' V']
  [ContMDiffVectorBundle ∞ F' V' 𝓘(ℝ, E)]
  (A : FiniteBundleAtlas E M F V) (A' : FiniteBundleAtlas E M F' V') {k k' : ℕ} {α α' : ℝ≥0}

omit [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- A subspace of `C^{k,α}(V)`, such as the little Hölder space, is a uniform additive group. -/
instance instIsUniformAddGroup (p : Submodule ℝ (HolderSection A k α)) : IsUniformAddGroup p :=
  p.toAddSubgroup.isUniformAddGroup

omit [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- Addition is continuous on a subspace of `C^{k,α}(V)`. -/
instance instContinuousAdd (p : Submodule ℝ (HolderSection A k α)) : ContinuousAdd p :=
  ⟨(continuous_add.comp (continuous_subtypeVal.prodMap continuous_subtypeVal)).subtype_mk _⟩

/-- The smooth section underlying a smooth element of `C^{k,α}(V)`. -/
private def smoothSection : smoothSections A k α →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ where
  toFun w := ⟨toSection (w : HolderSection A k α), mem_smoothSections_iff.1 w.property⟩
  map_add' w w' := ContMDiffSection.ext fun x ↦ by simp
  map_smul' c w := ContMDiffSection.ext fun x ↦ by simp

private theorem ofContMDiffSection_smoothSection (hα : α ≤ 1) (w : smoothSections A k α) :
    ofContMDiffSection A (by simp) hα (smoothSection A w) = (w : HolderSection A k α) :=
  ext <| by rw [toSection_ofContMDiffSection]; rfl

/-- The inclusion of the smooth elements of `C^{k,α}(V)` in the little Hölder space. -/
private def smoothSectionsInclusion : smoothSections A k α →L[ℝ] littleHolder A k α :=
  ⟨Submodule.inclusion smoothSections_le_littleHolder,
    continuous_induced_rng.2 continuous_subtypeVal⟩

omit [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem denseRange_smoothSectionsInclusion :
    DenseRange (smoothSectionsInclusion A (k := k) (α := α)) := by
  refine Subtype.dense_iff.2 ((coe_littleHolder (A := A) (k := k) (α := α)).le.trans
    (closure_mono fun y hy ↦ ?_))
  exact ⟨smoothSectionsInclusion A ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩

omit [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem isUniformInducing_smoothSectionsInclusion :
    IsUniformInducing (smoothSectionsInclusion A (k := k) (α := α)) :=
  (isUniformEmbedding_set_inclusion (α := HolderSection A k α)
    smoothSections_le_littleHolder).isUniformInducing

/-- The operator `T`, read on the smooth elements of `C^{k,α}(V)` with values in
`h^{k',α'}(V')`. -/
private def smoothSectionsLinearMap (hα' : α' ≤ 1)
    (T : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', V'⟯) :
    smoothSections A k α →ₗ[ℝ] littleHolder A' k' α' :=
  ((ofContMDiffSection A' (by simp) hα').codRestrict _
    (ofContMDiffSection_mem_littleHolder hα')) ∘ₗ T ∘ₗ smoothSection A

/-- The operator `T`, read on the smooth elements of `C^{k,α}(V)` with values in `h^{k',α'}(V')`,
is continuous when it satisfies an a priori estimate. -/
private def smoothSectionsMap (hα : α ≤ 1) (hα' : α' ≤ 1)
    (T : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', V'⟯)
    (hT : ∃ C, ∀ s, ‖ofContMDiffSection A' (k := k') (by simp) hα' (T s)‖ ≤
      C * ‖ofContMDiffSection A (k := k) (by simp) hα s‖) :
    smoothSections A k α →L[ℝ] littleHolder A' k' α' where
  toLinearMap := smoothSectionsLinearMap A A' hα' T
  cont := by
    -- Continuity at `0`, from the estimate in the norms of the ambient Hölder spaces.
    obtain ⟨C, hC⟩ := hT
    refine continuous_of_continuousAt_zero (smoothSectionsLinearMap A A' (k := k) hα' T) ?_
    rw [ContinuousAt, map_zero]
    refine tendsto_subtype_rng.2 (squeeze_zero_norm
      (a := fun w : smoothSections A k α ↦ C * ‖(w : HolderSection A k α)‖) (fun w ↦ ?_) ?_)
    · exact (hC (smoothSection A w)).trans_eq (by rw [ofContMDiffSection_smoothSection])
    · simpa using (continuous_subtypeVal.norm.const_mul C).tendsto (0 : smoothSections A k α)

/-- **The extension of an operator on smooth sections to the little Hölder spaces.** A linear map
`T` between the smooth sections of `V` and `V'` satisfying an a priori estimate
`‖T s‖_{C^{k',α'}} ≤ C ‖s‖_{C^{k,α}}` extends by continuity from the smooth sections, which are
dense in `h^{k,α}(V)`, to a continuous linear map `h^{k,α}(V) → h^{k',α'}(V')`
(`TauCeti.HolderSection.littleHolderExtension_ofContMDiffSection`). -/
def littleHolderExtension (k k' : ℕ) (hα : α ≤ 1) (hα' : α' ≤ 1)
    (T : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', V'⟯)
    (hT : ∃ C, ∀ s, ‖ofContMDiffSection A' (k := k') (by simp) hα' (T s)‖ ≤
      C * ‖ofContMDiffSection A (k := k) (by simp) hα s‖) :
    littleHolder A k α →L[ℝ] littleHolder A' k' α' :=
  -- The types are given explicitly: unification alone does not find the additive group
  -- structures of these subspaces of subspaces.
  ContinuousLinearMap.extend (E := smoothSections A k α) (F := littleHolder A' k' α')
    (Eₗ := littleHolder A k α) (smoothSectionsMap A A' hα hα' T hT) (smoothSectionsInclusion A)

variable {T : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', V'⟯}

/-- **The extension agrees with the operator on smooth sections.** -/
theorem littleHolderExtension_ofContMDiffSection (hα : α ≤ 1) (hα' : α' ≤ 1)
    (hT : ∃ C, ∀ s, ‖ofContMDiffSection A' (k := k') (by simp) hα' (T s)‖ ≤
      C * ‖ofContMDiffSection A (k := k) (by simp) hα s‖) (s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    (littleHolderExtension A A' k k' hα hα' T hT ⟨_, ofContMDiffSection_mem_littleHolder hα s⟩ :
        HolderSection A' k' α') = ofContMDiffSection A' (by simp) hα' (T s) := by
  have hs : ofContMDiffSection A (k := k) (by simp) hα s ∈ smoothSections A k α :=
    (range_ofContMDiffSection hα).le ⟨s, rfl⟩
  have h := ContinuousLinearMap.extend_eq (E := smoothSections A k α)
    (F := littleHolder A' k' α') (Eₗ := littleHolder A k α) (smoothSectionsMap A A' hα hα' T hT)
    (denseRange_smoothSectionsInclusion A) (isUniformInducing_smoothSectionsInclusion A) ⟨_, hs⟩
  refine (congrArg Subtype.val h).trans ?_
  have hss : smoothSection A ⟨_, hs⟩ = s :=
    ContMDiffSection.ext fun x ↦ by simp [smoothSection]
  simp [smoothSectionsMap, smoothSectionsLinearMap, hss]

/-- **Uniqueness of the extension.** A continuous operator `h^{k,α}(V) → h^{k',α'}(V')` agreeing
with `T` on smooth sections is the extension of `T`. -/
theorem littleHolderExtension_eq (hα : α ≤ 1) (hα' : α' ≤ 1)
    (hT : ∃ C, ∀ s, ‖ofContMDiffSection A' (k := k') (by simp) hα' (T s)‖ ≤
      C * ‖ofContMDiffSection A (k := k) (by simp) hα s‖)
    (L : littleHolder A k α →L[ℝ] littleHolder A' k' α')
    (hL : ∀ s, (L ⟨_, ofContMDiffSection_mem_littleHolder hα s⟩ : HolderSection A' k' α') =
      ofContMDiffSection A' (by simp) hα' (T s)) :
    littleHolderExtension A A' k k' hα hα' T hT = L := by
  refine ContinuousLinearMap.extend_unique (E := smoothSections A k α)
    (F := littleHolder A' k' α') (Eₗ := littleHolder A k α) _ (denseRange_smoothSectionsInclusion A)
    (isUniformInducing_smoothSectionsInclusion A) L (ContinuousLinearMap.ext fun w ↦ ?_)
  have hw := hL (smoothSection A w)
  have he : (⟨_, ofContMDiffSection_mem_littleHolder hα (smoothSection A w)⟩ :
      littleHolder A k α) = smoothSectionsInclusion A w :=
    Subtype.ext (ofContMDiffSection_smoothSection A hα w)
  rw [he] at hw
  exact Subtype.ext hw

end HolderSection

end TauCeti
