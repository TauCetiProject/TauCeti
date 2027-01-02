/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex.Link
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic

/-!
# Original-face links in barycentric subdivision

Strict subfaces give the boundary of the original simplex. Strict cofaces give
its original link by difference, with inverse union with the original face.
The vertex-link formula is an exact native image equality on face posets.
Proof development aided by Muse Spark and Codex.
-/

public section

open Finset

namespace TauCeti.PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] {K : _root_.PreAbstractSimplicialComplex ι}

/-- Proper original subfaces identify with the actual simplex-boundary face poset. -/
noncomputable def strictSubfaceIso (σ : SetLike.Face K) :
    {τ : SetLike.Face K // τ < σ} ≃o
      SetLike.Face (_root_.PreAbstractSimplicialComplex.simplexBoundary σ.val) where
  toFun τ := ⟨τ.val.val, _root_.PreAbstractSimplicialComplex.mem_simplexBoundary.mpr
    ⟨(K.isRelLowerSet_faces τ.val.property).1, SetLike.face_lt_iff.mp τ.property⟩⟩
  invFun τ := ⟨⟨τ.val, (K.isRelLowerSet_faces σ.property).2
    (_root_.PreAbstractSimplicialComplex.mem_simplexBoundary.mp τ.property).2.subset
    (_root_.PreAbstractSimplicialComplex.mem_simplexBoundary.mp τ.property).1⟩,
    SetLike.face_lt_iff.mpr
      (_root_.PreAbstractSimplicialComplex.mem_simplexBoundary.mp τ.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro a b; rfl

/-- Difference with the original face sends a strict coface into its native link. -/
noncomputable def cofaceDifference (σ : SetLike.Face K)
    (τ : {τ : SetLike.Face K // σ < τ}) :
    SetLike.Face (_root_.PreAbstractSimplicialComplex.link K σ.val) := by
  have hproper := SetLike.face_lt_iff.mp τ.property
  have hn : (τ.val.val \ σ.val).Nonempty := by
    obtain ⟨v, hv, hvσ⟩ := Finset.exists_of_ssubset hproper
    exact ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvσ⟩⟩
  exact ⟨τ.val.val \ σ.val, _root_.PreAbstractSimplicialComplex.mem_link_nonempty.mpr
    ⟨hn, Finset.sdiff_disjoint, by
      rw [Finset.sdiff_union_of_subset hproper.subset]
      exact τ.val.property⟩⟩

/-- Union with the original face sends a native link face to a strict coface. -/
noncomputable def linkUnionFace (σ : SetLike.Face K)
    (η : SetLike.Face (_root_.PreAbstractSimplicialComplex.link K σ.val)) :
    {τ : SetLike.Face K // σ < τ} := by
  obtain ⟨hn, hd, hface⟩ := _root_.PreAbstractSimplicialComplex.mem_link_nonempty.mp η.property
  refine ⟨⟨σ.val ∪ η.val, by simpa only [Finset.union_comm] using hface⟩, ?_⟩
  apply SetLike.face_lt_iff.mpr
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
  intro h
  obtain ⟨v, hv⟩ := hn
  have hvσ : v ∈ σ.val := by
    rw [h]
    exact Finset.mem_union_right _ hv
  exact Finset.disjoint_left.mp hd hv hvσ

/-- Strict cofaces identify with original link faces, by difference and union. -/
noncomputable def strictCofaceIso (σ : SetLike.Face K) :
    {τ : SetLike.Face K // σ < τ} ≃o
      SetLike.Face (_root_.PreAbstractSimplicialComplex.link K σ.val) where
  toFun := cofaceDifference σ
  invFun := linkUnionFace σ
  left_inv τ := by
    apply Subtype.ext
    apply Subtype.ext
    change σ.val ∪ (τ.val.val \ σ.val) = τ.val.val
    rw [Finset.union_comm, Finset.sdiff_union_of_subset
      (SetLike.face_lt_iff.mp τ.property).subset]
  right_inv η := by
    apply Subtype.ext
    change (σ.val ∪ η.val) \ σ.val = η.val
    rw [Finset.union_sdiff_left]
    exact Finset.sdiff_eq_self_of_disjoint
      (_root_.PreAbstractSimplicialComplex.mem_link_nonempty.mp η.property).2.1
  map_rel_iff' := by
    intro a b
    change a.val.val \ σ.val ⊆ b.val.val \ σ.val ↔ a.val.val ⊆ b.val.val
    constructor
    · intro h v hv
      by_cases hvσ : v ∈ σ.val
      · exact (SetLike.face_lt_iff.mp b.property).subset hvσ
      · exact (Finset.mem_sdiff.mp (h (Finset.mem_sdiff.mpr ⟨hv, hvσ⟩))).1
    · intro h v hv
      obtain ⟨hva, hvσ⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_sdiff.mpr ⟨h hva, hvσ⟩

/-- The actual original-face map for the boundary/link join in barycentric subdivision. -/
noncomputable def barycentricLinkVertex (σ : SetLike.Face K) :
    SetLike.Face (_root_.PreAbstractSimplicialComplex.simplexBoundary σ.val) ⊕
      SetLike.Face (_root_.PreAbstractSimplicialComplex.link K σ.val) → SetLike.Face K :=
  AbstractSimplicialComplex.intervalVertex σ ∘
    Sum.map (strictSubfaceIso σ).symm (strictCofaceIso σ).symm

/-- A boundary-face vertex maps to that original subface. -/
theorem barycentricLinkVertex_inl (σ : SetLike.Face K)
    (τ : SetLike.Face (_root_.PreAbstractSimplicialComplex.simplexBoundary σ.val)) :
    (barycentricLinkVertex σ (Sum.inl τ)).val = τ.val := by
  simp only [barycentricLinkVertex, Function.comp_apply, Sum.map_inl,
    AbstractSimplicialComplex.intervalVertex_inl]
  rfl

/-- An original-link vertex maps to its union with the original face. -/
theorem barycentricLinkVertex_inr (σ : SetLike.Face K)
    (η : SetLike.Face (_root_.PreAbstractSimplicialComplex.link K σ.val)) :
    (barycentricLinkVertex σ (Sum.inr η)).val = σ.val ∪ η.val := by
  simp only [barycentricLinkVertex, Function.comp_apply, Sum.map_inr,
    AbstractSimplicialComplex.intervalVertex_inr]
  rfl

/-- The actual boundary/link face map is globally injective, including cross-tag pairs. -/
theorem barycentricLinkVertex_injective (σ : SetLike.Face K) :
    Function.Injective (barycentricLinkVertex σ) := by
  apply (AbstractSimplicialComplex.intervalVertex_injective σ).comp
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl ((strictSubfaceIso σ).symm.injective (Sum.inl.inj h))
  · simp at h
  · simp at h
  · exact congrArg Sum.inr ((strictCofaceIso σ).symm.injective (Sum.inr.inj h))

/-- The barycentric original-face vertex link is exactly the mapped boundary/link join. -/
theorem barycentric_vertexLink (σ : SetLike.Face K) :
    _root_.PreAbstractSimplicialComplex.link
      (barycentricSubdivision K).toPreAbstractSimplicialComplex {σ} =
      (_root_.PreAbstractSimplicialComplex.join
        (barycentricSubdivision
          (_root_.PreAbstractSimplicialComplex.simplexBoundary
            σ.val)).toPreAbstractSimplicialComplex
        (barycentricSubdivision
          (_root_.PreAbstractSimplicialComplex.link K σ.val)).toPreAbstractSimplicialComplex).map
        (barycentricLinkVertex σ) := by
  classical
  rw [barycentricSubdivision_eq_orderComplex]
  symm
  change (_root_.PreAbstractSimplicialComplex.join
    (AbstractSimplicialComplex.orderComplex
      (SetLike.Face (_root_.PreAbstractSimplicialComplex.simplexBoundary
        σ.val))).toPreAbstractSimplicialComplex
    (AbstractSimplicialComplex.orderComplex
      (SetLike.Face
        (_root_.PreAbstractSimplicialComplex.link K σ.val))).toPreAbstractSimplicialComplex).map
      (AbstractSimplicialComplex.intervalVertex σ ∘
        Sum.map (strictSubfaceIso σ).symm (strictCofaceIso σ).symm) = _
  rw [← _root_.PreAbstractSimplicialComplex.map_map,
    _root_.PreAbstractSimplicialComplex.map_join,
    (strictSubfaceIso σ).symm.map_orderComplex, (strictCofaceIso σ).symm.map_orderComplex,
    AbstractSimplicialComplex.map_join_intervals_eq_link]

end TauCeti.PreAbstractSimplicialComplex
