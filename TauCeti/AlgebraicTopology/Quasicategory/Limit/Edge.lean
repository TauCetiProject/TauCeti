/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.IteratedSlice

/-!
# Limits and colimits of diagrams on a vertex

Let `p : K ⟶ C` be a diagram in a simplicial set. A cocone `c` under `p` has, for every vertex `k`
of `K`, an edge `SSet.coslice.edge c k` from `p k` to the cone point of `c`, and a cone over `p` has
an edge `SSet.slice.edge c k` from its cone point to `p k`. If `C` is a quasicategory and `K` is the
point, a cocone is a colimit cocone exactly when its edge is an equivalence
(`SSet.coslice.isColimit_iff_isEquivalence_edge`), and dually for cones
(`SSet.slice.isLimit_iff_isEquivalence_edge`): an object `f : x ⟶ y` of the coslice `C_{x/}` is
initial exactly when `f` is an equivalence. Under the identification of iterated coslices
(`SSet.coslice.iteratedIso`), this says that an edge `f : x ⟶ y` is an equivalence exactly when the
restriction of cocones `C_{f/} ⟶ C_{x/}` is a trivial fibration
(`SSet.Edge.isEquivalence_iff_rlp_coslice_map`, in
`TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian`). In particular the identity vertex
of `C_{x/}` is initial (`SSet.coslice.isInitialVertex_idVertex`). If the edges of a cone over a
diagram in a quasicategory at the two ends of an edge of the diagram are equivalences, then the
diagram sends that edge to an equivalence (`SSet.slice.isEquivalence_map_of_isEquivalence_edge`).

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.4.3 and Section 1.2.12.
* J. Lurie, *Kerodon*, Section 4.6.7.
-/

public section

universe u

open CategoryTheory MorphismProperty Opposite Simplicial

namespace SSet

variable {K L C : SSet.{u}}

namespace coslice

variable {p : K ⟶ C}

/-- A cocone `c` under a diagram `p : Δ[0] ⟶ C` on a vertex of a quasicategory is a colimit cocone
exactly when the edge from the vertex to the cone point of `c` is an equivalence. -/
theorem isColimit_iff_isEquivalence_edge [Quasicategory C] {p : Δ[0] ⟶ C} (c : (coslice p) _⦋0⦌)
    (k : Δ[0] _⦋0⦌) : IsColimit p c ↔ (edge c k).IsEquivalence := by
  have hk : (const k : Δ[0] ⟶ Δ[0]) = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  -- The coslice of `C_{p/}` under `c` is the coslice of `C` under the edge of `c`.
  have he : (join.stdSimplexIso 0 0).inv ≫ (homEquiv (yonedaEquiv.symm c)).val ≫ 𝟙 C =
      yonedaEquiv.symm (edge c k).edge := by
    rw [edge_edge, Equiv.symm_apply_apply, hk, join.map_id, Category.id_comp, Category.comp_id,
      objEquiv_apply]
  have h₀ : join.inl Δ[0] Δ[0] ≫ (homEquiv (yonedaEquiv.symm c)).val ≫ 𝟙 C = p := by
    rw [Category.comp_id, (homEquiv (yonedaEquiv.symm c)).property]
  have hp : stdSimplex.δ 1 ≫ yonedaEquiv.symm (edge c k).edge ≫ 𝟙 C = p := by
    rw [← he, Category.comp_id, Category.comp_id, reassoc_of% join.δ_one_comp_stdSimplexIso_inv,
      (homEquiv (yonedaEquiv.symm c)).property]
  have h₁ : map (join.stdSimplexIso 0 0).inv (𝟙 C) he ≫ map (stdSimplex.δ 1) (𝟙 C) hp =
      map (join.inl Δ[0] Δ[0]) (𝟙 C) h₀ := by
    simp [map_comp, join.δ_one_comp_stdSimplexIso_inv]
  let r := (map (𝟙 _) (𝟙 C) (by simpa using hp) :
    coslice (stdSimplex.δ 1 ≫ yonedaEquiv.symm (edge c k).edge) ⟶ coslice p)
  have hr : map (stdSimplex.δ 1) (𝟙 C) (by simp) ≫ r =
      map (stdSimplex.δ 1) (𝟙 C) hp := by
    simp [r, map_comp]
  -- Package rebracketing and reindexing as a single comparison of arrows.
  let e : CategoryTheory.Arrow.mk (π (yonedaEquiv.symm c)) ≅
      CategoryTheory.Arrow.mk (map (stdSimplex.δ 1) (𝟙 C) (by simp) :
        coslice (yonedaEquiv.symm (edge c k).edge) ⟶
          coslice (stdSimplex.δ 1 ≫ yonedaEquiv.symm (edge c k).edge)) :=
    Arrow.isoMk ((iteratedIso (yonedaEquiv.symm c)) ≪≫
      asIso (map (join.stdSimplexIso 0 0).inv (𝟙 C) he)) (asIso r).symm (by
        apply (cancel_mono r).1
        simp only [CategoryTheory.Arrow.mk_hom, Iso.trans_hom, asIso_hom, Iso.symm_hom,
          asIso_inv, Category.assoc,
          IsIso.inv_hom_id, Category.comp_id]
        rw [hr, h₁, iteratedIso_hom_map_inl])
  rw [isColimit_iff, isInitialVertex_iff_rlp_monomorphisms_π]
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff e).trans
    (Edge.isEquivalence_iff_rlp_coslice_map (edge c k)).symm

/-- The cocone obtained by restricting a cocone `c` along a vertex `x` of `K` is a colimit cocone
exactly when the edge of `c` at `x` is an equivalence. -/
theorem isColimit_map_const_iff_isEquivalence_edge [Quasicategory C] (x : K _⦋0⦌) {r : Δ[0] ⟶ C}
    (h : const x ≫ p ≫ 𝟙 C = r) (c : (coslice p) _⦋0⦌) :
    IsColimit r ((map (const x) (𝟙 C) h).app _ c) ↔ (edge c x).IsEquivalence := by
  rw [isColimit_iff_isEquivalence_edge _ (stdSimplex.obj₀Equiv.symm 0)]
  refine Edge.isEquivalence_iff_of_edge_eq ((edge_map_app (const x) (𝟙 C) h c _).trans ?_)
  simp

/-- Every diagram `Δ[0] ⟶ C` on a vertex `x` of a quasicategory has a colimit cocone, given by the
identity of `x`. -/
lemma exists_isColimit_const [Quasicategory C] (x : C _⦋0⦌) :
    ∃ c, IsColimit (const x : Δ[0] ⟶ C) c := by
  let e := (join.coneEdgeEquiv x x).symm (.id x)
  let c : (coslice (const x : Δ[0] ⟶ C)) _⦋0⦌ := objEquiv.symm ⟨e.val, e.property.1⟩
  have hc : (edge c (stdSimplex.obj₀Equiv.symm 0)).edge = (Edge.id x).edge := by
    rw [edge_edge, stdSimplex.isTerminalObj₀.hom_ext (const _) (𝟙 Δ[0]), join.map_id]
    simp [c, e]
  exact ⟨c, (isColimit_iff_isEquivalence_edge c _).2
    ((Edge.isEquivalence_iff_of_edge_eq hc).2 (Edge.isEquivalence_id x))⟩

/-- The identity vertex is initial in the coslice of a quasicategory. -/
lemma isInitialVertex_idVertex [Quasicategory C] (x : C _⦋0⦌) :
    (coslice (const x : Δ[0] ⟶ C)).IsInitialVertex (idVertex x) := by
  rw [← isColimit_iff, isColimit_iff_isEquivalence_edge _ (stdSimplex.obj₀Equiv.symm 0)]
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id x)
  rw [edge_edge, objEquiv_idVertex_coe, comp_const, comp_const, Edge.id_edge,
    σ_zero_eq_yonedaEquiv_const]

end coslice

namespace slice

variable {p : K ⟶ C}

/-- A cone `c` over a diagram `p : Δ[0] ⟶ C` on a vertex of a quasicategory is a limit cone exactly
when the edge from the cone point of `c` to the vertex is an equivalence. -/
theorem isLimit_iff_isEquivalence_edge [Quasicategory C] {p : Δ[0] ⟶ C} (c : (slice p) _⦋0⦌)
    (k : Δ[0] _⦋0⦌) : IsLimit p c ↔ (edge c k).IsEquivalence := by
  have hk : (const k : Δ[0] ⟶ Δ[0]) = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  -- The slice of `C_{/p}` over `c` is the slice of `C` over the edge of `c`.
  have hc : (homEquiv (yonedaEquiv.symm c)).val = (objEquiv c).val := by
    have h := objEquiv_app_coe (yonedaEquiv.symm c) (yonedaEquiv (𝟙 Δ[0]))
    rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
      join.map_id, Category.id_comp] at h
    exact h.symm
  have he : (join.stdSimplexIso 0 0).inv ≫ (homEquiv (yonedaEquiv.symm c)).val ≫ 𝟙 C =
      yonedaEquiv.symm (edge c k).edge := by
    rw [edge_edge, Equiv.symm_apply_apply, hk, join.map_id, Category.id_comp, Category.comp_id,
      hc]
  have h₀ : join.inr Δ[0] Δ[0] ≫ (homEquiv (yonedaEquiv.symm c)).val ≫ 𝟙 C = p := by
    rw [Category.comp_id, (homEquiv (yonedaEquiv.symm c)).property]
  have hp : stdSimplex.δ 0 ≫ yonedaEquiv.symm (edge c k).edge ≫ 𝟙 C = p := by
    rw [← he, Category.comp_id, Category.comp_id, reassoc_of% join.δ_zero_comp_stdSimplexIso_inv,
      (homEquiv (yonedaEquiv.symm c)).property]
  have h₁ : map (join.stdSimplexIso 0 0).inv (𝟙 C) he ≫ map (stdSimplex.δ 0) (𝟙 C) hp =
      map (join.inr Δ[0] Δ[0]) (𝟙 C) h₀ := by
    simp [map_comp, join.δ_zero_comp_stdSimplexIso_inv]
  let r := (map (𝟙 _) (𝟙 C) (by simpa using hp) :
    slice (stdSimplex.δ 0 ≫ yonedaEquiv.symm (edge c k).edge) ⟶ slice p)
  have hr : map (stdSimplex.δ 0) (𝟙 C) (by simp) ≫ r =
      map (stdSimplex.δ 0) (𝟙 C) hp := by
    simp [r, map_comp]
  -- Package rebracketing and reindexing as a single comparison of arrows.
  let e : CategoryTheory.Arrow.mk (π (yonedaEquiv.symm c)) ≅
      CategoryTheory.Arrow.mk (map (stdSimplex.δ 0) (𝟙 C) (by simp) :
        slice (yonedaEquiv.symm (edge c k).edge) ⟶
          slice (stdSimplex.δ 0 ≫ yonedaEquiv.symm (edge c k).edge)) :=
    Arrow.isoMk ((iteratedIso (yonedaEquiv.symm c)) ≪≫
      asIso (map (join.stdSimplexIso 0 0).inv (𝟙 C) he)) (asIso r).symm (by
        apply (cancel_mono r).1
        simp only [CategoryTheory.Arrow.mk_hom, Iso.trans_hom, asIso_hom, Iso.symm_hom,
          asIso_inv, Category.assoc,
          IsIso.inv_hom_id, Category.comp_id]
        rw [hr, h₁, iteratedIso_hom_map_inr])
  rw [isLimit_iff, isTerminalVertex_iff_rlp_monomorphisms_π]
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff e).trans
    (Edge.isEquivalence_iff_rlp_slice_map (edge c k)).symm

/-- The cone obtained by restricting a cone `c` along a vertex `x` of `K` is a limit cone
exactly when the edge of `c` at `x` is an equivalence. -/
theorem isLimit_map_const_iff_isEquivalence_edge [Quasicategory C] (x : K _⦋0⦌) {r : Δ[0] ⟶ C}
    (h : const x ≫ p ≫ 𝟙 C = r) (c : (slice p) _⦋0⦌) :
    IsLimit r ((map (const x) (𝟙 C) h).app _ c) ↔ (edge c x).IsEquivalence := by
  rw [isLimit_iff_isEquivalence_edge _ (stdSimplex.obj₀Equiv.symm 0)]
  refine Edge.isEquivalence_iff_of_edge_eq ((edge_map_app (const x) (𝟙 C) h c _).trans ?_)
  simp

/-- Every diagram `Δ[0] ⟶ C` on a vertex `x` of a quasicategory has a limit cone, given by the
identity of `x`. -/
lemma exists_isLimit_const [Quasicategory C] (x : C _⦋0⦌) :
    ∃ c, IsLimit (const x : Δ[0] ⟶ C) c := by
  let e := (join.coneEdgeEquiv x x).symm (.id x)
  let c : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌ := objEquiv.symm ⟨e.val, e.property.2⟩
  have hc : (edge c (stdSimplex.obj₀Equiv.symm 0)).edge = (Edge.id x).edge := by
    rw [edge_edge, stdSimplex.isTerminalObj₀.hom_ext (const _) (𝟙 Δ[0]), join.map_id]
    simp [c, e]
  exact ⟨c, (isLimit_iff_isEquivalence_edge c _).2
    ((Edge.isEquivalence_iff_of_edge_eq hc).2 (Edge.isEquivalence_id x))⟩

/-- If the edges of a cone over a diagram in a quasicategory at the two ends of an edge `e` of the
diagram are equivalences, then the diagram sends `e` to an equivalence. -/
lemma isEquivalence_map_of_isEquivalence_edge [Quasicategory C] {p : K ⟶ C}
    (c : (slice p) _⦋0⦌) {x y : K _⦋0⦌} (e : K.Edge x y) (hx : (edge c x).IsEquivalence)
    (hy : (edge c y).IsEquivalence) : (e.map p).IsEquivalence := by
  -- The cone over `e` is a triangle with these three edges.
  let s : C _⦋2⦌ := yonedaEquiv ((join.coneIso 1).inv ≫
    join.map (𝟙 _) (yonedaEquiv.symm e.edge) ≫ (objEquiv c).val)
  have hs (i : Fin 2) : C.δ i.succ s = yonedaEquiv ((join.coneIso 0).inv ≫
      join.map (𝟙 _) (yonedaEquiv.symm (K.δ i e.edge)) ≫ (objEquiv c).val) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, join.δ_succ_comp_coneIso_inv_assoc,
      ← join.map_comp_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, Category.comp_id]
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_mk'_δ_zero s
    ((Edge.isEquivalence_iff_of_edge_eq ?_).1 hx) ((Edge.isEquivalence_iff_of_edge_eq ?_).1 hy))
  · rw [Edge.mk'_edge, ← stdSimplex.yonedaEquiv_δ_comp, join.δ_zero_comp_coneIso_inv_assoc,
      join.inr_map_assoc, (objEquiv c).property, Edge.map_edge, yonedaEquiv_symm_comp,
      Equiv.apply_symm_apply]
  · rw [Edge.mk'_edge, edge_edge]
    refine Eq.trans ?_ (hs 1).symm
    rw [e.src_eq, join.coneIso_zero, yonedaEquiv_symm_zero]
  · rw [Edge.mk'_edge, edge_edge]
    refine Eq.trans ?_ (hs 0).symm
    rw [e.tgt_eq, join.coneIso_zero, yonedaEquiv_symm_zero]

end slice

end SSet
