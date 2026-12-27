/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
import TauCeti.AlgebraicTopology.Quasicategory.Slice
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

The criterion for the point extends to diagrams on any simplicial set `L` with a terminal vertex
`x`, since the inclusion of `x` is right anodyne, so that restriction of cocones to `x` is a trivial
fibration: a cocone is a colimit cocone exactly when its edge at `x` is an equivalence
(`SSet.IsTerminalVertex.isColimit_iff_isEquivalence_edge`). So such diagrams have colimit cocones
(`SSet.IsTerminalVertex.exists_isColimit`), and every map of quasicategories preserves them
(`SSet.IsTerminalVertex.isColimit_map`). Dually, for an initial vertex, this holds for limit cones
(`SSet.IsInitialVertex.isLimit_iff_isEquivalence_edge`, `SSet.IsInitialVertex.exists_isLimit`,
`SSet.IsInitialVertex.isLimit_map`).

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.4.3 and Section 1.2.12.
* J. Lurie, *Kerodon*, Section 4.6.7.
-/

public section

universe u

open CategoryTheory MorphismProperty Opposite Simplicial

namespace SSet

variable {K L C D : SSet.{u}}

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
  have h (k : K _⦋0⦌) : (edge c k).edge = (leg c k).edge := by
    rw [edge_edge, leg_edge, yonedaEquiv_symm_zero]
  exact (legMapCompStruct c e).isEquivalence₁₂ ((Edge.isEquivalence_iff_of_edge_eq (h x)).1 hx)
    ((Edge.isEquivalence_iff_of_edge_eq (h y)).1 hy)

end slice

namespace IsTerminalVertex

variable [Quasicategory C] {x : L _⦋0⦌}

/-- For a terminal vertex `x` of a simplicial set `L`, a cocone under a diagram `p : L ⟶ C` in a
quasicategory is a colimit cocone exactly when its edge at `x` is an equivalence. -/
theorem isColimit_iff_isEquivalence_edge (hx : L.IsTerminalVertex x) {p : L ⟶ C}
    (c : (coslice p) _⦋0⦌) : coslice.IsColimit p c ↔ (coslice.edge c x).IsEquivalence := by
  -- Restriction to `x` is a trivial fibration, since the inclusion of `x` is right anodyne.
  have hj := coslice.rlp_map_of_rightAnodyneExtensions p hx.rightAnodyneExtensions_const
  rw [coslice.isColimit_iff, ← isInitialVertex_app_iff_of_rlp_monomorphisms hj,
    ← coslice.isColimit_iff, coslice.isColimit_map_const_iff_isEquivalence_edge]

/-- A diagram in a quasicategory on a simplicial set with a terminal vertex has a colimit cocone. -/
theorem exists_isColimit (hx : L.IsTerminalVertex x) (p : L ⟶ C) :
    ∃ c, coslice.IsColimit p c := by
  have hj := coslice.rlp_map_of_rightAnodyneExtensions p hx.rightAnodyneExtensions_const
  simp only [coslice.isColimit_iff]
  rw [exists_isInitialVertex_iff_of_rlp hj, const_comp]
  simpa only [coslice.isColimit_iff] using coslice.exists_isColimit_const (p.app _ x)

/-- Colimits indexed by a simplicial set `L` with a terminal vertex are absolute: every map
`H : C ⟶ D` of quasicategories sends a colimit cocone under a diagram `p : L ⟶ C` to a colimit
cocone under `p ≫ H`. -/
theorem isColimit_map [Quasicategory D] (hx : L.IsTerminalVertex x) {p : L ⟶ C}
    {c : (coslice p) _⦋0⦌} (hc : coslice.IsColimit p c) (H : C ⟶ D) {r : L ⟶ D}
    (h : 𝟙 L ≫ p ≫ H = r) : coslice.IsColimit r ((coslice.map (𝟙 L) H h).app _ c) :=
  (hx.isColimit_iff_isEquivalence_edge _).2
    ((Edge.isEquivalence_iff_of_edge_eq (coslice.edge_map_app (𝟙 L) H h c x)).2
      (((hx.isColimit_iff_isEquivalence_edge c).1 hc).map H))

end IsTerminalVertex

namespace IsInitialVertex

variable [Quasicategory C] {x : L _⦋0⦌}

/-- For an initial vertex `x` of a simplicial set `L`, a cone over a diagram `p : L ⟶ C` in a
quasicategory is a limit cone exactly when its edge at `x` is an equivalence. -/
theorem isLimit_iff_isEquivalence_edge (hx : L.IsInitialVertex x) {p : L ⟶ C} (c : (slice p) _⦋0⦌) :
    slice.IsLimit p c ↔ (slice.edge c x).IsEquivalence := by
  -- Restriction to `x` is a trivial fibration, since the inclusion of `x` is left anodyne.
  have hj := slice.rlp_map_of_leftAnodyneExtensions p hx.leftAnodyneExtensions_const
  rw [slice.isLimit_iff, ← isTerminalVertex_app_iff_of_rlp_monomorphisms hj,
    ← slice.isLimit_iff, slice.isLimit_map_const_iff_isEquivalence_edge]

/-- A diagram in a quasicategory on a simplicial set with an initial vertex has a limit cone. -/
theorem exists_isLimit (hx : L.IsInitialVertex x) (p : L ⟶ C) : ∃ c, slice.IsLimit p c := by
  have hj := slice.rlp_map_of_leftAnodyneExtensions p hx.leftAnodyneExtensions_const
  have := isSplitEpi_of_rlp_monomorphisms hj
  have hsurj := surjective_of_epi ((slice.map (const x : Δ[0] ⟶ L) (𝟙 C) (by simp) :
    slice p ⟶ slice ((const x : Δ[0] ⟶ L) ≫ p)).app (Opposite.op ⦋0⦌))
  obtain ⟨c, hc⟩ : ∃ c, slice.IsLimit ((const x : Δ[0] ⟶ L) ≫ p) c := by
    rw [const_comp]
    exact slice.exists_isLimit_const _
  obtain ⟨d, rfl⟩ := hsurj c
  rw [slice.isLimit_iff, isTerminalVertex_app_iff_of_rlp_monomorphisms hj] at hc
  exact ⟨d, (slice.isLimit_iff d).2 hc⟩

/-- Limits indexed by a simplicial set `L` with an initial vertex are absolute, dually to
`SSet.IsTerminalVertex.isColimit_map`: every map `H : C ⟶ D` of quasicategories sends a limit cone
over a diagram `p : L ⟶ C` to a limit cone over `p ≫ H`. -/
theorem isLimit_map [Quasicategory D] (hx : L.IsInitialVertex x) {p : L ⟶ C}
    {c : (slice p) _⦋0⦌} (hc : slice.IsLimit p c) (H : C ⟶ D) {r : L ⟶ D}
    (h : 𝟙 L ≫ p ≫ H = r) : slice.IsLimit r ((slice.map (𝟙 L) H h).app _ c) :=
  (hx.isLimit_iff_isEquivalence_edge _).2
    ((Edge.isEquivalence_iff_of_edge_eq (slice.edge_map_app (𝟙 L) H h c x)).2
      (((hx.isLimit_iff_isEquivalence_edge c).1 hc).map H))

end IsInitialVertex

end SSet
