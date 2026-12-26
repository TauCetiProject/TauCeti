/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit

/-!
# The tautological limit cone over a coslice

Let `G : B ⟶ C` be a map of simplicial sets and `b` a vertex of `B`. The coslice `B_{b/}` carries a
tautological map `Δ[0] ⋆ B_{b/} ⟶ B`, which is `b` on the cone point and the projection on `B_{b/}`.
Its composite with `G` is a cone with apex `G b` over `B_{b/} ⟶ B ⟶ C`
(`SSet.coslice.tautologicalCone`, `SSet.coslice.π_tautologicalCone`).
If `B` and `C` are quasicategories, this is a limit cone
(`SSet.coslice.isLimit_tautologicalCone`): the identity of `b` is an initial vertex of `B_{b/}`, and
the edge of the cone at this vertex is the identity of `G b`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.1.1.8 and §4.3.2.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.coslice

variable {B C : SSet.{u}} (b : B _⦋0⦌) (G : B ⟶ C)

/-- The tautological cone over `B_{b/} ⟶ B ⟶ C`, with apex the image of `b` under `G : B ⟶ C`. -/
noncomputable def tautologicalCone : (slice (π (const b : Δ[0] ⟶ B) ≫ G)) _⦋0⦌ :=
  slice.objEquiv.symm ⟨(homEquiv (𝟙 (coslice (const b : Δ[0] ⟶ B)))).val ≫ G, by
    rw [← Category.assoc, ← comp_π, Category.id_comp]⟩

/-- The tautological cone is the tautological map `Δ[0] ⋆ B_{b/} ⟶ B` followed by `G`. -/
@[simp]
lemma objEquiv_tautologicalCone_coe :
    (slice.objEquiv (tautologicalCone b G)).val =
      (homEquiv (𝟙 (coslice (const b : Δ[0] ⟶ B)))).val ≫ G := by
  rw [tautologicalCone, Equiv.apply_symm_apply]

/-- The apex of the tautological cone is the image of `b` under `G`. -/
-- Not `@[simp]`: `SSet.slice.π_app` rewrites the left-hand side.
lemma π_tautologicalCone :
    (slice.π (π (const b : Δ[0] ⟶ B) ≫ G)).app _ (tautologicalCone b G) = G.app _ b := by
  rw [slice.π_app, objEquiv_tautologicalCone_coe,
    reassoc_of% (homEquiv (𝟙 (coslice (const b : Δ[0] ⟶ B)))).property, const_comp,
    yonedaEquiv_const]

/-- **The tautological cone over a coslice is a limit cone.** For a map `G : B ⟶ C` of
quasicategories and a vertex `b` of `B`, the image of `b` is a limit of `B_{b/} ⟶ B ⟶ C`. -/
theorem isLimit_tautologicalCone [Quasicategory B] [Quasicategory C] :
    slice.IsLimit (π (const b : Δ[0] ⟶ B) ≫ G) (tautologicalCone b G) := by
  rw [(isInitialVertex_idVertex b).isLimit_iff_isEquivalence_edge]
  -- The edge at the initial vertex `idVertex b` is the identity of `G b`.
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id (G.app _ b))
  rw [slice.edge_edge, objEquiv_tautologicalCone_coe, join_map_comp_homEquiv_id_assoc,
    const_idVertex, Equiv.apply_symm_apply, const_comp, comp_const, Edge.id_edge,
    σ_zero_eq_yonedaEquiv_const]

end SSet.coslice
