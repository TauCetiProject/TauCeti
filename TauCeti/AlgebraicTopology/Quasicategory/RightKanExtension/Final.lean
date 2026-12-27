/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Coslice
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Comma

/-!
# Pointwise cones and coinitial comma simplicial sets

Let `i : A ⟶ B` and `G : B ⟶ C` be maps to quasicategories and let `b` be a vertex of `B`. The
pointwise cone of `G` at `b` is the restriction, along `A ×_B B_{b/} ⟶ B_{b/}`, of the tautological
cone with apex `G b` over `B_{b/} ⟶ B ⟶ C`. The latter is a limit cone
(`SSet.coslice.isLimit_tautologicalCone`). So the pointwise cone of every `G` is a limit cone as
soon as `A ×_B B_{b/} ⟶ B_{b/}` is coinitial, that is, its opposite is final. No limits in `C` are
assumed.

## Main results

* `SSet.comma.map_toCoslice_tautologicalCone`: the pointwise cone is the restriction of the
  tautological cone over the coslice.
* `SSet.comma.isLimit_pointwiseCone_of_isFinal_op`: the coinitiality criterion.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.1.1.8 and §4.3.2.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet

namespace comma

variable {A B C : SSet.{u}} {i : A ⟶ B} {b : B _⦋0⦌} {F : A ⟶ C}

/-- The restriction of the tautological cone over `B_{b/}` along `A ×_B B_{b/} ⟶ B_{b/}` is the
pointwise cone of `G` at `b`. -/
lemma map_toCoslice_tautologicalCone (G : B ⟶ C) (h : i ≫ G = F) :
    (slice.map (toCoslice i b) (𝟙 C) (by rw [Category.comp_id, ← (isPullback i b).w_assoc, h]) :
      slice (coslice.π (const b : Δ[0] ⟶ B) ≫ G) ⟶ slice (π i b ≫ F)).app _
        (coslice.tautologicalCone b G) = pointwiseCone i b G h := by
  refine slice.objEquiv.injective (Subtype.ext ?_)
  rw [slice.objEquiv_map_app_coe, coslice.objEquiv_tautologicalCone_coe,
    objEquiv_pointwiseCone_coe, Category.comp_id, coslice.join_map_comp_homEquiv_id_assoc,
    homEquiv_toCoslice]

/-- **Pointwise cones over coinitial comma simplicial sets are limit cones.** Let `B` and `C` be
quasicategories, and let `b` be a vertex of `B` such that the opposite of
`A ×_B B_{b/} ⟶ B_{b/}` is final. Then for every `G : B ⟶ C` with `i ≫ G = F` the pointwise cone of
`G` at `b` is a limit cone. -/
theorem isLimit_pointwiseCone_of_isFinal_op [Quasicategory B] [Quasicategory C]
    (hb : IsFinal (opFunctor.map (toCoslice i b))) (G : B ⟶ C) (h : i ≫ G = F) :
    slice.IsLimit (π i b ≫ F) (pointwiseCone i b G h) := by
  rw [← map_toCoslice_tautologicalCone G h]
  exact (slice.isLimit_map_iff_of_isFinal_op hb _ _).2 (coslice.isLimit_tautologicalCone b G)

end comma

end SSet
