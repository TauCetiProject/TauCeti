/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.StraighteningSimplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans

/-!
# The comparison with the standard simplex is a weak homotopy equivalence

Sending a vertex to the initial segment ending there gives a section of the
largest-element comparison in each cosimplicial degree. Enlarging a face to
the initial segment ending at its maximum gives a homotopy after passage to
the quotient. The sections are constructed separately in each degree.

## References

* J. Lurie, *Higher Topos Theory*, §2.2.2, Proposition 2.2.2.7. Here we prove
  the standard-simplex case of the comparison.
-/

public section

open CategoryTheory Simplicial PartialOrder Opposite MonoidalCategory
open SSet hiding sd

universe u

namespace TauCeti.SimplexCategory

open _root_.SimplexCategory

/-- At each position of a chain the enlargement homotopy either keeps the face or
fills in all vertices up to its maximum. -/
lemma enlargement_nerveHomotopy_obj (n : SimplexCategory) {d : ℕ}
    (x : (sd.obj n : SSet.{u}) _⦋d⦌) (t : (Δ[1] : SSet.{u}) _⦋d⦌) (k : Fin (d + 1)) :
    ((enlargement n).nerveHomotopy.h.app (op ⦋d⦌) (x, t)).obj k =
      if t k = 0 then x.obj k else initialSegment n (lastVertexOrderHom n (x.obj k)) :=
  NatTrans.nerveHomotopy_h_app_obj (enlargement n) (x, t) k

namespace straighteningSimplex

noncomputable section

variable (n : SimplexCategory)

/-- The initial segment construction is a degreewise section of the comparison. -/
def sectionMap : stdSimplex.{u}.obj n ⟶ (straighteningSimplex).obj n :=
  (stdSimplex.isoNerve n.len).hom ≫ nerveMap (initialSegment n).monotone.functor ≫
    projection.app n

/-- The initial-segment map is a section of the last-vertex comparison. -/
@[reassoc (attr := simp)]
lemma sectionMap_lastVertex :
    sectionMap.{u} n ≫ lastVertex.app n = 𝟙 _ := by
  induction n using SimplexCategory.rec with | _ n
  have hs : (initialSegment.{u} ⦋n⦌).monotone.functor ⋙
      (lastVertexOrderHom ⦋n⦌).monotone.functor = 𝟭 _ :=
    CategoryTheory.Functor.ext (fun i ↦ lastVertexOrderHom_initialSegment ⦋n⦌ i)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hn : nerveMap (initialSegment.{u} ⦋n⦌).monotone.functor ≫
      nerveMap (lastVertexOrderHom ⦋n⦌).monotone.functor = 𝟙 _ :=
    congrArg nerveMap hs
  apply (cancel_mono (stdSimplex.isoNerve n).hom).1
  simp only [sectionMap, Category.assoc, projection_app, Category.id_comp]
  -- The nerve of the face poset is the subdivision, with vertices bundled by toPartOrd.
  erw [Category.assoc, ← Category.assoc (proj ⦋n⦌) (lastVertex.app ⦋n⦌), proj_lastVertex,
    sdLastVertex_app_comp_isoNerve_hom, hn, Category.comp_id]

private lemma rel_enlargement {d : SimplexCategoryᵒᵖ} (x y : (sd.{u}.obj n).obj d)
    (h : Rel x y) (t : (Δ[1] : SSet.{u}).obj d) :
    Rel (n := n) (d := d) ((enlargement n).nerveHomotopy.h.app d (x, t))
      ((enlargement n).nerveHomotopy.h.app d (y, t)) := by
  induction d using Opposite.rec with | _ d
  induction d using SimplexCategory.rec with | _ d
  have he := h.lastVertexOrderHom_eq
  obtain ⟨i, hi⟩ := (rel_iff x y).1 h
  refine (rel_iff _ _).2 ⟨i, fun k ↦ ?_⟩
  rw [enlargement_nerveHomotopy_obj, enlargement_nerveHomotopy_obj]
  by_cases hk : t k = 0
  · simp only [hk, ↓reduceIte]
    exact hi k
  · simp only [hk, ↓reduceIte, he k]
    have hmem : i ∈ (initialSegment n (lastVertexOrderHom n (y.obj k))).finset :=
      (leOfHom ((enlargement n).app (y.obj k))) (hi k).2.1
    exact ⟨hmem, hmem, fun _ _ ↦ trivial⟩

/-- The homotopy enlarging each face to an initial segment descends to the quotient. -/
def enlarge : (straighteningSimplex.{u}).obj n ⊗ Δ[1] ⟶ (straighteningSimplex).obj n :=
  descProd ((enlargement n).nerveHomotopy.h ≫ projection.app n)
    (fun _ x y h t ↦ (proj_eq_iff _ _).2 (rel_enlargement n x y h t))

/-- The family on the quotient agrees with enlargement on each representative. -/
@[reassoc]
lemma proj_enlarge :
    projection.{u}.app n ▷ Δ[1] ≫ enlarge n =
      (enlargement n).nerveHomotopy.h ≫ projection.app n := by
  unfold enlarge
  exact projection_app_descProd _ _

/-- The identity on the quotient is homotopic to the largest-element comparison
followed by its section, via the inclusions of faces into their initial segments. -/
def sectionHomotopy :
    Homotopy (𝟙 ((straighteningSimplex.{u}).obj n)) (lastVertex.app n ≫ sectionMap n) := by
  refine Homotopy.mk' (enlarge n) ?_ ?_
  · rw [← cancel_epi (projection.app n), ← ι₀_comp_assoc, proj_enlarge, Category.comp_id]
    -- The nerve of the identity functor acts by the identity on chains.
    exact Homotopy.h₀_assoc (enlargement n).nerveHomotopy (projection.app n)
  · have hp : projection.{u}.app n ≫ lastVertex.app n = sdLastVertex.app n :=
      NatTrans.congr_app projection_lastVertex _
    rw [← cancel_epi (projection.app n), ← Category.assoc (projection.app n) (lastVertex.app n), hp,
      ← ι₁_comp_assoc, proj_enlarge, sectionMap]
    -- The terminal end of the nerve homotopy postcomposes chains with the composite functor.
    erw [sdLastVertex_app_comp_isoNerve_hom_assoc]
    exact Homotopy.h₁_assoc (enlargement n).nerveHomotopy (projection.app n)

/-- The largest-element comparison from the cosimplicial quotient is a weak homotopy
equivalence in each degree. No fibrancy is required of either simplex. -/
instance isWeakHomotopyEquivalence_lastVertex :
    IsWeakHomotopyEquivalence (lastVertex.{u}.app n) :=
  IsWeakHomotopyEquivalence.of_section_of_homotopy _ (sectionMap_lastVertex n) (sectionHomotopy n)

end

end straighteningSimplex

end TauCeti.SimplexCategory
