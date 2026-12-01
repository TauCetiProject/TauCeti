/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Strict
public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Naturality

/-!
# Extracting the double isomorphism of mates

In a strict bicategory, extract the represented double isomorphism of mates to the
ordinary double categories on singleton boundaries. Its object and edge maps are
identities, its square map is Mathlib's mate equivalence, and its inverse is the
inverse mate. The strict double functor structure includes preservation of both
identity squares and both pastings, with strict two-sided inverse laws.

Expanding this extracted isomorphism recovers the represented isomorphism after
conjugation by the expansion/extraction comparisons. This equality includes the
chosen representations and the maps on cells with arbitrary path boundaries.

## References

* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), Proposition 2.2. Our vertical edges point
  along left adjoints, whereas their displayed vertical arrows point along right adjoints.
* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10 and Corollary 3.14.

The cell correspondence reuses Yuma Mizuno and Joël Riou's Mathlib mate equivalence.
-/

public section

universe w v u

namespace TauCeti.Bicategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

variable (B : Type u) [CategoryTheory.Bicategory.{w, v} B] [Bicategory.Strict B]

/-- Extracting represented mates gives a strict double isomorphism on singleton squares.
Its exposed body lets its identity boundary maps compute in dependent square types. -/
@[expose]
def extractedMatesDoubleIso :
    StrictDoubleIso (leftAdjointDoubleCategory.representation B).extract
      (rightAdjointDoubleCategory.representation B).extract where
  hom := (representedMatesDoubleIso B).hom.extract
  inv := (representedMatesDoubleIso B).inv.extract
  hom_inv_id := by
    simpa only [RepresentedImplicitDoubleIso.extract_hom, RepresentedImplicitDoubleIso.extract_inv]
      using (representedMatesDoubleIso B).extract.hom_inv_id
  inv_hom_id := by
    simpa only [RepresentedImplicitDoubleIso.extract_hom, RepresentedImplicitDoubleIso.extract_inv]
      using (representedMatesDoubleIso B).extract.inv_hom_id

/-- This is the extraction of the represented mates isomorphism, with its boundary maps
available for computing square types. -/
theorem extractedMatesDoubleIso_eq_extract :
    extractedMatesDoubleIso B = (representedMatesDoubleIso B).extract := by
  apply StrictDoubleIso.ext
  exact (RepresentedImplicitDoubleIso.extract_hom (representedMatesDoubleIso B)).symm

namespace extractedMatesDoubleIso

@[simp]
theorem hom_obj (a : B) : (extractedMatesDoubleIso B).hom.obj a = a := (rfl)

@[simp]
theorem inv_obj (a : B) : (extractedMatesDoubleIso B).inv.obj a = a := (rfl)

variable {B} {a b c d : B}

@[simp]
theorem hom_hMap (p : a ⟶ b) : (extractedMatesDoubleIso B).hom.hMap p = p := (rfl)

@[simp]
theorem inv_hMap (p : a ⟶ b) : (extractedMatesDoubleIso B).inv.hMap p = p := (rfl)

@[simp]
theorem hom_vMap (l : Adj.Hom a b) : (extractedMatesDoubleIso B).hom.vMap l = l := (rfl)

@[simp]
theorem inv_vMap (l : Adj.Hom a b) : (extractedMatesDoubleIso B).inv.vMap l = l := (rfl)

variable {p : a ⟶ b} {q : c ⟶ d} {l : Adj.Hom a c} {r : Adj.Hom b d}

/-- On an extracted square, mates is the original bicategorical mate equivalence,
without path comparison factors. -/
theorem hom_map
    (α : (leftAdjointDoubleCategory.representation B).extract.Cell p q l r) :
    (extractedMatesDoubleIso B).hom.map α =
      mateEquiv l.adj r.adj (leftAdjointDoubleCategory.pathCellEquiv
        p.toPath q.toPath
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ r) α) := by
  -- Extraction casts the original map along reflexive singleton-boundary equalities.
  dsimp only [extractedMatesDoubleIso]
  erw [RepresentedImplicitDoubleFunctor.extract_map, ImplicitDoubleFunctor.mapSquare_def,
    DoubleCategoryStruct.Cell.cast_rfl]
  have h := congr_arg_heq
    (fun F : StrictDoubleIso (leftAdjointDoubleCategory B) (rightAdjointDoubleCategory B) ↦
      F.hom.map α) (representedMatesDoubleIso_toStrictDoubleIso B)
  exact (eq_of_heq h).trans (rightAdjointDoubleCategory.mates_map_singletons p q l r α)

/-- The extracted inverse takes the inverse bicategorical mate. Evaluating the resulting
left square removes its singleton path carrier. -/
theorem pathCellEquiv_inv_map
    (β : (rightAdjointDoubleCategory.representation B).extract.Cell p q l r) :
    leftAdjointDoubleCategory.pathCellEquiv p.toPath q.toPath
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ r)
        ((extractedMatesDoubleIso B).inv.map β) =
      (mateEquiv l.adj r.adj).symm β := by
  apply (mateEquiv l.adj r.adj).injective
  exact (hom_map _).symm.trans
    ((eq_of_heq ((extractedMatesDoubleIso B).hom_map_inv_map_heq β)).trans
      ((mateEquiv l.adj r.adj).apply_symm_apply β).symm)

/-- Inverse extraction after mates fixes each square on its original boundary. -/
@[simp]
theorem inv_map_hom_map
    (α : (leftAdjointDoubleCategory.representation B).extract.Cell p q l r) :
    (extractedMatesDoubleIso B).inv.map ((extractedMatesDoubleIso B).hom.map α) = α :=
  eq_of_heq ((extractedMatesDoubleIso B).inv_map_hom_map_heq α)

/-- Mates after its extracted inverse fixes each right-adjoint square. -/
@[simp]
theorem hom_map_inv_map
    (β : (rightAdjointDoubleCategory.representation B).extract.Cell p q l r) :
    (extractedMatesDoubleIso B).hom.map ((extractedMatesDoubleIso B).inv.map β) = β :=
  eq_of_heq ((extractedMatesDoubleIso B).hom_map_inv_map_heq β)

end extractedMatesDoubleIso

/-- The represented mates isomorphism is recovered from its strict extraction by expansion
and the two comparison isomorphisms. The equality includes both functors and representations. -/
theorem expand_extractedMatesDoubleIso :
    (leftAdjointDoubleCategory.representation B).expandExtractIso.trans
      ((extractedMatesDoubleIso B).expandRepresented.trans
        (rightAdjointDoubleCategory.representation B).expandExtractIso.symm) =
      representedMatesDoubleIso B := by
  rw [extractedMatesDoubleIso_eq_extract]
  exact (representedMatesDoubleIso B).expandExtractIso_trans_extract_expandRepresented_trans_symm

end TauCeti.Bicategory
