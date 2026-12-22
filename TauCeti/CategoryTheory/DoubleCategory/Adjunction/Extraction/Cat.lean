/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Extraction.Basic

/-!
# Extracted double mates in `Cat`

The strict double isomorphism extracted from represented mates acts on natural
transformations by ordinary categorical mates. Both directions use the specified
adjunctions on the vertical edges and have no remaining path comparison factors.
The categories here lie in fixed universes, as required to form `Cat`; the ordinary
mate equivalence itself retains its independently universe-polymorphic API.

The comparison uses Joël Riou's `CategoryTheory.Bicategory.toNatTrans_mateEquiv`.

## References

* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), Proposition 2.2.
-/

public section

universe v u

namespace TauCeti.Bicategory.representedMatesDoubleIso.extract

open CategoryTheory CategoryTheory.Bicategory Quiver

variable {a b c d : Cat.{v, u}} {p : a ⟶ b} {q : c ⟶ d}
  {l : Adj.Hom a c} {r : Adj.Hom b d}

/-- The extracted strict double isomorphism in fixed `Cat` takes the ordinary mate
of the natural transformation carried by its left-adjoint square. -/
@[simp]
theorem toNatTrans_hom_map
    (α : (leftAdjointDoubleCategory.representation Cat.{v, u}).extract.Cell p q l r) :
    ((representedMatesDoubleIso Cat.{v, u}).extract.hom.map α).toNatTrans =
      CategoryTheory.mateEquiv (CategoryTheory.Adjunction.ofCat l.adj)
        (CategoryTheory.Adjunction.ofCat r.adj)
        (leftAdjointDoubleCategory.pathCellEquiv p.toPath q.toPath
          (@Quiver.Hom.toPath Cat.{v, u} (adjunctionQuiver Cat.{v, u}) _ _ l)
          (@Quiver.Hom.toPath Cat.{v, u} (adjunctionQuiver Cat.{v, u}) _ _ r) α).toNatTrans := by
  exact (congrArg Cat.Hom₂.toNatTrans (hom_map α)).trans
    (toNatTrans_mateEquiv l.adj r.adj _)

/-- The inverse extracted square map takes the inverse ordinary mate after evaluating
its left-adjoint singleton square. -/
-- Fix the coercion codomain: inferred singleton path evaluations are not simp normal forms.
@[simp]
theorem toNatTrans_inv_map
    (β : (rightAdjointDoubleCategory.representation Cat.{v, u}).extract.Cell p q l r) :
    (@DFunLike.coe (_ ≃ (p ≫ r.l ⟶ l.l ≫ q))
      ((leftAdjointDoubleCategory.representation Cat.{v, u}).extract.Cell p q l r) _ _
      (leftAdjointDoubleCategory.pathCellEquiv p.toPath q.toPath
        (@Quiver.Hom.toPath Cat.{v, u} (adjunctionQuiver Cat.{v, u}) _ _ l)
        (@Quiver.Hom.toPath Cat.{v, u} (adjunctionQuiver Cat.{v, u}) _ _ r))
      ((representedMatesDoubleIso Cat.{v, u}).extract.inv.map β)).toNatTrans =
      (CategoryTheory.mateEquiv (CategoryTheory.Adjunction.ofCat l.adj)
        (CategoryTheory.Adjunction.ofCat r.adj)).symm β.toNatTrans := by
  apply (CategoryTheory.mateEquiv (CategoryTheory.Adjunction.ofCat l.adj)
    (CategoryTheory.Adjunction.ofCat r.adj)).injective
  exact (toNatTrans_hom_map _).symm.trans
    ((congrArg Cat.Hom₂.toNatTrans (hom_map_inv_map β)).trans
      ((CategoryTheory.mateEquiv (CategoryTheory.Adjunction.ofCat l.adj)
        (CategoryTheory.Adjunction.ofCat r.adj)).apply_symm_apply β.toNatTrans).symm)

end TauCeti.Bicategory.representedMatesDoubleIso.extract
