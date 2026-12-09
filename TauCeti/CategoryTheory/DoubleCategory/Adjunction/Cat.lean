/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Ordinary

/-!
# Ordinary mates and the double isomorphism in `Cat`

For categories in fixed universes, the cell maps of both the represented and ordinary strict
double isomorphisms of mates agree with the ordinary mate correspondence for natural
transformations. The represented comparison applies to arbitrary path boundaries: evaluate
the horizontal functor paths and the full specified vertical adjunctions, then remove the
path comparisons from the left-adjoint cell. The ordinary comparison identifies cells,
identities, and both pastings in the ordinary strict double categories of left- and
right-adjoint squares with `CategoryTheory.TwoSquare` and `CategoryTheory.mateEquiv`.

The singleton formulas start with an ordinary natural transformation and specified
ordinary adjunctions. They compare both directions without leaving path comparison
maps in the result. These fixed-universe comparisons do not restrict the independent
universes of the ordinary mates API.

The essential comparison is Joël Riou's
`CategoryTheory.Bicategory.toNatTrans_mateEquiv` in Mathlib, together with
`CategoryTheory.TwoSquare` by Jakob von Raumer and Joël Riou and
`CategoryTheory.mateEquiv` in `Mathlib.CategoryTheory.Adjunction.Mates` by
Bhavik Mehta, Emily Riehl, and Joël Riou.

## References

* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), Proposition 2.2.
* E. Cheng, N. Gurski and E. Riehl, *Cyclic multicategories, multivariable adjunctions
  and mates*, Journal of K-Theory **13** (2014), Definition 1.1 and Theorem 1.2.
-/

public section

universe v u

namespace TauCeti.Bicategory.rightAdjointDoubleCategory

open CategoryTheory CategoryTheory.Bicategory Quiver

variable {a b c d : Cat.{v, u}}
  {p : Path a b} {q : Path c d}
  {l : @Path Cat.{v, u} (adjunctionQuiver Cat.{v, u}) a c}
  {r : @Path Cat.{v, u} (adjunctionQuiver Cat.{v, u}) b d}

/-- In fixed `Cat`, the represented mates isomorphism acts by ordinary mates on the
evaluated natural transformation, including for empty and nonsingleton boundaries. -/
@[simp]
theorem toNatTrans_mates_map
    (α : (leftAdjointDoubleCategory Cat.{v, u}).Cell p q l r) :
    ((representedMatesDoubleIso Cat.{v, u}).hom.map α).toNatTrans =
      CategoryTheory.mateEquiv (CategoryTheory.Adjunction.ofCat l.evalAdjunction.adj)
        (CategoryTheory.Adjunction.ofCat r.evalAdjunction.adj)
        (leftAdjointDoubleCategory.cellEquiv p q l r α).toNatTrans := by
  have h := congr_arg_heq (fun F : StrictDoubleIso
    (leftAdjointDoubleCategory Cat.{v, u}) (rightAdjointDoubleCategory Cat.{v, u}) ↦
      F.hom.map α) (representedMatesDoubleIso_toStrictDoubleIso Cat.{v, u})
  rw [eq_of_heq h, mates_map]
  exact toNatTrans_mateEquiv l.evalAdjunction.adj r.evalAdjunction.adj _

/-- Inverse double mates recovers the inverse ordinary mate after evaluating the
left-adjoint square; all four path boundaries are retained. -/
@[simp]
theorem toNatTrans_mates_inv_map
    (β : (rightAdjointDoubleCategory Cat.{v, u}).Cell p q l r) :
    (leftAdjointDoubleCategory.cellEquiv p q l r
      ((representedMatesDoubleIso Cat.{v, u}).inv.map β)).toNatTrans =
      (CategoryTheory.mateEquiv (CategoryTheory.Adjunction.ofCat l.evalAdjunction.adj)
        (CategoryTheory.Adjunction.ofCat r.evalAdjunction.adj)).symm β.toNatTrans := by
  apply (CategoryTheory.mateEquiv (CategoryTheory.Adjunction.ofCat l.evalAdjunction.adj)
    (CategoryTheory.Adjunction.ofCat r.evalAdjunction.adj)).injective
  rw [Equiv.apply_symm_apply]
  exact (toNatTrans_mates_map
    ((representedMatesDoubleIso Cat.{v, u}).inv.map β)).symm.trans
      (congrArg Cat.Hom₂.toNatTrans (mates_map_inv_map β))

end TauCeti.Bicategory.rightAdjointDoubleCategory

namespace TauCeti.Bicategory.ordinaryLeftAdjointDoubleCategory

open CategoryTheory CategoryTheory.Bicategory

variable {a b c d e f : Cat.{v, u}}

/-- Horizontal identity squares in `ordinaryLeftAdjointDoubleCategory Cat` correspond to
horizontal identity `TwoSquare`s of left adjoints. -/
@[simp↓]
theorem toNatTrans_cellEquiv_hId (l : Adj.Hom a b) :
    (cellEquiv (𝟙 a) (𝟙 b) l l ((ordinaryLeftAdjointDoubleCategory Cat.{v, u}).hId l)).toNatTrans =
      TwoSquare.hId l.l.toFunctor := by
  rw [cellEquiv_hId]
  ext X
  simp

/-- Vertical identity squares in `ordinaryLeftAdjointDoubleCategory Cat` correspond to
vertical identity `TwoSquare`s. -/
@[simp↓]
theorem toNatTrans_cellEquiv_vId (p : a ⟶ b) :
    (cellEquiv p p (Adj.Hom.mk (Adjunction.id a)) (Adj.Hom.mk (Adjunction.id b))
      ((ordinaryLeftAdjointDoubleCategory Cat.{v, u}).vId p)).toNatTrans =
        TwoSquare.vId p.toFunctor := by
  rw [cellEquiv_vId]
  ext X
  simp

/-- Horizontal pasting in `ordinaryLeftAdjointDoubleCategory Cat` corresponds to
`TwoSquare.hComp` of the underlying natural transformations. -/
@[simp↓]
theorem toNatTrans_cellEquiv_hComp {p : a ⟶ b} {q : b ⟶ c} {r : d ⟶ e} {t : e ⟶ f}
    {l : Adj.Hom a d} {m : Adj.Hom b e} {n : Adj.Hom c f}
    (α : (ordinaryLeftAdjointDoubleCategory Cat.{v, u}).Cell p r l m)
    (β : (ordinaryLeftAdjointDoubleCategory Cat.{v, u}).Cell q t m n) :
    (cellEquiv (p ≫ q) (r ≫ t) l n
      ((ordinaryLeftAdjointDoubleCategory Cat.{v, u}).hComp α β)).toNatTrans =
        TwoSquare.hComp (cellEquiv p r l m α).toNatTrans (cellEquiv q t m n β).toNatTrans := by
  rw [cellEquiv_hComp]
  ext X
  simp [leftAdjointSquare.vcomp, TwoSquare.hComp]

/-- Vertical pasting in `ordinaryLeftAdjointDoubleCategory Cat` corresponds to
`TwoSquare.vComp` of the underlying natural transformations. -/
@[simp↓]
theorem toNatTrans_cellEquiv_vComp {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : Adj.Hom a c} {m : Adj.Hom b d} {n : Adj.Hom c e} {t : Adj.Hom d f}
    (α : (ordinaryLeftAdjointDoubleCategory Cat.{v, u}).Cell p q l m)
    (β : (ordinaryLeftAdjointDoubleCategory Cat.{v, u}).Cell q r n t) :
    (cellEquiv p r (Adj.Hom.mk (l.adj.comp n.adj)) (Adj.Hom.mk (m.adj.comp t.adj))
      ((ordinaryLeftAdjointDoubleCategory Cat.{v, u}).vComp α β)).toNatTrans =
        TwoSquare.vComp (cellEquiv p q l m α).toNatTrans (cellEquiv q r n t β).toNatTrans := by
  rw [cellEquiv_vComp]
  ext X
  simp [leftAdjointSquare.hcomp, TwoSquare.vComp]

example (l : Adj.Hom a b) :
    (cellEquiv (𝟙 a) (𝟙 b) l l ((ordinaryLeftAdjointDoubleCategory Cat.{v, u}).hId l)).toNatTrans =
      TwoSquare.hId l.l.toFunctor := by
  simp

example (p : a ⟶ b) :
    (cellEquiv p p (Adj.Hom.mk (Adjunction.id a)) (Adj.Hom.mk (Adjunction.id b))
      ((ordinaryLeftAdjointDoubleCategory Cat.{v, u}).vId p)).toNatTrans =
        TwoSquare.vId p.toFunctor := by
  simp

example {p : a ⟶ b} {q : b ⟶ c} {r : d ⟶ e} {t : e ⟶ f}
    {l : Adj.Hom a d} {m : Adj.Hom b e} {n : Adj.Hom c f}
    (α : (ordinaryLeftAdjointDoubleCategory Cat.{v, u}).Cell p r l m)
    (β : (ordinaryLeftAdjointDoubleCategory Cat.{v, u}).Cell q t m n) :
    (cellEquiv (p ≫ q) (r ≫ t) l n
      ((ordinaryLeftAdjointDoubleCategory Cat.{v, u}).hComp α β)).toNatTrans =
        TwoSquare.hComp (cellEquiv p r l m α).toNatTrans (cellEquiv q t m n β).toNatTrans := by
  simp

example {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : Adj.Hom a c} {m : Adj.Hom b d} {n : Adj.Hom c e} {t : Adj.Hom d f}
    (α : (ordinaryLeftAdjointDoubleCategory Cat.{v, u}).Cell p q l m)
    (β : (ordinaryLeftAdjointDoubleCategory Cat.{v, u}).Cell q r n t) :
    (cellEquiv p r (Adj.Hom.mk (l.adj.comp n.adj)) (Adj.Hom.mk (m.adj.comp t.adj))
      ((ordinaryLeftAdjointDoubleCategory Cat.{v, u}).vComp α β)).toNatTrans =
        TwoSquare.vComp (cellEquiv p q l m α).toNatTrans (cellEquiv q r n t β).toNatTrans := by
  simp

end TauCeti.Bicategory.ordinaryLeftAdjointDoubleCategory

namespace TauCeti.Bicategory.ordinaryRightAdjointDoubleCategory

open CategoryTheory CategoryTheory.Bicategory

variable {a b c d e f : Cat.{v, u}}

/-- In fixed `Cat`, the ordinary mates double isomorphism acts by ordinary mates on the
underlying natural transformation of a left-adjoint square. -/
@[simp]
theorem toNatTrans_mates_map {p : a ⟶ b} {q : c ⟶ d} {l : Adj.Hom a c} {r : Adj.Hom b d}
    (α : (ordinaryLeftAdjointDoubleCategory Cat.{v, u}).Cell p q l r) :
    ((ordinaryMatesDoubleIso Cat.{v, u}).hom.map α).toNatTrans =
      CategoryTheory.mateEquiv (CategoryTheory.Adjunction.ofCat l.adj)
        (CategoryTheory.Adjunction.ofCat r.adj)
        (ordinaryLeftAdjointDoubleCategory.cellEquiv p q l r α).toNatTrans := by
  rw [mates_map]
  exact toNatTrans_mateEquiv l.adj r.adj _

/-- The inverse of the ordinary mates double isomorphism acts by the inverse ordinary mate
on the underlying natural transformation of a right-adjoint square. -/
@[simp]
theorem toNatTrans_mates_inv_map {p : a ⟶ b} {q : c ⟶ d} {l : Adj.Hom a c} {r : Adj.Hom b d}
    (β : (ordinaryRightAdjointDoubleCategory Cat.{v, u}).Cell p q l r) :
    (ordinaryLeftAdjointDoubleCategory.cellEquiv p q l r
      ((ordinaryMatesDoubleIso Cat.{v, u}).inv.map β)).toNatTrans =
      (CategoryTheory.mateEquiv (CategoryTheory.Adjunction.ofCat l.adj)
        (CategoryTheory.Adjunction.ofCat r.adj)).symm β.toNatTrans := by
  apply (CategoryTheory.mateEquiv (CategoryTheory.Adjunction.ofCat l.adj)
    (CategoryTheory.Adjunction.ofCat r.adj)).injective
  rw [Equiv.apply_symm_apply]
  have hinv : (ordinaryMatesDoubleIso Cat.{v, u}).hom.map
      ((ordinaryMatesDoubleIso Cat.{v, u}).inv.map β) = β := by
    dsimp only [ordinaryMatesDoubleIso, StrictDoubleCategory.transportIso]
    erw [StrictDoubleIso.ofCellEquiv_hom_map_inv_map] <;> exact fun _ ↦ rfl
  exact (toNatTrans_mates_map
    ((ordinaryMatesDoubleIso Cat.{v, u}).inv.map β)).symm.trans
      (congrArg Cat.Hom₂.toNatTrans hinv)

/-- Horizontal identity squares in `ordinaryRightAdjointDoubleCategory Cat` correspond to
vertical identity `TwoSquare`s of right adjoints (following the flipped right-adjoint diagram). -/
@[simp↓]
theorem toNatTrans_hId (l : Adj.Hom a b) :
    ((ordinaryRightAdjointDoubleCategory Cat.{v, u}).hId l).toNatTrans =
      TwoSquare.vId l.r.toFunctor := by
  rw [hId]
  ext X
  simp

/-- Vertical identity squares in `ordinaryRightAdjointDoubleCategory Cat` correspond to
horizontal identity `TwoSquare`s. -/
@[simp↓]
theorem toNatTrans_vId (p : a ⟶ b) :
    ((ordinaryRightAdjointDoubleCategory Cat.{v, u}).vId p).toNatTrans =
      TwoSquare.hId p.toFunctor := by
  rw [vId]
  ext X
  simp

example (l : Adj.Hom a b) :
    ((ordinaryRightAdjointDoubleCategory Cat.{v, u}).hId l).toNatTrans =
      TwoSquare.vId l.r.toFunctor := by
  simp

example (p : a ⟶ b) :
    ((ordinaryRightAdjointDoubleCategory Cat.{v, u}).vId p).toNatTrans =
      TwoSquare.hId p.toFunctor := by
  simp

/-- Horizontal pasting in `ordinaryRightAdjointDoubleCategory Cat` corresponds to
`TwoSquare.vComp` of the underlying natural transformations. -/
@[simp]
theorem toNatTrans_hComp {p : a ⟶ b} {q : b ⟶ c} {r : d ⟶ e} {t : e ⟶ f}
    {l : Adj.Hom a d} {m : Adj.Hom b e} {n : Adj.Hom c f}
    (α : (ordinaryRightAdjointDoubleCategory Cat.{v, u}).Cell p r l m)
    (β : (ordinaryRightAdjointDoubleCategory Cat.{v, u}).Cell q t m n) :
    ((ordinaryRightAdjointDoubleCategory Cat.{v, u}).hComp α β).toNatTrans =
      TwoSquare.vComp α.toNatTrans β.toNatTrans := by
  rw [hComp_def]
  ext X
  dsimp only [ordinaryRightAdjointDoubleCategory, StrictDoubleCategory.transport,
    DoubleCategoryStruct.transport] at α β
  simp [rightAdjointSquare.vcomp, TwoSquare.vComp]

/-- Vertical pasting in `ordinaryRightAdjointDoubleCategory Cat` corresponds to
`TwoSquare.hComp` in reversed order, matching the opposite direction of right adjoints. -/
@[simp]
theorem toNatTrans_vComp {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : Adj.Hom a c} {m : Adj.Hom b d} {n : Adj.Hom c e} {t : Adj.Hom d f}
    (α : (ordinaryRightAdjointDoubleCategory Cat.{v, u}).Cell p q l m)
    (β : (ordinaryRightAdjointDoubleCategory Cat.{v, u}).Cell q r n t) :
    ((ordinaryRightAdjointDoubleCategory Cat.{v, u}).vComp α β).toNatTrans =
      TwoSquare.hComp β.toNatTrans α.toNatTrans := by
  rw [vComp_def]
  ext X
  dsimp only [ordinaryRightAdjointDoubleCategory, StrictDoubleCategory.transport,
    DoubleCategoryStruct.transport] at α β
  simp [rightAdjointSquare.hcomp, TwoSquare.hComp]

end TauCeti.Bicategory.ordinaryRightAdjointDoubleCategory

namespace CategoryTheory.Adjunction

open Bicategory Quiver TauCeti.Bicategory
  TauCeti.Bicategory.rightAdjointDoubleCategory

variable {a b c d : Cat.{v, u}}

variable {F₁ : a ⥤ c} {G₁ : c ⥤ a} {F₂ : b ⥤ d} {G₂ : d ⥤ b}
  (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) {S : a ⥤ b} {T : c ⥤ d}

/-- Insert an ordinary left-adjoint square on singleton boundaries and apply the
represented double isomorphism: the resulting natural transformation is its usual mate. -/
-- Use explicitly: simp applies the path formula and normalizes dependent singleton types first.
theorem toNatTrans_mates_map_singletons (α : TwoSquare S F₁ F₂ T) :
    ((representedMatesDoubleIso Cat.{v, u}).hom.map
      ((leftAdjointDoubleCategory.cellEquiv S.toCatHom.toPath T.toCatHom.toPath
        (@Quiver.Hom.toPath Cat.{v, u} (adjunctionQuiver Cat.{v, u}) _ _
          (Adj.Hom.mk adj₁.toCat))
        (@Quiver.Hom.toPath Cat.{v, u} (adjunctionQuiver Cat.{v, u}) _ _
          (Adj.Hom.mk adj₂.toCat))).symm α.toCatHom₂)).toNatTrans =
      CategoryTheory.mateEquiv adj₁ adj₂ α := by
  -- The singleton evaluations index the opaque boundary cell family.
  erw [toNatTrans_mates_map, Equiv.apply_symm_apply]
  rfl

/-- The inverse represented double isomorphism on a singleton ordinary right-adjoint
square is the inverse usual mate, after removing the left path comparisons. -/
-- Use explicitly: simp normalizes the dependent singleton boundary types before matching.
theorem toNatTrans_mates_inv_map_singletons (β : TwoSquare G₁ T S G₂) :
    (leftAdjointDoubleCategory.cellEquiv S.toCatHom.toPath T.toCatHom.toPath
      (@Quiver.Hom.toPath Cat.{v, u} (adjunctionQuiver Cat.{v, u}) _ _
        (Adj.Hom.mk adj₁.toCat))
      (@Quiver.Hom.toPath Cat.{v, u} (adjunctionQuiver Cat.{v, u}) _ _
        (Adj.Hom.mk adj₂.toCat))
      ((representedMatesDoubleIso Cat.{v, u}).inv.map β.toCatHom₂)).toNatTrans =
      (CategoryTheory.mateEquiv adj₁ adj₂).symm β := by
  -- Compute singleton boundaries when matching the arbitrary-path comparison.
  erw [toNatTrans_mates_inv_map]
  rfl

end CategoryTheory.Adjunction
