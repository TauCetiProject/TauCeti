/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Iso
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Loose composition on globular hom-categories

Loose composition in a pseudo double category is a functor on the product of its
globular hom-categories. `TauCeti.LooseHom.hcompFunctor` sends a pair of loose arrows
to their loose composite and a pair of globular cells to their horizontal pasting.
It therefore lets constructions on hom-categories use loose composition as an
ordinary bifunctor, including its action on isomorphisms.

The construction reuses Mathlib's `CategoryTheory.Bicategory.precomposing` and
`CategoryTheory.Functor.uncurry`; the map formula identifies their composite
whiskerings with the original double-category cell operation.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications
  of Categories **20** (2008), no. 18, 650–738, §2.
-/

public section

universe u v w x

namespace TauCeti.LooseHom

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Transport the globular hom-category along equalities of its two endpoints. -/
-- Exposed so reflexive endpoint transport has the original morphism types.
@[expose]
def castFunctor {a b a' b' : D} (ha : a = a') (hb : b = b') :
    LooseHom a b ⥤ LooseHom a' b' := by
  subst ha hb
  exact 𝟭 _

@[simp]
theorem castFunctor_rfl (a b : D) : castFunctor (rfl : a = a) (rfl : b = b) = 𝟭 _ :=
  (rfl)

@[simp]
theorem castFunctor_obj {a b a' b' : D} (ha : a = a') (hb : b = b')
    (m : LooseHom a b) : (castFunctor ha hb).obj m = m.cast ha hb := by
  subst ha hb
  rfl

/-- Endpoint transport does not change the underlying cell, up to heterogeneous equality. -/
theorem castFunctor_map_heq {a b a' b' : D} (ha : a = a') (hb : b = b')
    {m n : LooseHom a b} (α : m ⟶ n) : (castFunctor ha hb).map α ≍ α := by
  subst ha hb
  rfl

/-- Consecutive endpoint transports compose to transport along the composite equalities. -/
@[simp]
theorem castFunctor_comp {a b a' b' a'' b'' : D}
    (ha : a = a') (hb : b = b') (ha' : a' = a'') (hb' : b' = b'') :
    castFunctor ha hb ⋙ castFunctor ha' hb' = castFunctor (ha.trans ha') (hb.trans hb') := by
  subst ha hb ha' hb'
  exact Functor.id_comp _

/-- Regard a cell with equality frames as a globular cell by transporting its lower edge. -/
def globularOfEqToHom {a b c d : D} (ha : a = c) (hb : b = d)
    {m : LooseHom a b} {n : LooseHom c d} (α : Cell m n (eqToHom ha) (eqToHom hb)) :
    m ⟶ (castFunctor ha.symm hb.symm).obj n := by
  subst ha hb
  exact α

@[simp]
theorem globularOfEqToHom_rfl {a b : D} {m n : LooseHom a b} (α : m ⟶ n) :
    globularOfEqToHom rfl rfl α = α := (rfl)

/-- The globular cell obtained from equality frames retains the original cell. -/
theorem globularOfEqToHom_heq {a b c d : D} (ha : a = c) (hb : b = d)
    {m : LooseHom a b} {n : LooseHom c d} (α : Cell m n (eqToHom ha) (eqToHom hb)) :
    globularOfEqToHom ha hb α ≍ α := by
  subst ha hb
  rfl

/-- Equality-frame transport detects equality of cells. -/
@[simp]
theorem globularOfEqToHom_inj {a b c d : D} (ha : a = c) (hb : b = d)
    {m : LooseHom a b} {n : LooseHom c d}
    {α β : Cell m n (eqToHom ha) (eqToHom hb)} :
    globularOfEqToHom ha hb α = globularOfEqToHom ha hb β ↔ α = β := by
  subst ha hb
  rfl

/-- A commuting square with equality frames gives a naturality square in a hom-category. -/
theorem globularOfEqToHom_naturality {a b c d : D} (ha : a = c) (hb : b = d)
    {m m' : LooseHom a b} {n n' : LooseHom c d}
    (α : m ⟶ m') (β : n ⟶ n')
    (η : Cell m n (eqToHom ha) (eqToHom hb))
    (θ : Cell m' n' (eqToHom ha) (eqToHom hb))
    (h : vcomp α θ (Category.id_comp _) (Category.id_comp _) =
      vcomp η β (Category.comp_id _) (Category.comp_id _)) :
    α ≫ globularOfEqToHom ha hb θ =
      globularOfEqToHom ha hb η ≫ (castFunctor ha.symm hb.symm).map β := by
  subst ha hb
  dsimp only [globularOfEqToHom, castFunctor, Functor.id_map]
  exact (LooseHom.comp_def α θ).trans (h.trans (LooseHom.comp_def η β).symm)

/-- Loose composition as a functor on globular hom-categories, acting on morphisms
by horizontal composition of cells. -/
@[expose]
def hcompFunctor (a b c : D) : LooseHom a b × LooseHom b c ⥤ LooseHom a c :=
  Functor.uncurry.obj (Bicategory.precomposing
    (⟨a⟩ : LooseBicat D) (⟨b⟩ : LooseBicat D) (⟨c⟩ : LooseBicat D))

@[simp]
theorem hcompFunctor_obj {a b c : D} (X : LooseHom a b × LooseHom b c) :
    (hcompFunctor a b c).obj X = X.1 ⊙ X.2 := (rfl)

@[simp]
theorem hcompFunctor_map {a b c : D} {X Y : LooseHom a b × LooseHom b c} (f : X ⟶ Y) :
    (hcompFunctor a b c).map f = hcomp f.1 f.2 := by
  -- Uncurrying precomposing gives whiskerRight followed by whiskerLeft definitionally;
  -- the LooseBicat whiskers and hom-category composition are the Globular operations.
  exact (Globular.hcomp_eq_whiskerRight_comp_whiskerLeft f.1 f.2).symm

/-- The action of loose composition on isomorphisms is horizontal pasting of the
corresponding globular isomorphisms. -/
@[simp]
theorem hcompFunctor_mapIso {a b c : D} {m m' : LooseHom a b} {n n' : LooseHom b c}
    (α : GlobularIso m m') (β : GlobularIso n n') :
    (hcompFunctor a b c).mapIso (α.toIso.prod β.toIso) =
      GlobularIso.toIso (α.hcomp β) := by
  apply Iso.ext
  simp only [Functor.mapIso_hom, Iso.prod_hom, GlobularIso.toIso_hom,
    hcompFunctor_map, CellIso.hcomp_hom]
  -- A LooseHom morphism is definitionally its underlying Globular cell.
  rfl

end TauCeti.LooseHom
