/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Basic
public import Mathlib.CategoryTheory.PUnit

/-!
# The category of loose arrows of a terminal pseudo double category

When objects, tight arrows, loose arrows and cells are unique,
`TauCeti.LooseArrow.equivDiscretePUnit` identifies the category of loose arrows with
`Discrete PUnit`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Definition 2.1.
-/

public section

universe u v w x

namespace TauCeti.LooseArrow

open CategoryTheory PseudoDoubleCategoryStruct

section Terminal

section UniqueObj

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- When `D` has a unique object and unique loose arrows, `LooseArrow D` has a unique object. -/
@[instance_reducible]
def uniqueOfUnique [Unique D] [∀ a b : D, Unique (Loose a b)] :
    Unique (LooseArrow.{u, v, w, x} D) where
  default := ⟨default, default, default⟩
  uniq X := by
    rcases X with ⟨s, t, m⟩
    obtain rfl := Unique.eq_default s
    obtain rfl := Unique.eq_default t
    obtain rfl := Unique.eq_default m
    rfl

end UniqueObj

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- When `D` has unique tight arrows and unique cells, `LooseArrow D` has unique morphisms
between any two objects. -/
@[instance_reducible]
def homUniqueOfUnique [∀ a b : D, Unique (a ⟶ b)]
    [∀ {a b c d : D} (m : Loose a b) (n : Loose c d) (f : a ⟶ c) (g : b ⟶ d),
      Unique (Cell m n f g)]
    (X Y : LooseArrow.{u, v, w, x} D) : Unique (X ⟶ Y) where
  default := ⟨default, default, default⟩
  uniq φ := by
    have hl : φ.left = default := Unique.eq_default _
    have hr : φ.right = default := Unique.eq_default _
    exact Hom.ext' hl hr ((Cell.cast_eq_iff_heq _ _ hl hr).mp (Unique.eq_default _))

/-- For a terminal pseudo double category, `LooseArrow D` is equivalent to `Discrete PUnit`. -/
def equivDiscretePUnit [Unique D] [∀ a b : D, Unique (a ⟶ b)]
    [∀ a b : D, Unique (Loose a b)]
    [∀ {a b c d : D} (m : Loose a b) (n : Loose c d) (f : a ⟶ c) (g : b ⟶ d),
      Unique (Cell m n f g)] :
    LooseArrow.{u, v, w, x} D ≌ Discrete PUnit where
  functor := Functor.star _
  inverse := Functor.fromPUnit (uniqueOfUnique.default)
  unitIso :=
    letI := homUniqueOfUnique (D := D)
    NatIso.ofComponents fun _ =>
      { hom := default
        inv := default
        hom_inv_id := Subsingleton.elim _ _
        inv_hom_id := Subsingleton.elim _ _ }
  counitIso := Functor.punitExt _ _

end Terminal

end TauCeti.LooseArrow
