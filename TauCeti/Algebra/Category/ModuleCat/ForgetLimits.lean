/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# The underlying abelian group of a limit of modules

Let `R` be a `v`-small ring. The functor from `ModuleCat.{v} R` to abelian groups which forgets the
scalar multiplication preserves every limit that exists, of any size. Mathlib's
`ModuleCat.forget₂AddCommGroup_preservesLimitsOfSize` covers limits whose index category is no
larger than the universe of the modules. The general case is needed for sheaves of modules on a
large site, such as the small étale site of a scheme: the underlying presheaf of abelian groups of a
sheaf of `R`-modules is a sheaf
(`CategoryTheory.GrothendieckTopology.HasSheafCompose`).

The proof compares both categories with sets. The forgetful functor from `R`-modules to sets is
corepresentable, so it preserves limits, and the forgetful functor from abelian groups to sets
reflects them.

## Main declarations

* `AddCommGrpCat.reflectsLimitsOfSize_forget`: the forgetful functor from abelian groups to sets
  reflects limits of any size.
* `ModuleCat.preservesLimitsOfSize_forget₂_addCommGrpCat`: the forgetful functor from modules to
  abelian groups preserves limits of any size.
-/

public section

universe w w' v u

open CategoryTheory Limits

namespace AddCommGrpCat

/-- A cone of abelian groups is a limit cone if its underlying cone of sets is one. -/
noncomputable def isLimitOfForget {J : Type w} [Category.{w'} J] {K : J ⥤ AddCommGrpCat.{v}}
    {c : Cone K} (hc : IsLimit ((forget AddCommGrpCat.{v}).mapCone c)) : IsLimit c :=
  have ext {x y : c.pt} (h : ∀ j, c.π.app j x = c.π.app j y) : x = y := by
    have := hc.hom_ext (W := PUnit) (f := ↾fun _ ↦ x) (f' := ↾fun _ ↦ y) fun j ↦ by
      ext; exact h j
    exact congr($this PUnit.unit)
  have fac (s : Cone K) (j : J) (x : s.pt) :
      c.π.app j (hc.lift ((forget AddCommGrpCat.{v}).mapCone s) x) = s.π.app j x :=
    congr($(hc.fac ((forget AddCommGrpCat.{v}).mapCone s) j) x)
  { lift s := ofHom
      { toFun := hc.lift ((forget AddCommGrpCat.{v}).mapCone s)
        map_zero' := ext fun j ↦ by rw [fac, map_zero, map_zero]
        map_add' x y := ext fun j ↦ by rw [fac, map_add, map_add, fac, fac] }
    fac s j := by ext x; exact fac s j x
    uniq s m hm := by
      ext x
      exact ext fun j ↦ (congr($(hm j) x)).trans (fac s j x).symm }

/-- The forgetful functor from abelian groups to sets reflects limits of any size. -/
instance reflectsLimitsOfSize_forget : ReflectsLimitsOfSize.{w', w} (forget AddCommGrpCat.{v}) where
  reflectsLimitsOfShape := ⟨⟨fun hc ↦ ⟨isLimitOfForget hc⟩⟩⟩

end AddCommGrpCat

namespace ModuleCat

/-- The forgetful functor from modules over a small ring to abelian groups preserves limits of any
size. -/
instance preservesLimitsOfSize_forget₂_addCommGrpCat (R : Type u) [Ring R] [Small.{v} R] :
    PreservesLimitsOfSize.{w', w} (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) :=
  have : PreservesLimitsOfSize.{w', w}
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v} ⋙ forget AddCommGrpCat.{v}) :=
    inferInstanceAs (PreservesLimitsOfSize.{w', w} (forget (ModuleCat.{v} R)))
  preservesLimits_of_reflects_of_preserves _ (forget AddCommGrpCat.{v})

end ModuleCat
