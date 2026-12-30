/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# The forgetful functor on modules reflects limits of any size

A cone of `R`-modules whose underlying cone of sets is a limit cone is a limit cone: the maps
induced on underlying sets are linear, because this can be tested on the legs. No bound on the size
of the index category is needed, whereas Mathlib's `ModuleCat.forget_reflectsLimits`, deduced from
the existence of limits, only covers index categories in the universe of the modules. For instance,
a presheaf of `R`-modules on a large site is a sheaf as soon as its underlying presheaf of sets is
one.

## Main declarations

* `ModuleCat.reflectsLimitsOfSize_forget`: the forgetful functor from `R`-modules to sets reflects
  limits of any size.
-/

public section

universe w w' v u

open CategoryTheory Limits

namespace ModuleCat

/-- The forgetful functor from modules to sets reflects limits, indexed by categories of any
size. -/
instance reflectsLimitsOfSize_forget {R : Type u} [Ring R] :
    ReflectsLimitsOfSize.{w, w'} (forget (ModuleCat.{v} R)) where
  reflectsLimitsOfShape {J _} := ⟨fun {F} ↦ ⟨fun {c} hc ↦ by
    -- Elements of the limit are equal when all their projections are.
    have hext {x y : c.pt} (h : ∀ j, (c.π.app j).hom x = (c.π.app j).hom y) : x = y :=
      Concrete.isLimit_ext _ hc x y h
    have hfac (s : Cone F) (j : J) (x : s.pt) :
        (c.π.app j).hom (hc.lift ((forget (ModuleCat.{v} R)).mapCone s) x) = (s.π.app j).hom x :=
      ConcreteCategory.congr_hom (hc.fac ((forget (ModuleCat.{v} R)).mapCone s) j) x
    exact ⟨.ofFaithful (forget (ModuleCat.{v} R)) hc
      (fun s ↦ ofHom
        { toFun := hc.lift ((forget (ModuleCat.{v} R)).mapCone s)
          map_add' _ _ := hext fun j ↦ by simp [hfac]
          map_smul' _ _ := hext fun j ↦ by simp [hfac] })
      fun _ ↦ rfl⟩⟩⟩

end ModuleCat
