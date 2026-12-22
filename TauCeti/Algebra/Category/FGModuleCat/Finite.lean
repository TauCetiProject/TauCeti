/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import TauCeti.CategoryTheory.Linear.Finite.Basic
import TauCeti.Algebra.Category.FGModuleCat.Generator.Basic
import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.Algebra.Category.ModuleCat.Algebra

/-!
# Finiteness of the category of finitely generated modules

Over a finite-dimensional algebra, the regular module is a projective separator with
finite-dimensional morphism spaces into every finitely generated module. This gives
the finite linear category structure on `FGModuleCat`.
-/

public section

open scoped ModuleCat.Algebra

universe v

namespace TauCeti

/-- Finitely generated modules over a finite-dimensional algebra form a finite category. -/
theorem isFiniteLinear_fgModuleCat (k : Type*) [Field k] (A : Type v) [Ring A] [Algebra k A]
    [FiniteDimensional k A] :
    letI : IsNoetherianRing A := isNoetherian_of_tower k inferInstance
    IsFiniteLinear k (FGModuleCat.{v} A) := by
  have : IsNoetherianRing A := isNoetherian_of_tower k inferInstance
  exact isFiniteLinear_iff_exists_projective_separator.mpr
    ⟨FGModuleCat.of A A, FGModuleCat.projective_of_free A _, FGModuleCat.isSeparator A,
      fun _ ↦ inferInstance⟩

end TauCeti
