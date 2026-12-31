/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Module.FinitePresentation
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Module.FinitePresentation

/-!
# Finite presentation along finite flags

Every conflation of modules is short exact, so extension closure of finitely
presented modules applies to flags for any exact structure on the module category.
-/

public section

open CategoryTheory

namespace TauCeti.ExactStructure

universe v

/-- A module with a finite flag of finitely presented factors is finitely presented. -/
theorem hasFiniteFlag.finitePresentation {R : Type*} [Ring R]
    {E : ExactStructure (ModuleCat.{v} R)} {P : ObjectProperty (ModuleCat.{v} R)}
    {M : ModuleCat.{v} R} (hM : E.hasFiniteFlag P M)
    (hP : ∀ X, P X → Module.FinitePresentation R X) : Module.FinitePresentation R M := by
  refine hM.induction_on (motive := fun X : ModuleCat.{v} R ↦ Module.FinitePresentation R X) ?_ ?_
  · intro Z hZ
    have := ModuleCat.isZero_iff_subsingleton.mp hZ
    infer_instance
  · intro S hS h₁ h₃
    have := hP _ h₃
    have hs := E.shortExact_of_conflation hS
    exact Module.FinitePresentation.of_exact hs.moduleCat_injective_f
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hs.exact)
      hs.moduleCat_surjective_g

end TauCeti.ExactStructure
