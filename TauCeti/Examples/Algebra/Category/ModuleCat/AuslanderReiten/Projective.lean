/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Category.ModuleCat.Projective
import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Formula

/-!
# Tests: the Auslander–Reiten formula at a projective module

For a finitely generated projective module `X`, both sides of the Auslander–Reiten formula
`(A/ℐ)(N, τX) ≅ D Ext¹(X, N)` (`ModuleCat.auslanderReitenFormula`) vanish, for every module `N`
and every finite projective presentation of `X`. The `Ext¹` side vanishes since `X` is projective.
The stable `Hom` side vanishes by the formula; for the presentation `0 → X → X` it vanishes
directly, since then `τX = D Tr X = 0`.
-/

namespace TauCeti

open CategoryTheory ModuleCat

universe u v w

variable (R : Type u) {A : Type v} (E : Type w) [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup E] [Module R E] [Module.Injective R E] [Small.{w} R]
  (X N : ModuleCat.{max v w} A) [Module.Finite A X] [Module.Projective A X]

/-- `Ext¹(X, N)` vanishes for a projective module `X`. -/
example : Subsingleton ((ExactStructure.abelian _).Ext1 X N) :=
  ExactStructure.subsingleton_ext1_of_isProjective
    ((ExactStructure.abelian_isProjective_iff X).2 inferInstance) N

/-- Hence, by the Auslander–Reiten formula, `Hom(N, τX)` modulo injectives vanishes, whatever
finite projective presentation of `X` computes `τX`. -/
example (P : FiniteProjectivePresentation X) :
    Subsingleton ((ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj N ⟶
      (ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj
        (matlisDualTranspose R E P)) := by
  have := ExactStructure.subsingleton_ext1_of_isProjective
    ((ExactStructure.abelian_isProjective_iff X).2 inferInstance) N
  exact (auslanderReitenFormula R E P N).toEquiv.subsingleton

/-- For the presentation `0 → X → X` the stable `Hom` side vanishes directly: `τX` is zero. -/
example :
    Subsingleton ((ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj N ⟶
      (ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj
        (matlisDualTranspose R E (FiniteProjectivePresentation.ofProjective X))) :=
  ⟨((ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.map_isZero
    (ModuleCat.isZero_of_subsingleton _)).eq_of_tgt⟩

end TauCeti
