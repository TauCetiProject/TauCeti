/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Category.ModuleCat.Projective
import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.DualFormula
import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Formula

/-!
# Tests: the Auslander–Reiten formula at a projective module

For a finitely generated projective module `X`, both sides of the Auslander–Reiten formula
`(A/ℐ)(N, τX) ≅ D Ext¹(X, N)` (`ModuleCat.auslanderReitenFormula`) vanish, for every module `N`
and every finite projective presentation of `X`. `Ext¹(X, N)` vanishes since `X` is projective.
The stable `Hom` side vanishes by the formula; for the presentation `0 → X → X` it vanishes
directly, since then `τX = D Tr X = 0`.

Over an Artin algebra, both sides of the second formula `Ext¹(X, N) ≅ D (Mod A / 𝒫)(τ⁻ N, X)`
(`TauCeti.ext1EquivDualStableHom`) vanish too: the stable `Hom` side vanishes directly, since `X`
is zero modulo projectives.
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

section Second

variable {R : Type v} [CommRing R] {A : Type u} [Ring A] [Algebra R A] {E : Type v}
  [AddCommGroup E] [Module R E] [Module.Injective R E] [IsArtinianRing R] [Module.Finite R A]
  (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1)
  (X : ModuleCat.{max u v} A) [Module.Projective A X]
  (N : FinitelyGeneratedInjectiveStableModule.{u, max u v} A)

/-- In the second formula, `Ext¹(X, N)` vanishes for a projective module `X`. -/
example : Subsingleton ((ExactStructure.abelian _).Ext1 X N.obj.as) :=
  ExactStructure.subsingleton_ext1_of_isProjective
    ((ExactStructure.abelian_isProjective_iff X).2 inferInstance) _

/-- In the second formula, `Hom(τ⁻ N, X)` modulo projectives vanishes for a projective module
`X`, since `X` is zero modulo projectives. -/
example :
    Subsingleton ((((stableTranslateEquivalence R A E hE).inverse.obj N).obj ⟶
      (ExactStructure.abelian _).projectiveStableFunctor.obj X)) :=
  ⟨(((ExactStructure.abelian _).isZero_projectiveStableFunctor_obj_iff X).2
    ((ExactStructure.abelian_isProjective_iff X).2 inferInstance)).eq_of_tgt⟩

end Second

end TauCeti
