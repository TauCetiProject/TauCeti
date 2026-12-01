/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.Sequence
public import TauCeti.CategoryTheory.Exact.YonedaExt.AuslanderReitenDuality
import TauCeti.Algebra.Category.FGModuleCat.Ext.FiniteLength
import TauCeti.CategoryTheory.Exact.YonedaExt.Abelian.Basic
import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt

/-!
# Auslander–Reiten duality on finitely generated modules over Artin algebras

For an Artin algebra `A` over a commutative Artinian ring `R`, the category of finitely generated
left `A`-modules has Auslander–Reiten duality for its abelian exact structure. The coefficient
module can be an injective hull of `R ⧸ J(R)`. The specialization of
`ExactStructure.nonempty_auslanderReitenDuality` uses almost-split sequences and
`FGModuleCat.isFiniteLength_ext1`, the Artin-algebra case of
`FGModuleCat.isFiniteLength_ext1_of_isFiniteLength`, which follows from projective presentations
in this category.

For a duality with injective coefficients `Q` satisfying
`length_R Hom_R(R/𝔪, Q) = 1` for every maximal ideal `𝔪`, its translate on an indecomposable
module agrees in the injectively stable category with the dual of the minimal
transpose using the same `Q`
(`TauCeti.ExactStructure.AuslanderReitenDuality.nonempty_iso_quotientFunctor_obj_arTranslate`).
For a nonprojective module the comparison uses
`ExactStructure.AuslanderReitenDuality.isoTranslateOfIsAlmostSplit` and
`FGModuleCat.exists_isAlmostSplit_arTranslate` to identify both with the starting term of an
almost-split sequence. For a projective module no almost-split sequence ends there, and both
sides are zero objects of the injectively stable category. Unlike the existence theorem, this
comparison takes `Q` in the universe of `R`, and modules in a universe containing those of `R`
and `A`.

## References

* O. Iyama, H. Nakaoka, Y. Palu, *Auslander–Reiten theory in extriangulated categories*,
  arXiv:1805.03776v3, Theorem 3.6, over a field.
* H. Enomoto, *Classifications of exact structures and Cohen–Macaulay-finite algebras*,
  arXiv:1705.02163v4, Theorem A.9, over a complete local Noetherian ring.
* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge University Press (1995), Theorem V.1.15, for the almost-split sequences.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped ModuleCat.Algebra

namespace FGModuleCat

universe u v w x

variable {R : Type u} {A : Type v} [CommRing R] [IsArtinianRing R] [Ring A] [Algebra R A]
  [Module.Finite R A]

variable (R) {Q : Type x} [AddCommGroup Q] [Module R Q] [Module.Injective R Q] [Small.{x} R] in
/-- The abelian exact structure on the finitely generated left modules over an Artin algebra has
Auslander–Reiten duality with coefficients in any injective `R`-module `Q` such that
`Hom_R(R ⧸ 𝔪, Q)` has length one for every maximal ideal `𝔪` of `R`. -/
theorem nonempty_auslanderReitenDuality [Small.{w} A]
    (hQ : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] Q) = 1) :
    letI : IsArtinianRing A := IsArtinianRing.of_finite R A
    Nonempty ((ExactStructure.abelian (FGModuleCat.{w} A)).AuslanderReitenDuality R Q) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  refine (ExactStructure.abelian (FGModuleCat.{w} A)).nonempty_auslanderReitenDuality R Q hQ
    (fun Z W ↦ FGModuleCat.isFiniteLength_ext1 R Z W) ?_ ?_
  · intro Z hZ hP
    obtain ⟨X, Y, i, p, h, hS⟩ := exists_isAlmostSplit R Z hZ
      ((ExactStructure.abelian_isProjective_iff Z).not.mp hP)
    exact ⟨X, ShortComplex.toExtensionOfShortExact _ hS.shortExact,
      by rwa [ShortComplex.toExtensionOfShortExact_shortComplex]⟩
  · intro T hT hI
    obtain ⟨Y, Z, i, p, h, hS⟩ := exists_isAlmostSplit_of_not_injective R T hT
      ((ExactStructure.abelian_isInjective_iff T).not.mp hI)
    exact ⟨Z, ShortComplex.toExtensionOfShortExact _ hS.shortExact,
      by rwa [ShortComplex.toExtensionOfShortExact_shortComplex]⟩

end FGModuleCat

namespace TauCeti.ExactStructure.AuslanderReitenDuality

open _root_.FGModuleCat

universe u v w

variable {R : Type u} {A : Type v} [CommRing R] [IsArtinianRing R] [Ring A] [Algebra R A]
  [Module.Finite R A] [IsNoetherianRing A]
  {Q : Type u} [AddCommGroup Q] [Module R Q] [Module.Injective R Q]

/-- On an indecomposable module, an Auslander–Reiten duality with injective coefficients `Q`
satisfying `length_R Hom_R(R/𝔪, Q) = 1` for every maximal ideal `𝔪` has translate isomorphic in
the injectively stable category to the minimal transpose dualized with the same `Q`. For a
projective module both sides are zero objects. Here `Q` lies in the universe of `R`, and the
modules lie in a universe containing those of `R` and `A`. -/
theorem nonempty_iso_quotientFunctor_obj_arTranslate
    (D : (ExactStructure.abelian (FGModuleCat.{max u v w} A)).AuslanderReitenDuality R Q)
    (hQ : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] Q) = 1)
    {Z : FGModuleCat.{max u v w} A} (hZ : Indecomposable Z) :
    letI : Module.Finite R Q := finite_of_forall_isMaximal hQ
    let E := ExactStructure.abelian (FGModuleCat.{max u v w} A)
    Nonempty (E.injectivelyTrivialIdeal.quotientFunctor.obj (arTranslate R Q Z) ≅
      D.functor.obj (E.projectivelyTrivialIdeal.quotientFunctor.obj Z)) := by
  have : Module.Finite R Q := finite_of_forall_isMaximal hQ
  let E := ExactStructure.abelian (FGModuleCat.{max u v w} A)
  by_cases hP : Projective Z
  · -- Both sides vanish: `D Tr` of a projective module is injective, hence zero in the
    -- injectively stable category, and a projective object is zero in the projectively stable
    -- category.
    have := D.isEquivalence
    exact ⟨((E.isZero_injectivelyTrivialIdeal_quotientFunctor_obj_iff _).mpr
      ((ExactStructure.abelian_isInjective_iff _).mpr
        ((injective_arTranslate_iff R Q hQ Z).mpr hP))).iso
      (D.functor.map_isZero ((E.isZero_projectivelyTrivialIdeal_quotientFunctor_obj_iff Z).mpr
        ((ExactStructure.abelian_isProjective_iff Z).mpr hP)))⟩
  obtain ⟨Y, i, p, h, hS⟩ := exists_isAlmostSplit_arTranslate R Q hQ Z hZ hP
  have hfin (W : FGModuleCat.{max u v w} A) : IsFiniteLength R (E.Ext1 Z W) :=
    FGModuleCat.isFiniteLength_ext1 R Z W
  exact ⟨D.isoTranslateOfIsAlmostSplit hQ hfin
    ((ShortComplex.mk i p h).toExtensionOfShortExact hS.shortExact)
    (by rwa [ShortComplex.toExtensionOfShortExact_shortComplex])⟩

end TauCeti.ExactStructure.AuslanderReitenDuality
