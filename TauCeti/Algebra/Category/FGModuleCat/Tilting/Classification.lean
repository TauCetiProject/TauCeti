/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Tilting.Correspondence
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Representatives
import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
import TauCeti.CategoryTheory.Exact.ExtOrthogonal.AdditiveClosure

/-!
# The Auslander–Reiten correspondence on basic isomorphism classes

The double perpendicular sends basic tilting modules of projective dimension at most
`n`, up to isomorphism, bijectively to contravariantly finite resolving subcategories
of the same bound. The dual correspondence uses basic cotilting modules and coresolving
subcategories. Both maps factor through the additive classes of the modules.

## References

* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, Theorem 5.5.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.Abelian CategoryTheory.ObjectProperty TauCeti

universe u v

attribute [local instance] hasExt_of_enoughProjectives

variable {A : Type u} [Ring A]

section Tilting

variable (R : Type v) [CommRing R] [IsArtinianRing R] [Algebra R A] [Module.Finite R A]

/-- The bounded Auslander–Reiten correspondence on isomorphism classes of
basic tilting modules. The skeleton identifies modules precisely up to isomorphism. -/
theorem bijOn_positiveExtLeftOrthogonal_positiveExtRightOrthogonal_basic_tilting (n : ℕ) :
    letI := IsArtinianRing.of_finite R A
    Set.BijOn (fun X : Skeleton (FGModuleCat.{u} A) ↦
        (additiveClosure ((fromSkeleton _).obj X)).positiveExtRightOrthogonal.{u}
          |>.positiveExtLeftOrthogonal.{u})
      {X | let T := (fromSkeleton _).obj X
           IsBasicObject T ∧ T.IsClassicalTilting ∧ HasProjectiveDimensionLE T n}
      {P | P.IsARResolving ∧ P.IsContravariantlyFinite ∧
        ∀ X, P X → HasProjectiveDimensionLE X n} := by
  have := IsArtinianRing.of_finite R A
  have hb := bijOn_additiveClosure_of_isBasicObject
    (fun T : FGModuleCat.{u} A ↦ T.IsClassicalTilting ∧ HasProjectiveDimensionLE T n)
    (by
      rintro T U ⟨hT, hd⟩ he
      exact ⟨hT.of_additiveClosure_eq he,
        hasProjectiveDimensionLE_of_additiveClosure hd U (he.symm ▸ additiveClosure_self U)⟩)
  simp only [and_assoc] at hb
  exact (bijOn_positiveExtLeftOrthogonal_positiveExtRightOrthogonal_additiveClosure_tilting
    (A := A) R n).comp hb

end Tilting

section Cotilting

variable {R : Type v} [CommRing R] [IsArtinianRing R] [Small.{u} R]
  [Algebra R A] [Module.Finite R A]
  {E : Type u} [AddCommGroup E] [Module R E] {f : R ⧸ Ring.jacobson R →ₗ[R] E}
  (hf : IsInjectiveEnvelope f)

/-- The dual bounded correspondence on isomorphism classes of basic cotilting modules. -/
theorem bijOn_positiveExtRightOrthogonal_positiveExtLeftOrthogonal_basic_cotilting (n : ℕ) :
    letI := IsArtinianRing.of_finite R A
    Set.BijOn (fun X : Skeleton (FGModuleCat.{u} A) ↦
        (additiveClosure ((fromSkeleton _).obj X)).positiveExtLeftOrthogonal.{u}
          |>.positiveExtRightOrthogonal.{u})
      {X | let T := (fromSkeleton _).obj X
           IsBasicObject T ∧ T.IsClassicalCotilting hf ∧ HasInjectiveDimensionLE T n}
      {P | P.IsARCoresolving ∧ P.IsCovariantlyFinite ∧
        ∀ X, P X → HasInjectiveDimensionLE X n} := by
  have := IsArtinianRing.of_finite R A
  have hb := bijOn_additiveClosure_of_isBasicObject
    (fun T : FGModuleCat.{u} A ↦ T.IsClassicalCotilting hf ∧ HasInjectiveDimensionLE T n)
    (by
      rintro T U ⟨hT, hd⟩ he
      exact ⟨hT.of_additiveClosure_eq he,
        hasInjectiveDimensionLE_of_additiveClosure hd U (he.symm ▸ additiveClosure_self U)⟩)
  simp only [and_assoc] at hb
  exact (bijOn_positiveExtRightOrthogonal_positiveExtLeftOrthogonal_additiveClosure_cotilting
    (A := A) hf n).comp hb

end Cotilting

end FGModuleCat
