/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Tilting.Perpendicular
import TauCeti.Algebra.Category.FGModuleCat.Approximation.AdditiveClosure
import TauCeti.Algebra.Category.FGModuleCat.Approximation.Tilting
import TauCeti.Algebra.Category.FGModuleCat.MatlisDuality.Injective
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.CategoryTheory.Exact.ExtOrthogonal.AdditiveClosure
import TauCeti.RingTheory.Artinian.Subalgebra

/-!
# The bounded Auslander–Reiten correspondence

For an Artin algebra, taking the double Ext perpendicular identifies tilting additive
classes of projective dimension at most `n` with contravariantly finite resolving
subcategories of the same bound. Dually, cotilting additive classes of injective
dimension at most `n` correspond to covariantly finite coresolving subcategories
of the same bound.

All object properties and dimensions are computed in `FGModuleCat`. Working with additive
closures avoids choosing representatives or multiplicities of indecomposable summands.

## References

* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, Theorem 5.5.
* O. Iyama and X. Zhang, *Tilting modules over Auslander–Gorenstein algebras*,
  Pacific Journal of Mathematics 298 (2019), 399–416, Theorem 2.1.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.Abelian CategoryTheory.ObjectProperty Opposite TauCeti

universe u v

attribute [local instance] hasExt_of_enoughProjectives

variable {A : Type u} [Ring A]

section Tilting

variable (R : Type v) [CommRing R] [IsArtinianRing R] [Algebra R A] [Module.Finite R A]

/-- The bounded Auslander–Reiten correspondence for tilting modules. The double
perpendicular bijects their additive classes with contravariantly finite resolving
subcategories of the same projective dimension bound. -/
theorem bijOn_positiveExtRightOrthogonal_positiveExtLeftOrthogonal_additiveClosure_tilting
    (n : ℕ) :
    letI := IsArtinianRing.of_finite R A
    Set.BijOn (fun Q : ObjectProperty (FGModuleCat.{u} A) ↦
        Q.positiveExtRightOrthogonal.{u}.positiveExtLeftOrthogonal.{u})
      {Q | ∃ T : FGModuleCat.{u} A, T.IsClassicalTilting ∧
        HasProjectiveDimensionLE T n ∧ Q = additiveClosure T}
      {P | P.IsARResolving ∧ P.IsContravariantlyFinite ∧
        ∀ X, P X → HasProjectiveDimensionLE X n} := by
  have := IsArtinianRing.of_finite R A
  -- The centre lives in the universe of A even when the coefficient ring is larger.
  let C := Subalgebra.center R A
  have : Module.Finite C A := Subalgebra.finite_centerAlgebra_of_finite
  have := TauCeti.FGModuleCat.enoughInjectives_of_artinAlgebra.{u, u, u} C A
  have ha (T : FGModuleCat.{u} A) :=
    (isFunctoriallyFinite_iff.1 (isFunctoriallyFinite_additiveClosure R T)).1
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨T, hT, hd, rfl⟩
    have h := hT.isCompleteHereditaryCotorsionPair (ha T)
    exact ⟨h.isARResolving, h.isContravariantlyFinite,
      fun _ hX ↦ ((additiveClosure T).positiveExtRightOrthogonal.{u})
        |>.hasProjectiveDimensionLE_of_hasFiniteCoresolutionOfLength.{u}
          ((additiveClosure T)
            |>.hasFiniteCoresolutionOfLength_positiveExtRightOrthogonal.{u}
              IsARCoresolving.exists_mono (hasProjectiveDimensionLE_of_additiveClosure hd)) hX⟩
  · apply Set.LeftInvOn.injOn (f₁' := fun P : ObjectProperty (FGModuleCat.{u} A) ↦
      P ⊓ P.positiveExtRightOrthogonal.{u})
    rintro _ ⟨T, hT, -, rfl⟩
    exact (congrArg (fun Q ↦ _ ⊓ Q)
      (hT.isCompleteHereditaryCotorsionPair (ha T)).positiveExtRightOrthogonal_eq).trans
        (hT.inf_eq_additiveClosure (ha T))
  · rintro P ⟨hP, hfin, hd⟩
    obtain ⟨T, hdim, hext, hres, -, heq⟩ :=
      exists_tilting_of_isARResolving.{v, u, u, u} R P hfin hd
    have : Projective (of A A) := projective_of_free A _
    refine ⟨additiveClosure T, ⟨T, ⟨?_, hext, ?_⟩, hdim, rfl⟩, heq⟩
    · exact lt_top_iff_ne_top.2 ((projectiveDimension_ne_top_iff T).2 ⟨n, hdim⟩)
    · exact hasFiniteResolutionOfLength.le_hasFiniteResolution _ (hres _ inferInstance)

end Tilting

section Cotilting

variable {R : Type v} [CommRing R] [IsArtinianRing R] [Small.{u} R]
  [Algebra R A] [Module.Finite R A]
  {E : Type u} [AddCommGroup E] [Module R E] {f : R ⧸ Ring.jacobson R →ₗ[R] E}
  (hf : IsInjectiveEnvelope f)

/-- The bounded Auslander–Reiten correspondence for cotilting modules. The double
perpendicular bijects their additive classes with covariantly finite coresolving
subcategories of the same injective dimension bound. -/
theorem bijOn_positiveExtLeftOrthogonal_positiveExtRightOrthogonal_additiveClosure_cotilting
    (n : ℕ) :
    letI := IsArtinianRing.of_finite R A
    Set.BijOn (fun Q : ObjectProperty (FGModuleCat.{u} A) ↦
        Q.positiveExtLeftOrthogonal.{u}.positiveExtRightOrthogonal.{u})
      {Q | ∃ T : FGModuleCat.{u} A, T.IsClassicalCotilting hf ∧
        HasInjectiveDimensionLE T n ∧ Q = additiveClosure T}
      {P | P.IsARCoresolving ∧ P.IsCovariantlyFinite ∧
        ∀ X, P X → HasInjectiveDimensionLE X n} := by
  have := IsArtinianRing.of_finite R A
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨T, hT, hd, rfl⟩
    have h := hT.isCompleteHereditaryCotorsionPair
    exact ⟨h.isARCoresolving, h.isCovariantlyFinite,
      fun _ hX ↦ ((additiveClosure T).positiveExtLeftOrthogonal.{u})
        |>.hasInjectiveDimensionLE_of_hasFiniteResolutionOfLength.{u}
          ((additiveClosure T)
            |>.hasFiniteResolutionOfLength_positiveExtLeftOrthogonal.{u}
              IsARResolving.exists_epi (hasInjectiveDimensionLE_of_additiveClosure hd)) hX⟩
  · apply Set.LeftInvOn.injOn (f₁' := fun P : ObjectProperty (FGModuleCat.{u} A) ↦
      P ⊓ P.positiveExtLeftOrthogonal.{u})
    rintro _ ⟨T, hT, -, rfl⟩
    exact (congrArg (fun Q ↦ _ ⊓ Q)
      hT.isCompleteHereditaryCotorsionPair.positiveExtLeftOrthogonal_eq).trans
        hT.inf_eq_additiveClosure
  · rintro P ⟨hP, hfin, hd⟩
    obtain ⟨T, hdim, hext, hres, -, heq⟩ :=
      exists_cotilting_of_isARCoresolving.{v, u, u, u} R P hfin hd
    refine ⟨additiveClosure T, ⟨T, ⟨?_, hext, ?_⟩, hdim, rfl⟩, heq⟩
    · exact lt_top_iff_ne_top.2 ((injectiveDimension_ne_top_iff T).2 ⟨n, hdim⟩)
    · exact hasFiniteResolutionOfLength.le_hasFiniteResolution _ (hres _ inferInstance)

end Cotilting

end FGModuleCat
