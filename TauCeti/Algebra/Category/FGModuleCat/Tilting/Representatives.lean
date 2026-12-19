/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Tilting.Basic
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Representatives
public import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
import TauCeti.CategoryTheory.Exact.ExtOrthogonal.AdditiveClosure

/-!
# Basic representatives of tilting and cotilting modules

Deleting repeated indecomposable summands preserves the additive closure and hence both
positive Ext perpendiculars. The basic summand has the same projective or injective dimension
as the original module, including when that dimension is zero.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.Abelian TauCeti

universe u v

variable {A : Type u} [Ring A] {T : FGModuleCat.{u} A}

/-- A tilting module in a Krull-Schmidt category of finite modules has a basic tilting summand
of the same projective dimension generating the same additive subcategory. -/
theorem IsClassicalTilting.exists_isBasicObject [IsNoetherianRing A]
    [IsKrullSchmidt (FGModuleCat.{u} A)]
    (hT : T.IsClassicalTilting) :
    ∃ U : FGModuleCat.{u} A, IsBasicObject U ∧ Nonempty (Retract U T) ∧
      U.IsClassicalTilting ∧ additiveClosure T = additiveClosure U ∧
      projectiveDimension U = projectiveDimension T := by
  obtain ⟨U, hU, hret, he⟩ := exists_isBasicObject_retract T
  refine ⟨U, hU, hret, hT.of_additiveClosure_eq he, he, le_antisymm ?_ ?_⟩
  · exact projectiveDimension_le_of_additiveClosure (he.symm ▸ additiveClosure_self U)
  · exact projectiveDimension_le_of_additiveClosure (he ▸ additiveClosure_self T)

variable {R : Type v} [CommRing R] [IsArtinianRing R] [Small.{u} R]
  [Algebra R A] [Module.Finite R A] {E : Type u} [AddCommGroup E] [Module R E]
  {f : R ⧸ Ring.jacobson R →ₗ[R] E} {hf : IsInjectiveEnvelope f}

/-- A cotilting module over an Artin algebra has a basic cotilting summand
of the same injective dimension generating the same additive subcategory. -/
theorem IsClassicalCotilting.exists_isBasicObject (hT : T.IsClassicalCotilting hf) :
    letI := IsArtinianRing.of_finite R A
    ∃ U : FGModuleCat.{u} A, IsBasicObject U ∧ Nonempty (Retract U T) ∧
      U.IsClassicalCotilting hf ∧ additiveClosure T = additiveClosure U ∧
      injectiveDimension U = injectiveDimension T := by
  have := IsArtinianRing.of_finite R A
  obtain ⟨U, hU, hret, he⟩ := exists_isBasicObject_retract T
  refine ⟨U, hU, hret, hT.of_additiveClosure_eq he, he, le_antisymm ?_ ?_⟩
  · exact injectiveDimension_le_of_additiveClosure (he.symm ▸ additiveClosure_self U)
  · exact injectiveDimension_le_of_additiveClosure (he ▸ additiveClosure_self T)

end FGModuleCat
