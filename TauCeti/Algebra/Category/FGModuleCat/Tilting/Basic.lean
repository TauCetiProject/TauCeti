/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import TauCeti.Algebra.Category.FGModuleCat.MatlisDuality.Basic
public import TauCeti.Algebra.Category.FGModuleCat.Projective
public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.Length
import TauCeti.Algebra.Category.FGModuleCat.Generator.Basic
import TauCeti.CategoryTheory.Abelian.Injective.Dimension.Detection
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Detection
import TauCeti.CategoryTheory.Exact.ExtOrthogonal.AdditiveClosure

/-!
# Classical tilting and cotilting modules

A classical tilting module `T` has finite projective dimension, vanishing positive
self-Ext, and a finite coresolution of the regular left module by summands of finite
sums of `T`. These conditions depend only on the additive closure of `T`.

For each natural number `n`, the regular module admits such a coresolution of length
`n` exactly when the projective dimension of `T` is at most `n`. To deduce the dimension
bound from a coresolution, we use that every finitely generated projective belongs to
the additive closure of the regular module. Over an Artin algebra the dual statements
for cotilting use the Matlis dual of the regular right module as injective cogenerator.
The ground ring may lie in any universe provided it is small in the universe of the algebra.
The cotilting condition is independent of the injective envelope used to form this dual.

## References

* Y. Miyashita, *Tilting modules of finite projective dimension*, Mathematische
  Zeitschrift 193 (1986), 113–146, p. 113, conditions (1)–(3).
* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, Section 5.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.Abelian CategoryTheory.ObjectProperty Opposite TauCeti

universe u v

attribute [local instance] hasExt_of_enoughProjectives

variable {A : Type u} [Ring A] {T U : FGModuleCat.{u} A}

section Tilting

variable [IsNoetherianRing A]

/-- A classical tilting module, with no prescribed bound on its projective dimension. -/
structure IsClassicalTilting (T : FGModuleCat.{u} A) : Prop where
  /-- The projective dimension is finite. -/
  projectiveDimension_lt_top : projectiveDimension T < ⊤
  /-- All positive self-extensions vanish. -/
  selfExt : ∀ i : ℕ, Subsingleton (Ext.{u} T T (i + 1))
  /-- The regular left module has a finite coresolution by `add T`. -/
  coresolution : (additiveClosure T).op.hasFiniteResolution (op (of A A))

/-- A classical tilting module has a natural number bound on its projective dimension. -/
theorem IsClassicalTilting.exists_hasProjectiveDimensionLE (hT : T.IsClassicalTilting) :
    ∃ n, HasProjectiveDimensionLE T n :=
  (projectiveDimension_ne_top_iff T).1 hT.projectiveDimension_lt_top.ne

/-- The regular left module is a classical tilting module. -/
theorem isClassicalTilting_regular (A : Type u) [Ring A] [IsNoetherianRing A] :
    IsClassicalTilting (of A A) := by
  have : Projective (of A A) := projective_of_free A _
  exact ⟨lt_top_iff_ne_top.2 ((projectiveDimension_ne_top_iff _).2 ⟨0, inferInstance⟩),
    Ext.subsingleton_of_projective _ _,
    hasFiniteResolution.le _ (additiveClosure_self _)⟩

/-- Replacing a tilting module by another generator of its additive closure preserves
all three tilting conditions. -/
theorem IsClassicalTilting.of_additiveClosure_eq (hT : T.IsClassicalTilting)
    (h : additiveClosure T = additiveClosure U) : U.IsClassicalTilting := by
  refine ⟨lt_of_le_of_lt (projectiveDimension_le_of_additiveClosure
    (h.ge U (additiveClosure_self U))) hT.projectiveDimension_lt_top, ?_, ?_⟩
  · rw [← additiveClosure_le_positiveExtRightOrthogonal_iff, ← h]
    exact additiveClosure_le_positiveExtRightOrthogonal_iff.2 hT.selfExt
  · rw [← h]
    exact hT.coresolution

/-- The length bounds for an `add T`-coresolution of the regular module are exactly the
projective dimension bounds for the tilting module `T`. -/
theorem IsClassicalTilting.hasFiniteCoresolutionOfLength_iff (hT : T.IsClassicalTilting)
    (n : ℕ) :
    (additiveClosure T).op.hasFiniteResolutionOfLength n (op (of A A)) ↔
      HasProjectiveDimensionLE T n := by
  rw [hasFiniteCoresolutionOfLength_iff_forall_extRightOrthogonal _
    (additiveClosure_le_positiveExtRightOrthogonal_iff.2 hT.selfExt) hT.coresolution,
    hasProjectiveDimensionLE_iff_ext_eq_zero_of_projective.{u} hT.projectiveDimension_lt_top]
  constructor
  · intro h i hi P _ e
    have hA := extRightOrthogonal_additiveClosure_iff.1 (h i hi)
    exact extLeftOrthogonal_iff.1 (extLeftOrthogonal_additiveClosure_iff.2 hA)
      (additiveClosure_of_isGenerator_of_projective _ P) e
  · intro h i hi
    have : Projective (of A A) := projective_of_free A _
    exact extRightOrthogonal_additiveClosure_iff.2 (subsingleton_of_forall_eq 0 (h i hi _))

end Tilting

section Cotilting

variable {R : Type v} [CommRing R] [IsArtinianRing R] [Small.{u} R]
  [Algebra R A] [Module.Finite R A] {E : Type u} [AddCommGroup E] [Module R E]
  {f : R ⧸ Ring.jacobson R →ₗ[R] E}

/-- A classical cotilting module over an Artin algebra. The injective envelope of the
semisimple quotient of the ground ring fixes the Matlis duality. -/
structure IsClassicalCotilting (T : FGModuleCat.{u} A) (hf : IsInjectiveEnvelope f) : Prop where
  /-- The injective dimension is finite. -/
  injectiveDimension_lt_top : letI := IsArtinianRing.of_finite R A
                              injectiveDimension T < ⊤
  /-- All positive self-extensions vanish. -/
  selfExt : letI := IsArtinianRing.of_finite R A
            ∀ i : ℕ, Subsingleton (Ext.{u} T T (i + 1))
  /-- The dual of the regular right module has a finite resolution by `add T`. -/
  resolution : (additiveClosure T).hasFiniteResolution hf.fgModuleCatMatlisDualRegular

/-- Changing the injective envelope of `R ⧸ Ring.jacobson R` preserves cotilting.
An isomorphism of the envelopes induces an isomorphism of the dual regular modules. -/
theorem IsClassicalCotilting.iff_of_isInjectiveEnvelope
    {E' : Type u} [AddCommGroup E'] [Module R E'] {f' : R ⧸ Ring.jacobson R →ₗ[R] E'}
    (hf : IsInjectiveEnvelope f) (hf' : IsInjectiveEnvelope f') :
    T.IsClassicalCotilting hf ↔ T.IsClassicalCotilting hf' := by
  obtain ⟨e, -⟩ := hf.exists_linearEquiv hf'
  let d := MatlisDual.congrCoeffOp (A := A) (N := Aᵐᵒᵖ) e
  let i : hf.fgModuleCatMatlisDualRegular (A := A) ≅ hf'.fgModuleCatMatlisDualRegular :=
    (ModuleCat.isFG A).isoMk ((hf.fgModuleCatMatlisDualRegularEquiv.trans d).trans
      hf'.fgModuleCatMatlisDualRegularEquiv.symm).toModuleIso
  have h := (additiveClosure T).hasFiniteResolution.prop_iff_of_iso i
  exact ⟨fun t ↦ ⟨t.injectiveDimension_lt_top, t.selfExt, h.mp t.resolution⟩,
    fun t ↦ ⟨t.injectiveDimension_lt_top, t.selfExt, h.mpr t.resolution⟩⟩

variable {hf : IsInjectiveEnvelope f}

/-- A classical cotilting module has a natural number bound on its injective dimension. -/
theorem IsClassicalCotilting.exists_hasInjectiveDimensionLE (hT : T.IsClassicalCotilting hf) :
    letI := IsArtinianRing.of_finite R A
    ∃ n, HasInjectiveDimensionLE T n := by
  have := IsArtinianRing.of_finite R A
  exact (injectiveDimension_ne_top_iff T).1 hT.injectiveDimension_lt_top.ne

/-- The Matlis dual of the regular right module is a classical cotilting module. -/
theorem isClassicalCotilting_matlisDualRegular (hf : IsInjectiveEnvelope f) :
    IsClassicalCotilting (hf.fgModuleCatMatlisDualRegular (A := A)) hf := by
  have := IsArtinianRing.of_finite R A
  exact ⟨lt_top_iff_ne_top.2 ((injectiveDimension_ne_top_iff _).2 ⟨0, inferInstance⟩),
    Ext.subsingleton_of_injective _ _,
    hasFiniteResolution.le _ (additiveClosure_self _)⟩

/-- The cotilting conditions depend only on the additive closure of the module. -/
theorem IsClassicalCotilting.of_additiveClosure_eq (hT : T.IsClassicalCotilting hf)
    (h : additiveClosure T = additiveClosure U) : U.IsClassicalCotilting hf := by
  have := IsArtinianRing.of_finite R A
  refine ⟨lt_of_le_of_lt (injectiveDimension_le_of_additiveClosure
    (h.ge U (additiveClosure_self U))) hT.injectiveDimension_lt_top, ?_, ?_⟩
  · rw [← additiveClosure_le_positiveExtLeftOrthogonal_iff, ← h]
    exact additiveClosure_le_positiveExtLeftOrthogonal_iff.2 hT.selfExt
  · rw [← h]
    exact hT.resolution

/-- The length bounds for an `add T`-resolution of the dual regular module are exactly
the injective dimension bounds for the cotilting module `T`. -/
theorem IsClassicalCotilting.hasFiniteResolutionOfLength_iff
    (hT : T.IsClassicalCotilting hf) (n : ℕ) :
    letI := IsArtinianRing.of_finite R A
    (additiveClosure T).hasFiniteResolutionOfLength n hf.fgModuleCatMatlisDualRegular ↔
      HasInjectiveDimensionLE T n := by
  have := IsArtinianRing.of_finite R A
  have := EnoughInjectives.of_equivalence (hf.fgModuleCatMatlisDuality (A := A)).rightOp.functor
  rw [hasFiniteResolutionOfLength_iff_forall_extLeftOrthogonal _
    (additiveClosure_le_positiveExtLeftOrthogonal_iff.2 hT.selfExt) hT.resolution,
    hasInjectiveDimensionLE_iff_ext_eq_zero_of_injective.{u} hT.injectiveDimension_lt_top]
  constructor
  · intro he i hi I _ e
    have hA := extLeftOrthogonal_additiveClosure_iff.1 (he i hi)
    exact extRightOrthogonal_iff.1 (extRightOrthogonal_additiveClosure_iff.2 hA)
      (hf.additiveClosure_fgModuleCatMatlisDualRegular_of_injective I) e
  · intro he i hi
    exact extLeftOrthogonal_additiveClosure_iff.2 (subsingleton_of_forall_eq 0 (he i hi _))

end Cotilting

end FGModuleCat
