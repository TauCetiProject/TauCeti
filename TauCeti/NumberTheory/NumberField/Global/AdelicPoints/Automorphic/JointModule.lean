/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Character
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.CuspForm
public import TauCeti.RepresentationTheory.Automorphic.JointModule

/-!
# Automorphic representations of the adelic points of a reductive group

Let `G` be a smooth affine group over a number field `K`, with the choices of an `AutomorphicData`,
in particular a maximal compact subgroup `K_∞` of `G(K_∞) = ∏_w G(K_w)`. Suppose that `K_∞` is the
fixed subgroup of a reductive Cartan datum on `G(K_∞)`. Then the space of automorphic forms on
`G(K) \ G(𝔸_K)` is a `(𝔤, K_∞)`-module with a commuting action of `G(𝔸_{K,f})`, and the cusp forms
are a jointly stable subspace. An *automorphic representation* of `G` is an irreducible admissible
subquotient of the first module, and a *cuspidal* one is an irreducible admissible subquotient of
the second:

* `B.IsIrreducibleAdmissibleSubquotientOf (d.automorphicFormsAction hd)`,
* `B.IsIrreducibleAdmissibleSubquotientOf (d.cuspFormsAction hd)`.

The Cartan datum is used only to know that derivatives of automorphic forms are automorphic forms;
the modules do not depend on it.

Every Hecke character `η` of `K` and every character `χ : G → 𝔾ₘ` over `K` define the
one-dimensional automorphic representation `η ∘ χ`, and twisting by it permutes the automorphic
representations.

## Main definitions

In the namespace `TauCeti.AdelicPoints.AutomorphicData`:

* `automorphicFormsGKSubmodule`, `automorphicFormsAction`: the joint module of automorphic forms.
* `cuspFormsGKSubmodule`, `cuspFormsAction`: the joint module of cusp forms.

## Main results

In the namespace `TauCeti.AdelicPoints.AutomorphicData`:

* `isIrreducibleAdmissibleSubquotientOf_of_cuspFormsAction`: cuspidal
  representations are automorphic.
* `isIrreducibleAdmissibleSubquotientOf_twist_heckeCharacterComp_iff`: twisting by `η ∘ χ` preserves
  automorphic representations.
* `isIrreducibleAdmissibleSubquotientOf_ofCharacter_heckeCharacterComp`,
  `multiplicity_ofCharacter_heckeCharacterComp_eq_one`: `η ∘ χ` is an automorphic representation, of
  multiplicity one.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§4.2–4.6.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.CommHopfAlgCat TauCeti.GlobalNumberFields
open TauCeti.GKModule.CommutingAction
open scoped ContDiff Manifold NumberField.InfinitePlace.Completion TensorProduct

universe u

namespace TauCeti.AdelicPoints.AutomorphicData

variable {K : Type u} [Field K] [NumberField K] {G : FiniteTypeCommHopfAlgCat.{u, u} K}
  [Algebra.Smooth K G]

local notation "I" => infinitePointsModel K G
local notation "Gf" => FiniteAdelicPoints (𝓞 K) K G
local notation "Γ" => rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K G

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {d : AutomorphicData K G}
  (hd : ∃ C : Lie.ReductiveCartanDatum (infinitePointsModel K G) (∀ w, InfiniteLocalPoints K G w),
    C.fixedSubgroup = d.compactSubgroupAtInfinity)

/-- **The `(𝔤, K_∞)`-module of automorphic forms on `G(K) \ G(𝔸_K)`.** -/
def automorphicFormsGKSubmodule :
    GKSubmodule (adelicSmoothFunctions.kFiniteModule I Gf d.compactSubgroupAtInfinity.subtype) :=
  adelicSmoothFunctions.automorphicFormsGKSubmodule hd d.groupHeight Γ

/-- **The joint module of automorphic forms on `G(K) \ G(𝔸_K)`**: the action of `G(𝔸_{K,f})` by
right translation on the `(𝔤, K_∞)`-module of automorphic forms. Its irreducible admissible
subquotients are the automorphic representations of `G`. -/
def automorphicFormsAction :
    ((adelicSmoothFunctions.kFiniteModule I Gf d.compactSubgroupAtInfinity.subtype).submodule
      (automorphicFormsGKSubmodule hd)).CommutingAction Gf :=
  adelicSmoothFunctions.automorphicFormsAction hd d.groupHeight Γ

/-- **The `(𝔤, K_∞)`-module of cusp forms on `G(K) \ G(𝔸_K)`.** -/
def cuspFormsGKSubmodule :
    GKSubmodule (adelicSmoothFunctions.kFiniteModule I Gf d.compactSubgroupAtInfinity.subtype) :=
  adelicSmoothFunctions.cuspFormsGKSubmodule hd d.groupHeight Γ
    fun P : {P : HopfIdeal K G // HopfIdeal.IsParabolic K G.obj P ∧ P ≠ ⊥} ↦
      unipotentRadicalPointsOfInfinitePlacesFinite P.val

/-- **The joint module of cusp forms on `G(K) \ G(𝔸_K)`**: the action of `G(𝔸_{K,f})` by right
translation on the `(𝔤, K_∞)`-module of cusp forms. For connected reductive `G`, its irreducible
admissible subquotients are the cuspidal automorphic representations. -/
def cuspFormsAction :
    ((adelicSmoothFunctions.kFiniteModule I Gf d.compactSubgroupAtInfinity.subtype).submodule
      (cuspFormsGKSubmodule hd)).CommutingAction Gf :=
  adelicSmoothFunctions.cuspFormsAction hd d.groupHeight Γ
    fun P : {P : HopfIdeal K G // HopfIdeal.IsParabolic K G.obj P ∧ P ≠ ⊥} ↦
      unipotentRadicalPointsOfInfinitePlacesFinite P.val

variable {hd}

@[simp]
theorem mem_automorphicFormsGKSubmodule
    {f : adelicSmoothFunctions.kFiniteFunctions I Gf d.compactSubgroupAtInfinity.subtype} :
    f ∈ automorphicFormsGKSubmodule hd ↔ f.val ∈ d.automorphicForms := by
  rw [mem_automorphicForms, automorphicFormsGKSubmodule,
    adelicSmoothFunctions.mem_automorphicFormsGKSubmodule, coe_groupHeight]

@[simp]
theorem mem_cuspFormsGKSubmodule
    {f : adelicSmoothFunctions.kFiniteFunctions I Gf d.compactSubgroupAtInfinity.subtype} :
    f ∈ cuspFormsGKSubmodule hd ↔ f.val ∈ d.cuspForms := by
  rw [cuspForms_def, ← compactSubgroupAtInfinity_def, adelicSmoothFunctions.mem_cuspForms,
    cuspFormsGKSubmodule, adelicSmoothFunctions.mem_cuspFormsGKSubmodule, coe_groupHeight]

/-- The action of `G(𝔸_{K,f})` on automorphic forms is right translation. -/
theorem realization_automorphicFormsAction_ρ (t : Gf)
    (f : (automorphicFormsGKSubmodule hd).toLieSubmodule) :
    adelicSmoothFunctions.realization _ ((automorphicFormsAction hd).ρ t f) =
      adelicSmoothFunctions.finiteRightTranslate I (∀ w, InfiniteLocalPoints K G w) Gf t
        (adelicSmoothFunctions.realization (automorphicFormsGKSubmodule hd) f) :=
  adelicSmoothFunctions.realization_automorphicFormsAction_ρ t f

/-- The action of `G(𝔸_{K,f})` on cusp forms is right translation. -/
theorem realization_cuspFormsAction_ρ (t : Gf)
    (f : (cuspFormsGKSubmodule hd).toLieSubmodule) :
    adelicSmoothFunctions.realization _ ((cuspFormsAction hd).ρ t f) =
      adelicSmoothFunctions.finiteRightTranslate I (∀ w, InfiniteLocalPoints K G w) Gf t
        (adelicSmoothFunctions.realization (cuspFormsGKSubmodule hd) f) :=
  adelicSmoothFunctions.realization_cuspFormsAction_ρ t f

/-- Every automorphic form is fixed by an open subgroup of `G(𝔸_{K,f})`. -/
instance isSmooth_automorphicFormsAction : (automorphicFormsAction hd).ρ.IsSmooth :=
  adelicSmoothFunctions.isSmooth_automorphicFormsAction

/-- Every cusp form is fixed by an open subgroup of `G(𝔸_{K,f})`. -/
instance isSmooth_cuspFormsAction : (cuspFormsAction hd).ρ.IsSmooth :=
  adelicSmoothFunctions.isSmooth_cuspFormsAction

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K G)
    (∀ w, InfiniteLocalPoints K G w)) W]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K G)
    (∀ w, InfiniteLocalPoints K G w)) W]
  {P : GKModule ((Lie.complexAd (infinitePointsModel K G) (∀ w, InfiniteLocalPoints K G w)).comp
    d.compactSubgroupAtInfinity.subtype) W}
  {B : P.CommutingAction (FiniteAdelicPoints (𝓞 K) K G)}

/-- **Cuspidal representations are automorphic.** -/
theorem isIrreducibleAdmissibleSubquotientOf_of_cuspFormsAction
    (h : B.IsIrreducibleAdmissibleSubquotientOf (cuspFormsAction hd)) :
    B.IsIrreducibleAdmissibleSubquotientOf (automorphicFormsAction hd) :=
  adelicSmoothFunctions.isIrreducibleAdmissibleSubquotientOf_of_cuspFormsAction h

variable (χ : GroupLike K G) (η : HeckeCharacter K)

/-- **Twisting by a Hecke character preserves automorphic representations.** For a character
`χ : G → 𝔾ₘ` over `K` and a Hecke character `η`, the twist of `B` by `η ∘ χ` is an automorphic
representation exactly when `B` is one. -/
theorem isIrreducibleAdmissibleSubquotientOf_twist_heckeCharacterComp_iff :
    IsIrreducibleAdmissibleSubquotientOf
        (B.twist (adelicSmoothFunctions.pairCharacter _ (χ.heckeCharacterComp η))
          (adelicSmoothFunctions.finitePart (χ.heckeCharacterComp η)))
        (automorphicFormsAction hd) ↔
      B.IsIrreducibleAdmissibleSubquotientOf (automorphicFormsAction hd) :=
  adelicSmoothFunctions.isIrreducibleAdmissibleSubquotientOf_automorphicFormsAction_twist_iff
    (χ.rationalSubgroupOfInfinitePlacesFinite_le_ker_heckeCharacterComp η)
    (d.coe_groupHeight ▸ d.hasModerateGrowth_heckeCharacterComp χ η)

/-- **A Hecke character composed with a rational character of `G` is an automorphic
representation.** -/
theorem isIrreducibleAdmissibleSubquotientOf_ofCharacter_heckeCharacterComp :
    IsIrreducibleAdmissibleSubquotientOf
      (ofCharacter (adelicSmoothFunctions.pairCharacter d.compactSubgroupAtInfinity.subtype
        (χ.heckeCharacterComp η)) (adelicSmoothFunctions.finitePart (χ.heckeCharacterComp η)))
      (automorphicFormsAction hd) :=
  adelicSmoothFunctions.isIrreducibleAdmissibleSubquotientOf_automorphicFormsAction_ofCharacter
    (χ.rationalSubgroupOfInfinitePlacesFinite_le_ker_heckeCharacterComp η)
    (d.coe_groupHeight ▸ d.hasModerateGrowth_heckeCharacterComp χ η)

/-- **The automorphic representation `η ∘ χ` occurs once** in the space of automorphic forms. -/
theorem multiplicity_ofCharacter_heckeCharacterComp_eq_one :
    (automorphicFormsAction hd).multiplicity
      (ofCharacter (adelicSmoothFunctions.pairCharacter d.compactSubgroupAtInfinity.subtype
        (χ.heckeCharacterComp η))
          (adelicSmoothFunctions.finitePart (χ.heckeCharacterComp η))) = 1 :=
  adelicSmoothFunctions.multiplicity_automorphicFormsAction_ofCharacter_eq_one
    (χ.rationalSubgroupOfInfinitePlacesFinite_le_ker_heckeCharacterComp η)
    (d.coe_groupHeight ▸ d.hasModerateGrowth_heckeCharacterComp χ η)

end TauCeti.AdelicPoints.AutomorphicData
