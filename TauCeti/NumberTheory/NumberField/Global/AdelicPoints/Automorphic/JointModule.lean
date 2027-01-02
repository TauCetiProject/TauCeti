/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Character
public import TauCeti.RepresentationTheory.Automorphic.JointModule

/-!
# The joint module of automorphic forms on the adelic points of a group

Let `G = Spec H` be a smooth affine group over a number field `K`, let `K_∞` be the maximal compact
subgroup of `∏_w G(K_w)` in an `AutomorphicData`, and let `𝔤` be the complexified Lie algebra of
`∏_w G(K_w)`. The automorphic forms on `G(K) \ G(𝔸_K)` are stable under `𝔤`, under `K_∞` and under
`G(𝔸_{K,f})`, if `K_∞` is the fixed subgroup of the Cartan involution of a reductive Cartan datum on
`∏_w G(K_w)`.

The existence of such a datum is a hypothesis here. It expresses that `∏_w G(K_w)` is a real
reductive Lie group with `K_∞` as the fixed subgroup of a Cartan involution. This is the situation
intended for reductive `G`, for which the existence is not proved here. The hypothesis does not
imply that `G` is reductive: for the additive group over `ℚ` it holds with the involution `x ↦ -x`
of `ℝ`. For reductive `G`, the irreducible admissible subquotients of the resulting
`(𝔤, K_∞)`-module with its commuting action of `G(𝔸_{K,f})` are the automorphic representations of
`G`.

Multiplication by a Hecke character composed with a character of `G` over `K` permutes the
automorphic forms, so twisting by it preserves the irreducible admissible subquotients. Its
one-dimensional representation is itself such a subquotient. It occurs exactly once as a submodule,
that is, the space of joint homomorphisms from it to the automorphic forms is one-dimensional; this
does not count its occurrences as a subquotient. For the trivial representation see
`TauCeti.adelicSmoothFunctions.multiplicity_automorphicFormsAction_eq_one_of_isTrivial`.

## Main definitions

* `TauCeti.AdelicPoints.AutomorphicData.HasReductiveCartanDatum`: the condition that `K_∞` is the
  fixed subgroup of a reductive Cartan datum.
* `TauCeti.AdelicPoints.AutomorphicData.automorphicFormsGKSubmodule`: the automorphic forms as a
  `(𝔤, K_∞)`-module.
* `TauCeti.AdelicPoints.AutomorphicData.automorphicFormsAction`: the commuting action of
  `G(𝔸_{K,f})`.

## Main results

* `TauCeti.AdelicPoints.AutomorphicData.representation_mem_automorphicForms`: the enveloping algebra
  preserves automorphic forms.
* `isIrreducibleAdmissibleSubquotientOf_automorphicFormsAction_height_change`, in the namespace
  `TauCeti.AdelicPoints.AutomorphicData`: the irreducible admissible subquotients do not depend on
  the closed immersion defining the height.
* `isIrreducibleAdmissibleSubquotientOf_twist_heckeCharacterComp_automorphicFormsAction_iff`, in the
  same namespace: invariance under twisting by Hecke characters.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§4.2, 4.3 and 4.6.
-/

public section

noncomputable section

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open scoped NumberField ContDiff Manifold TensorProduct
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints.AutomorphicData

open PointTopology GKModule.CommutingAction adelicSmoothFunctions

universe u
variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H] (d : AutomorphicData K H)

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The condition on the maximal compact subgroup at infinity** under which the automorphic forms
are a module for the Lie algebra: the chosen subgroup `K_∞` of `∏_w G(K_w)` is the fixed subgroup of
a reductive Cartan datum. -/
abbrev HasReductiveCartanDatum : Prop :=
  ∃ C : Lie.ReductiveCartanDatum (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w),
    C.fixedSubgroup = d.compactSubgroupAtInfinity

variable (hd : ∃ C : Lie.ReductiveCartanDatum (infinitePointsModel K H)
    (∀ w, InfiniteLocalPoints K H w), C.fixedSubgroup = d.compactSubgroupAtInfinity)

section EnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

include hd in
variable {d} in
/-- **The enveloping algebra preserves the automorphic forms on `G(K) \ G(𝔸_K)`.** -/
theorem representation_mem_automorphicForms {f : smoothFunctions K H} (hf : f ∈ d.automorphicForms)
    (u : UniversalEnvelopingAlgebra ℂ
      (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))) :
    UniversalEnvelopingAlgebra.representation ℂ _ (smoothFunctions K H) u f ∈
      d.automorphicForms := by
  rw [mem_automorphicForms, ← coe_groupHeight] at hf ⊢
  exact IsAutomorphicForm.representation hd hf u

end EnvelopingAlgebra

/-- **The automorphic forms on `G(K) \ G(𝔸_K)` as a `(𝔤, K_∞)`-module**, by right differentiation
and right translation. -/
abbrev automorphicFormsGKSubmodule :
    GKSubmodule (kFiniteModule (infinitePointsModel K H) (FiniteAdelicPoints (𝓞 K) K H)
      d.compactSubgroupAtInfinity.subtype) :=
  adelicSmoothFunctions.automorphicFormsGKSubmodule hd d.groupHeight
    (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H)

theorem mem_automorphicFormsGKSubmodule_iff_mem_automorphicForms
    {f : kFiniteFunctions (infinitePointsModel K H) (FiniteAdelicPoints (𝓞 K) K H)
      d.compactSubgroupAtInfinity.subtype} :
    f ∈ d.automorphicFormsGKSubmodule hd ↔ f.val ∈ d.automorphicForms := by
  rw [adelicSmoothFunctions.mem_automorphicFormsGKSubmodule, coe_groupHeight, mem_automorphicForms]

/-- **The joint module of automorphic forms on `G(K) \ G(𝔸_K)`**: the action of `G(𝔸_{K,f})` by
right translation on the `(𝔤, K_∞)`-module of automorphic forms. -/
abbrev automorphicFormsAction :
    ((kFiniteModule (infinitePointsModel K H) (FiniteAdelicPoints (𝓞 K) K H)
      d.compactSubgroupAtInfinity.subtype).submodule
        (d.automorphicFormsGKSubmodule hd)).CommutingAction (FiniteAdelicPoints (𝓞 K) K H) :=
  adelicSmoothFunctions.automorphicFormsAction hd d.groupHeight
    (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H)

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K H)
    (∀ w, InfiniteLocalPoints K H w)) W]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K H)
    (∀ w, InfiniteLocalPoints K H w)) W]
  {N : GKModule ((Lie.complexAd (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w)).comp
    d.compactSubgroupAtInfinity.subtype) W}
  {B : N.CommutingAction (FiniteAdelicPoints (𝓞 K) K H)}

/-- **Independence of the matrix embedding**: the irreducible admissible subquotients of the space
of automorphic forms do not change when the height is replaced by that of other data `d'`. -/
theorem isIrreducibleAdmissibleSubquotientOf_automorphicFormsAction_height_change
    (d' : AutomorphicData K H) :
    B.IsIrreducibleAdmissibleSubquotientOf (d.automorphicFormsAction hd) ↔
      B.IsIrreducibleAdmissibleSubquotientOf
        (adelicSmoothFunctions.automorphicFormsAction hd d'.groupHeight
          (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H)) :=
  adelicSmoothFunctions.isIrreducibleAdmissibleSubquotientOf_automorphicFormsAction_height_change
    (by simpa using d'.hasModerateGrowth_height d) (by simpa using d.hasModerateGrowth_height d')

variable (χ : GroupLike K H) (η : HeckeCharacter K)

/-- **Twisting by a Hecke character** `η`, composed with a character `χ` of `G` over `K`, preserves
the irreducible admissible subquotients of the space of automorphic forms. -/
theorem isIrreducibleAdmissibleSubquotientOf_twist_heckeCharacterComp_automorphicFormsAction_iff :
    (B.twist (pairCharacter d.compactSubgroupAtInfinity.subtype (χ.heckeCharacterComp η))
        (finitePart (χ.heckeCharacterComp η))).IsIrreducibleAdmissibleSubquotientOf
          (d.automorphicFormsAction hd) ↔
      B.IsIrreducibleAdmissibleSubquotientOf (d.automorphicFormsAction hd) :=
  isIrreducibleAdmissibleSubquotientOf_automorphicFormsAction_twist_iff
    (χ.rationalSubgroupOfInfinitePlacesFinite_le_ker_heckeCharacterComp η)
    (by simpa only [coe_groupHeight] using d.hasModerateGrowth_heckeCharacterComp χ η)

/-- **A Hecke character composed with a character of `G` is an automorphic representation**: its
one-dimensional joint module is an irreducible admissible subquotient of the space of automorphic
forms. -/
theorem isIrreducibleAdmissibleSubquotientOf_ofCharacter_heckeCharacterComp_automorphicFormsAction :
    (ofCharacter (pairCharacter d.compactSubgroupAtInfinity.subtype (χ.heckeCharacterComp η))
      (finitePart (χ.heckeCharacterComp η))).IsIrreducibleAdmissibleSubquotientOf
        (d.automorphicFormsAction hd) :=
  isIrreducibleAdmissibleSubquotientOf_automorphicFormsAction_ofCharacter
    (χ.rationalSubgroupOfInfinitePlacesFinite_le_ker_heckeCharacterComp η)
    (by simpa only [coe_groupHeight] using d.hasModerateGrowth_heckeCharacterComp χ η)

/-- A Hecke character composed with a character of `G` has multiplicity one in the space of
automorphic forms. -/
theorem multiplicity_automorphicFormsAction_ofCharacter_heckeCharacterComp_eq_one :
    (d.automorphicFormsAction hd).multiplicity
      (ofCharacter (pairCharacter d.compactSubgroupAtInfinity.subtype (χ.heckeCharacterComp η))
        (finitePart (χ.heckeCharacterComp η))) = 1 :=
  multiplicity_automorphicFormsAction_ofCharacter_eq_one
    (χ.rationalSubgroupOfInfinitePlacesFinite_le_ker_heckeCharacterComp η)
    (by simpa only [coe_groupHeight] using d.hasModerateGrowth_heckeCharacterComp χ η)

end TauCeti.AdelicPoints.AutomorphicData
