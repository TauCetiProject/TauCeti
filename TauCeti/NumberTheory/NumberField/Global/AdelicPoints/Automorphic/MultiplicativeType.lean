/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.CuspForm
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.JointModule
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Solvable
import TauCeti.Algebra.AlgebraicGroup.Torus.SolvableRadical
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.MultiplicativeType

/-!
# Automorphic representations of tori

Let `T` be a smooth group of multiplicative type over a number field `K`, for instance a torus,
split or not. This file proves that the automorphic representations of `T`, which are the
irreducible admissible subquotients of the space of automorphic forms on `T(K) \ T(𝔸_K)`, are the
one-dimensional modules of the characters of `T(𝔸_K)` that are automorphic forms. Each comes from
exactly one such character, and it embeds in the space of automorphic forms with multiplicity one:
the space of joint homomorphisms from it to the automorphic forms is one-dimensional. This counts
embeddings, not occurrences as a subquotient.

The group `T(𝔸_K)` is commutative, so the point is that an automorphic form generates a
finite-dimensional space under `T(𝔸_{K,f})`. It is fixed by an open subgroup `J` of `T(𝔸_{K,f})`,
and `T(K) J` has finite index in `T(𝔸_{K,f})` by the finiteness of the class number of `T`.

A torus has no proper parabolic subgroup, so the condition on the constant terms in the definition
of a cusp form is empty: every automorphic form on a torus is a cusp form.

A character of `T(𝔸_K)` is an automorphic form exactly when it is trivial on `T(K)` and has moderate
growth (`TauCeti.AdelicPoints.AutomorphicData.characterUnit_mem_automorphicForms_iff`). For
`T = 𝔾ₘ` the second condition follows from the first, and the characters are the Hecke characters of
`K`: see `TauCeti.AdelicPoints.AutomorphicData.heckeCharacterEquiv`.

## Main results

In the namespace `TauCeti.AdelicPoints.AutomorphicData`:

* `isIrreducibleAdmissibleSubquotientOf_automorphicFormsAction_iff_of_multiplicativeType`: the
  automorphic representations of `T` are the characters of `T(𝔸_K)` that are automorphic forms.
* `multiplicity_automorphicFormsAction_eq_one_of_multiplicativeType`: every automorphic
  representation of `T` embeds in the space of automorphic forms with multiplicity one.
* `cuspForms_eq_automorphicForms_of_torus`: every automorphic form on a torus is a cusp form.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§4.3, 4.4 and 4.6.
-/

public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField ContDiff Manifold TensorProduct
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints.AutomorphicData

open PointTopology GKModule.CommutingAction adelicSmoothFunctions

universe u

variable {K : Type u} [Field K] [NumberField K] {T : FiniteTypeCommHopfAlgCat.{u, u} K}
  [Algebra.Smooth K T] {d : AutomorphicData K T}

section Representations

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

omit [Algebra.Smooth K T] in
/-- The finite components of the rational points of a group of multiplicative type have finite index
modulo every open subgroup, by the finiteness of the class number. -/
private theorem finiteIndex_map_snd_rationalSubgroup_sup
    (hT : multiplicativeTypeCommHopfAlgProperty K T)
    (J : OpenSubgroup (FiniteAdelicPoints (𝓞 K) K T)) :
    ((rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K T).map (MonoidHom.snd _ _) ⊔
      J).FiniteIndex := by
  rw [← (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K T).range_subtype, ← MonoidHom.range_comp,
    range_snd_comp_subtype_rationalSubgroupOfInfinitePlacesFinite]
  exact finiteIndex_range_finiteDiagonal_sup (𝓞 K) hT J.isOpen

variable {hd : ∃ C : Lie.ReductiveCartanDatum (infinitePointsModel K T)
    (∀ w, InfiniteLocalPoints K T w), C.fixedSubgroup = d.compactSubgroupAtInfinity}
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K T)
    (∀ w, InfiniteLocalPoints K T w)) W]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K T)
    (∀ w, InfiniteLocalPoints K T w)) W]
  {N : GKModule ((Lie.complexAd (infinitePointsModel K T) (∀ w, InfiniteLocalPoints K T w)).comp
    d.compactSubgroupAtInfinity.subtype) W}
  {B : N.CommutingAction (FiniteAdelicPoints (𝓞 K) K T)}

/-- **The automorphic representations of a group `T` of multiplicative type are its automorphic
characters.** A joint module is an irreducible admissible subquotient of the space of automorphic
forms on `T(K) \ T(𝔸_K)` exactly when it is the one-dimensional module of a smooth character of
`T(𝔸_K)` that is an automorphic form, and that character is unique. -/
theorem isIrreducibleAdmissibleSubquotientOf_automorphicFormsAction_iff_of_multiplicativeType
    (hT : multiplicativeTypeCommHopfAlgProperty K T) :
    B.IsIrreducibleAdmissibleSubquotientOf (d.automorphicFormsAction hd) ↔
      ∃! χ : smoothCharacters (infinitePointsModel K T) (∀ w, InfiniteLocalPoints K T w)
          (FiniteAdelicPoints (𝓞 K) K T),
        (characterUnit χ : smoothFunctions K T) ∈ d.automorphicForms ∧
          (ofCharacter (pairCharacter d.compactSubgroupAtInfinity.subtype χ)
            (finitePart χ)).IsEquivalent B := by
  have := hT.isCocomm
  simp only [characterUnit_mem_automorphicForms_iff, ← coe_groupHeight]
  exact isIrreducibleAdmissibleSubquotientOf_automorphicFormsAction_iff_existsUnique
    (finiteIndex_map_snd_rationalSubgroup_sup hT)

/-- **Multiplicity one for groups of multiplicative type**: every automorphic representation of `T`
embeds in the space of automorphic forms on `T(K) \ T(𝔸_K)` with multiplicity one, that is, the
joint intertwiners from it to the automorphic forms form a one-dimensional space. This counts
embeddings, not occurrences as a subquotient. -/
theorem multiplicity_automorphicFormsAction_eq_one_of_multiplicativeType
    (hT : multiplicativeTypeCommHopfAlgProperty K T)
    (hB : B.IsIrreducibleAdmissibleSubquotientOf (d.automorphicFormsAction hd)) :
    (d.automorphicFormsAction hd).multiplicity B = 1 := by
  have := hT.isCocomm
  exact multiplicity_automorphicFormsAction_eq_one_of_isIrreducibleAdmissibleSubquotientOf
    (finiteIndex_map_snd_rationalSubgroup_sup hT) hB

end Representations

variable (d) in
/-- **Every automorphic form on a torus is a cusp form**, because a torus has no proper parabolic
subgroup. -/
theorem cuspForms_eq_automorphicForms_of_torus (hT : torusCommHopfAlgProperty K T) :
    d.cuspForms = d.automorphicForms := by
  simp only [automorphicForms_def, compactSubgroupAtInfinity_def]
  exact d.cuspForms_eq_automorphicForms fun _ ↦
    (HopfIdeal.isParabolic_iff_eq_bot_of_solvableRadicalDefiningIdeal_eq_bot
      hT.solvableRadicalDefiningIdeal_eq_bot).1

end TauCeti.AdelicPoints.AutomorphicData
