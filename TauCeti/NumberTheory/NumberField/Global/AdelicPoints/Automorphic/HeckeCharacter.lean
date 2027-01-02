/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Smooth
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.JointModule
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.MultiplicativeGroup
import TauCeti.Logic.Function.Basic
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.CartanDatum
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.MultiplicativeType
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.RealReductive
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TotallyDisconnected
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Automorphic representations of `GL₁` are Hecke characters

Let `K` be a number field. The adelic points of `𝔾ₘ = GL₁` are the ideles of `K`, and the rational
points are the principal ideles. So the continuous characters of `𝔾ₘ(𝔸_K)` that are trivial on
`𝔾ₘ(K)` are the Hecke characters of `K`. This file proves that the automorphic representations of
`GL₁`, which are the irreducible admissible subquotients of the space of automorphic forms on
`𝔾ₘ(K) \ 𝔾ₘ(𝔸_K)`, are exactly the one-dimensional modules of the Hecke characters, and that
different Hecke characters give different representations.

No growth condition on the character is needed: the absolute value of a Hecke character is a power
of the idele norm, which has moderate growth. The `(𝔤, K_∞)`-module structure on the automorphic
forms requires that `K_∞` is the fixed subgroup of a Cartan involution of `∏_w K_wˣ`. This holds for
every choice of `K_∞`, since the groups `K_wˣ` are real reductive.

## Main definitions

* `TauCeti.AdelicPoints.AutomorphicData.heckeCharacterEquiv`: the bijection between the Hecke
  characters of `K` and the one-dimensional automorphic representations of `GL₁`, which are given by
  a character of the pair `(𝔤, K_∞)` and a character of the finite ideles.

## Main results

* `TauCeti.AdelicPoints.mem_range_heckeCharacterComp_groupLikeT_iff`: the Hecke characters are the
  smooth characters of `𝔾ₘ(𝔸_K)` that are trivial on `𝔾ₘ(K)`.
* `isIrreducibleAdmissibleSubquotientOf_automorphicFormsAction_iff_existsUnique_heckeCharacter`, in
  the namespace `TauCeti.AdelicPoints.AutomorphicData`: every automorphic representation of `GL₁` is
  the one-dimensional module of a unique Hecke character.

Each of them has multiplicity one in the space of automorphic forms, by
`multiplicity_automorphicFormsAction_ofCharacter_heckeCharacterComp_eq_one`, in the same namespace.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§4.3 and 4.6.
-/

public section

noncomputable section

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields TauCeti.MultiplicativeGroup
open scoped LaurentPolynomial NumberField ContDiff Manifold TensorProduct
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

open PointTopology

section

variable {K : Type*} [Field K] [NumberField K]

/-- The smooth character of `𝔾ₘ(𝔸_K)` defined by a Hecke character `η` takes the value `η(x)` at the
point with idele `x`. -/
theorem heckeCharacterComp_groupLikeT_infinitePlacesFiniteContinuousMulEquiv (η : HeckeCharacter K)
    (x : AdelicPoints (𝓞 K) K K[T;T⁻¹]) :
    ((groupLikeT K).heckeCharacterComp η).val
        (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K K[T;T⁻¹] x) =
      η (pointsMulEquiv x : IdeleGroup (𝓞 K) K) := by
  rw [GroupLike.heckeCharacterComp_apply, ContinuousMulEquiv.symm_apply_apply,
    characterValue_groupLikeT]

/-- A Hecke character is determined by the smooth character of `𝔾ₘ(𝔸_K)` it defines. -/
theorem heckeCharacterComp_groupLikeT_injective :
    Function.Injective (groupLikeT K).heckeCharacterComp := by
  intro η η' h
  refine ContinuousMonoidHom.ext fun c ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨y, rfl⟩ := (pointsMulEquiv (R := K) (A := AdeleRing (𝓞 K) K)).surjective x
  rw [← heckeCharacterComp_groupLikeT_infinitePlacesFiniteContinuousMulEquiv, h,
    heckeCharacterComp_groupLikeT_infinitePlacesFiniteContinuousMulEquiv]

/-- **The Hecke characters are the smooth characters of `𝔾ₘ(𝔸_K)` that are trivial on `𝔾ₘ(K)`.** -/
theorem mem_range_heckeCharacterComp_groupLikeT_iff
    {χ : adelicSmoothFunctions.smoothCharacters (infinitePointsModel K K[T;T⁻¹])
      (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) (FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹])} :
    χ ∈ (groupLikeT K).heckeCharacterComp.range ↔
      rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K K[T;T⁻¹] ≤ χ.val.ker := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨η, rfl⟩
    exact (groupLikeT K).rationalSubgroupOfInfinitePlacesFinite_le_ker_heckeCharacterComp η
  let e := infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K K[T;T⁻¹]
  let p := pointsContinuousMulEquiv K (AdeleRing (𝓞 K) K)
  have hχ : Continuous χ.val :=
    adelicSmoothFunctions.mem_smoothCharacters_iff_continuous.1 χ.property
  let ψ : IdeleGroup (𝓞 K) K →ₜ* ℂˣ :=
    ⟨χ.val.comp (p.symm.trans e).toMonoidHom, hχ.comp (p.symm.trans e).continuous⟩
  have hψ (x) : ψ (pointsMulEquiv x) = χ.val (e x) := by
    rw [← pointsContinuousMulEquiv_apply]
    exact congrArg (fun y ↦ χ.val (e y)) (p.symm_apply_apply x)
  have hker : IdeleGroup.principalSubgroup (𝓞 K) K ≤ ψ.ker := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨γ, rfl⟩ := (pointsMulEquiv (R := K) (A := K)).surjective u
    rw [← pointsMulEquiv_diagonal]
    exact MonoidHom.mem_ker.2 <| (hψ _).trans <| MonoidHom.mem_ker.1 <|
      h (infinitePlacesFiniteContinuousMulEquiv_diagonal_mem γ)
  refine ⟨ContinuousMonoidHom.quotientLift ψ _ hker, Subtype.ext (MonoidHom.ext fun q ↦ ?_)⟩
  obtain ⟨x, rfl⟩ := e.surjective q
  rw [heckeCharacterComp_groupLikeT_infinitePlacesFiniteContinuousMulEquiv,
    ContinuousMonoidHom.quotientLift_mk, hψ]

end

namespace AutomorphicData

open GKModule GKModule.CommutingAction adelicSmoothFunctions

universe u
variable {K : Type u} [Field K] [NumberField K] (d : AutomorphicData K K[T;T⁻¹])

/-- For `𝔾ₘ` every choice of the maximal compact subgroup `K_∞` of `∏_w K_wˣ` is the fixed subgroup
of a reductive Cartan datum. -/
theorem exists_reductiveCartanDatum_fixedSubgroup_eq_multiplicativeGroup :
    ∃ C : Lie.ReductiveCartanDatum (infinitePointsModel K K[T;T⁻¹])
      (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w), C.fixedSubgroup = d.compactSubgroupAtInfinity :=
  d.exists_reductiveCartanDatum_fixedSubgroup_eq
    isRealReductive_infiniteLocalPoints_multiplicativeGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The automorphic representations of `GL₁` are the Hecke characters.** A joint module is an
irreducible admissible subquotient of the space of automorphic forms on `Kˣ \ 𝔸_Kˣ` exactly when it
is the one-dimensional module of a Hecke character of `K`, and the Hecke character is unique. -/
theorem isIrreducibleAdmissibleSubquotientOf_automorphicFormsAction_iff_existsUnique_heckeCharacter
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K K[T;T⁻¹])
      (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w)) W]
    [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K K[T;T⁻¹])
      (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w)) W]
    {N : GKModule ((Lie.complexAd (infinitePointsModel K K[T;T⁻¹])
      (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w)).comp d.compactSubgroupAtInfinity.subtype) W}
    {B : N.CommutingAction (FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹])} :
    B.IsIrreducibleAdmissibleSubquotientOf (d.automorphicFormsAction
        d.exists_reductiveCartanDatum_fixedSubgroup_eq_multiplicativeGroup) ↔
      ∃! η : HeckeCharacter K,
        (ofCharacter (pairCharacter d.compactSubgroupAtInfinity.subtype
          ((groupLikeT K).heckeCharacterComp η))
            (finitePart ((groupLikeT K).heckeCharacterComp η))).IsEquivalent B := by
  refine (isIrreducibleAdmissibleSubquotientOf_automorphicFormsAction_iff_of_multiplicativeType
    (T := .of K K[T;T⁻¹])
    (splitTorusCommHopfAlgProperty_laurentPolynomial K).torus.multiplicativeType).trans ?_
  refine (heckeCharacterComp_groupLikeT_injective.existsUnique_iff_of_forall_mem_range
    fun χ hχ ↦ mem_range_heckeCharacterComp_groupLikeT_iff.2
      (characterUnit_mem_automorphicForms_iff.1 hχ.1).1).trans ?_
  simp only [characterUnit_heckeCharacterComp_mem_automorphicForms, true_and]

/-- A character of the pair `(𝔤, K_∞)` and a character of the finite adelic points of `𝔾ₘ` define an
automorphic representation of `GL₁` exactly when they are the archimedean and the finite part of a
Hecke character. -/
theorem isIrreducibleAdmissibleSubquotientOf_ofCharacter_automorphicFormsAction_iff_exists
    {ψ : PairCharacter ((Lie.complexAd (infinitePointsModel K K[T;T⁻¹])
      (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w)).comp d.compactSubgroupAtInfinity.subtype)}
    {φ : FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹] →* ℂˣ} :
    (ofCharacter ψ φ).IsIrreducibleAdmissibleSubquotientOf (d.automorphicFormsAction
        d.exists_reductiveCartanDatum_fixedSubgroup_eq_multiplicativeGroup) ↔
      ∃ η : HeckeCharacter K, pairCharacter d.compactSubgroupAtInfinity.subtype
          ((groupLikeT K).heckeCharacterComp η) = ψ ∧
        finitePart ((groupLikeT K).heckeCharacterComp η) = φ := by
  constructor
  · rw [isIrreducibleAdmissibleSubquotientOf_automorphicFormsAction_iff_existsUnique_heckeCharacter]
    rintro ⟨η, hη, -⟩
    exact ⟨η, isEquivalent_ofCharacter_ofCharacter_iff.1 hη⟩
  · rintro ⟨η, rfl, rfl⟩
    exact
      d.isIrreducibleAdmissibleSubquotientOf_ofCharacter_heckeCharacterComp_automorphicFormsAction
        _ _ η

/-- A Hecke character is determined by its archimedean part, as a character of the pair
`(𝔤, K_∞)`, and its finite part. -/
theorem pairCharacter_prod_finitePart_comp_heckeCharacterComp_injective :
    Function.Injective (((pairCharacter (I := infinitePointsModel K K[T;T⁻¹])
      (D := FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹]) d.compactSubgroupAtInfinity.subtype).prod
        finitePart).comp (groupLikeT K).heckeCharacterComp) := by
  rw [MonoidHom.coe_comp]
  refine (pairCharacter_prod_finitePart_injective ?_).comp heckeCharacterComp_groupLikeT_injective
  obtain ⟨C, hC⟩ := d.exists_reductiveCartanDatum_fixedSubgroup_eq_multiplicativeGroup
  rw [Subgroup.range_subtype, ← hC]
  exact C.connectedComponentOfOne_sup_fixedSubgroup_eq_top

/-- **Hecke characters and automorphic representations of `GL₁`.** The Hecke characters of `K`
correspond to the one-dimensional joint modules that are automorphic representations of `GL₁`, given
by a character of the pair `(𝔤, K_∞)` and a character of the finite adelic points. By
`isIrreducibleAdmissibleSubquotientOf_automorphicFormsAction_iff_existsUnique_heckeCharacter` every
automorphic representation of `GL₁` is equivalent to one of these. -/
def heckeCharacterEquiv : HeckeCharacter K ≃
    {p : PairCharacter ((Lie.complexAd (infinitePointsModel K K[T;T⁻¹])
        (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w)).comp d.compactSubgroupAtInfinity.subtype) ×
          (FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹] →* ℂˣ) //
      (ofCharacter p.1 p.2).IsIrreducibleAdmissibleSubquotientOf (d.automorphicFormsAction
        d.exists_reductiveCartanDatum_fixedSubgroup_eq_multiplicativeGroup)} :=
  (Equiv.ofInjective _ d.pairCharacter_prod_finitePart_comp_heckeCharacterComp_injective).trans <|
    Equiv.subtypeEquivRight fun _ ↦ .symm <|
      d.isIrreducibleAdmissibleSubquotientOf_ofCharacter_automorphicFormsAction_iff_exists.trans <|
        exists_congr fun η ↦ by
          rw [Prod.ext_iff, MonoidHom.comp_apply, MonoidHom.prod_apply]

/-- The archimedean part of the automorphic representation of a Hecke character. -/
@[simp]
theorem heckeCharacterEquiv_apply_fst (η : HeckeCharacter K) :
    (d.heckeCharacterEquiv η).val.1 = pairCharacter d.compactSubgroupAtInfinity.subtype
      ((groupLikeT K).heckeCharacterComp η) :=
  (rfl)

/-- The finite part of the automorphic representation of a Hecke character `η` is the finite part of
`η`, as a character of the finite ideles. -/
@[simp]
theorem heckeCharacterEquiv_apply_snd (η : HeckeCharacter K)
    (t : FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹]) :
    (d.heckeCharacterEquiv η).val.2 t = η.finitePart (pointsMulEquiv t) := by
  rw [← characterValue_groupLikeT, ← GroupLike.finitePart_heckeCharacterComp]
  -- by definition the second component is the finite part of the smooth character of `η`
  rfl

end AutomorphicData

end TauCeti.AdelicPoints
