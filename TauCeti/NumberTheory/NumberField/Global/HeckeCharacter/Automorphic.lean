/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Logic.Function.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.MixedSpace
public import TauCeti.RepresentationTheory.Automorphic.OneDimensional
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.UnitFiltration
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# Hecke characters as automorphic representations of `GL₁`

Let `K` be a number field. The adelic points of `GL₁` are the ideles, which are the product of the
real Lie group of units of the mixed space `ℝ^r₁ × ℂ^r₂` and the group of finite ideles. A Hecke
character is a continuous character of the ideles that is trivial on `Kˣ`. As a function on the
ideles it is smooth of finite level and left invariant under `Kˣ`, and the line it spans is a
one-dimensional module for the Lie algebra, the maximal compact subgroup and the finite ideles.

The main result says that these lines are the automorphic representations of `GL₁`. It is proved for
every space `A` of functions on `Kˣ \ 𝔸_Kˣ` that are smooth of finite level, finite under the centre
of the enveloping algebra and finite under translation by the finite ideles: the irreducible
admissible subquotients of `A` are the one-dimensional modules of the Hecke characters in `A`, and
each of them comes from exactly one Hecke character. By
`TauCeti.adelicSmoothFunctions.multiplicity_ofCharacter_eq_one` it has multiplicity one in `A`.

## Main definitions

* `TauCeti.GlobalNumberFields.HeckeCharacter.toSmoothCharacter`: a Hecke character as a smooth
  character of the units of the mixed space times the finite ideles.
* `TauCeti.GlobalNumberFields.principalMixedSubgroup`: the image of `Kˣ` in that group.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.mem_range_toSmoothCharacter_iff`: the Hecke characters
  are the smooth characters that are trivial on `Kˣ`.
* `isIrreducibleAdmissibleSubquotientOf_iff_existsUnique_heckeCharacter`, in the namespace
  `TauCeti.GlobalNumberFields.HeckeCharacter`: the automorphic representations of `GL₁` are the
  Hecke characters.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.adelicSmoothFunctions
open scoped ContDiff Manifold NumberField TensorProduct

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- The image of the principal ideles `Kˣ` in the units of the mixed space times the finite
ideles. -/
def principalMixedSubgroup :
    Subgroup ((mixedEmbedding.mixedSpace K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ) :=
  (IdeleGroup.principalSubgroup (𝓞 K) K).map (ideleEquivMixedSpace K : _ →* _)

variable {K}

@[simp]
theorem ideleEquivMixedSpace_mem_principalMixedSubgroup {x : IdeleGroup (𝓞 K) K} :
    ideleEquivMixedSpace K x ∈ principalMixedSubgroup K ↔
      x ∈ IdeleGroup.principalSubgroup (𝓞 K) K :=
  Subgroup.mem_map_iff_mem (ideleEquivMixedSpace K).injective

namespace HeckeCharacter

open scoped Classical in
/-- **A Hecke character as a smooth character** of finite level on the units of the mixed space
times the finite ideles. -/
def toSmoothCharacter : HeckeCharacter K →*
    smoothCharacters 𝓘(ℝ, mixedEmbedding.mixedSpace K) (mixedEmbedding.mixedSpace K)ˣ
      (FiniteAdeleRing (𝓞 K) K)ˣ where
  toFun χ := ⟨((χ : IdeleClassGroup (𝓞 K) K →* ℂˣ).comp (QuotientGroup.mk' _)).comp
      ((ideleEquivMixedSpace K).symm : _ →* _),
    mem_smoothCharacters_iff_continuous.2 <|
      (χ.continuous.comp QuotientGroup.continuous_mk).comp (ideleEquivMixedSpace K).symm.continuous⟩
  map_one' := rfl
  map_mul' _ _ := rfl

open scoped Classical in
@[simp]
theorem toSmoothCharacter_ideleEquivMixedSpace (χ : HeckeCharacter K) (x : IdeleGroup (𝓞 K) K) :
    (toSmoothCharacter χ).val (ideleEquivMixedSpace K x) = χ (QuotientGroup.mk x) :=
  congrArg (fun y ↦ χ (QuotientGroup.mk y)) ((ideleEquivMixedSpace K).symm_apply_apply x)

open scoped Classical in
/-- The two notions of finite part of a Hecke character agree. -/
@[simp]
theorem finitePart_toSmoothCharacter (χ : HeckeCharacter K) :
    adelicSmoothFunctions.finitePart (toSmoothCharacter χ) = χ.finitePart := by
  ext t
  simp [← ideleEquivMixedSpace_ofFiniteIdele]

open scoped Classical in
/-- A Hecke character is determined by the smooth character it defines. -/
theorem toSmoothCharacter_injective : Function.Injective (toSmoothCharacter (K := K)) := by
  intro χ φ h
  refine ContinuousMonoidHom.ext fun c ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  simpa using DFunLike.congr_fun (congrArg Subtype.val h) (ideleEquivMixedSpace K x)

open scoped Classical in
/-- **The Hecke characters are the smooth characters of the ideles that are trivial on `Kˣ`.** -/
theorem mem_range_toSmoothCharacter_iff
    {χ : smoothCharacters 𝓘(ℝ, mixedEmbedding.mixedSpace K) (mixedEmbedding.mixedSpace K)ˣ
      (FiniteAdeleRing (𝓞 K) K)ˣ} :
    χ ∈ (toSmoothCharacter (K := K)).range ↔ principalMixedSubgroup K ≤ χ.val.ker := by
  constructor
  · rintro ⟨χ, rfl⟩ p hp
    obtain ⟨x, rfl⟩ := (ideleEquivMixedSpace K).surjective p
    rw [MonoidHom.mem_ker, toSmoothCharacter_ideleEquivMixedSpace,
      (QuotientGroup.eq_one_iff x).2 (ideleEquivMixedSpace_mem_principalMixedSubgroup.1 hp),
      map_one]
  · intro h
    let ψ : IdeleGroup (𝓞 K) K →* ℂˣ := χ.val.comp (ideleEquivMixedSpace K : _ →* _)
    have hψ : Continuous ψ :=
      (mem_smoothCharacters_iff_continuous.1 χ.property).comp (ideleEquivMixedSpace K).continuous
    refine ⟨⟨QuotientGroup.lift _ ψ fun x hx ↦
      h (ideleEquivMixedSpace_mem_principalMixedSubgroup.2 hx), hψ.quotient_lift _⟩, ?_⟩
    refine Subtype.ext (MonoidHom.ext fun p ↦ ?_)
    obtain ⟨x, rfl⟩ := (ideleEquivMixedSpace K).surjective p
    exact toSmoothCharacter_ideleEquivMixedSpace _ x

section Automorphic

open GKModule.CommutingAction

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {C : Type*} [Group C] {j : C →* (mixedEmbedding.mixedSpace K)ˣ}

open scoped Classical in
/-- **The automorphic representations of `GL₁` are the Hecke characters.** Let `C` be a group
mapping to the units of the mixed space of `K`, whose image contains the elements of square one,
such as the maximal compact subgroup. Let `r` realize the joint module `A` as a space of smooth
functions of finite level on the ideles that are left invariant under `Kˣ`, finite under the centre
of the enveloping algebra and finite under translation by the finite ideles. Then the irreducible
admissible subquotients of `A` are the one-dimensional modules of the Hecke characters that lie in
this space of functions, and each comes from a unique Hecke character. -/
theorem isIrreducibleAdmissibleSubquotientOf_iff_existsUnique_heckeCharacter
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, mixedEmbedding.mixedSpace K)
      (mixedEmbedding.mixedSpace K)ˣ) V]
    [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, mixedEmbedding.mixedSpace K)
      (mixedEmbedding.mixedSpace K)ˣ) V]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, mixedEmbedding.mixedSpace K)
      (mixedEmbedding.mixedSpace K)ˣ) W]
    [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, mixedEmbedding.mixedSpace K)
      (mixedEmbedding.mixedSpace K)ˣ) W]
    {M : GKModule ((Lie.complexAd 𝓘(ℝ, mixedEmbedding.mixedSpace K)
      (mixedEmbedding.mixedSpace K)ˣ).comp j) V}
    {N : GKModule ((Lie.complexAd 𝓘(ℝ, mixedEmbedding.mixedSpace K)
      (mixedEmbedding.mixedSpace K)ˣ).comp j) W}
    {A : M.CommutingAction (FiniteAdeleRing (𝓞 K) K)ˣ}
    {B : N.CommutingAction (FiniteAdeleRing (𝓞 K) K)ˣ}
    {r : V →ₗ⁅ℂ,ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, mixedEmbedding.mixedSpace K)
      (mixedEmbedding.mixedSpace K)ˣ⁆ adelicSmoothFunctions 𝓘(ℝ, mixedEmbedding.mixedSpace K)
        (mixedEmbedding.mixedSpace K)ˣ (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hr : Function.Injective r)
    (hC : ∀ a v, r (M.ρ a v) = rightTranslate _ _ _ (j a, 1) (r v))
    (hD : ∀ t v, r (A.ρ t v) = finiteRightTranslate _ _ _ t (r v))
    (hj : ∀ u, u ^ 2 = 1 → u ∈ j.range)
    (hinv : ∀ v, r v ∈ leftInvariant _ (principalMixedSubgroup K))
    (h𝔤 : ∀ v : V, UniversalEnvelopingAlgebra.IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra
      𝓘(ℝ, mixedEmbedding.mixedSpace K) (mixedEmbedding.mixedSpace K)ˣ) v)
    (hfin : ∀ v, A.ρ.IsGFinite v) :
    B.IsIrreducibleAdmissibleSubquotientOf A ↔
      ∃! χ : HeckeCharacter K,
        (characterUnit (toSmoothCharacter χ) : adelicSmoothFunctions _ _ _) ∈ r.range ∧
          ∃ q : ((GKModule.trivial ((Lie.complexAd 𝓘(ℝ, mixedEmbedding.mixedSpace K)
            (mixedEmbedding.mixedSpace K)ˣ).comp j) ℂ).twist
              (pairCharacter j (toSmoothCharacter χ))).Hom N,
            (ofCharacter (pairCharacter j (toSmoothCharacter χ))
              (adelicSmoothFunctions.finitePart (toSmoothCharacter χ))).ρ.IsIntertwiningMap B.ρ
                q.toLieModuleHom.toLinearMap ∧ Function.Bijective q := by
  refine (isIrreducibleAdmissibleSubquotientOf_iff_existsUnique_smoothCharacter hr hC hD
    (connectedComponentOfOne_sup_eq_top_of_forall_sq_eq_one_mem hj) h𝔤 hfin).trans ?_
  -- A smooth character in the space of functions is trivial on `Kˣ`, so it is a Hecke character.
  refine toSmoothCharacter_injective.existsUnique_iff_of_forall_mem_range fun φ hφ ↦ ?_
  obtain ⟨v, hv⟩ := (LieModuleHom.mem_range _ _).1 hφ.1
  exact mem_range_toSmoothCharacter_iff.2 (characterUnit_mem_leftInvariant_iff.1 (hv ▸ hinv v))

end Automorphic

end HeckeCharacter

end TauCeti.GlobalNumberFields
