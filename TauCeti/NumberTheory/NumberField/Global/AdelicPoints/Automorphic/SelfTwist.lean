/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Character
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.SelfTwist
import TauCeti.RepresentationTheory.GKModule.CommutingAction.Schur
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TotallyDisconnected
import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Self-twists by Hecke characters and the non-CM condition

Let `G = Spec H` be a smooth affine group over a number field `K`, let `χ : G → 𝔾ₘ` be a character
over `K`, and let `π` be a `(𝔤, L)`-module with a commuting action of the finite adelic points of
`G`, such as an automorphic representation. A Hecke character `η` of `K` gives the twist
`π ⊗ (η ∘ χ)`. The Hecke characters with `π ⊗ (η ∘ χ) ≅ π` form a group, the group of self-twists
of `π` along `χ`.

For `G = GL_n` and `χ = det`, suppose that the finite adelic scalar matrices act on `π` by scalars,
as they do by Schur's lemma if `π` is irreducible and admissible. Twisting by `η` multiplies the
scalar of the matrix `a` by `η (a ^ n)`, so a self-twist satisfies `η ^ n = 1`. The archimedean
places are not needed, as a Hecke character is determined by its restriction to the finite ideles.

For `G = GL₂` the representation `π` is called *non-CM* if it has no nontrivial self-twist. For
irreducible admissible `π` it suffices to test the quadratic Hecke characters. The condition only
depends on the equivalence class of `π` and is invariant under twisting. It is stated here for all
modules, so that it applies to every realization of a cuspidal automorphic representation, and it
makes no reference to automorphic induction from quadratic extensions.

## Main definitions

* `GroupLike.heckeTwistCharacter`: the archimedean and the finite part of `η ∘ χ`.
* `TauCeti.GKModule.CommutingAction.heckeTwist`: the twist `π ⊗ (η ∘ χ)`.
* `TauCeti.GKModule.CommutingAction.heckeSelfTwists`: the group of Hecke characters `η` with
  `π ⊗ (η ∘ χ) ≅ π`.
* `TauCeti.GKModule.CommutingAction.IsNonCM`: the non-CM condition for `GL₂`.

## Main results

All in the namespace `TauCeti.GKModule.CommutingAction`:

* `isEquivalent_heckeTwist_one`, `isEquivalent_heckeTwist_mul`: the Hecke characters act by
  twisting, up to equivalence.
* `isAdmissible_heckeTwist_iff`, `isIrreducibleAdmissibleSubquotientOf_heckeTwist_iff`: twisting
  preserves admissibility and irreducible admissible subquotients.
* `pow_eq_one_of_mem_heckeSelfTwists_of_forall_mem_center`,
  `IsIrreducible.pow_eq_one_of_mem_heckeSelfTwists`: self-twists for `GL_n` satisfy `η ^ n = 1`, if
  the centre acts by scalars, and in particular for irreducible admissible modules.
* `IsIrreducible.sq_eq_one_of_mem_heckeSelfTwists`: the case of `GL₂`.
* `isNonCM_iff`: the self-twist criterion.
* `isNonCM_heckeTwist_iff`: invariance under twisting.
* `IsIrreducible.isNonCM_iff_forall_sq_eq_one`: for irreducible admissible modules only quadratic
  characters have to be tested.

## References

* J. Newton and J. A. Thorne, *Symmetric power functoriality for Hilbert modular forms*, Ann. of
  Math. 203 (2026), arXiv:2212.03595v2, p. 9, the hypothesis before Lemma 2.1, for the non-CM
  condition.
-/

public section

noncomputable section

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open scoped NumberField ContDiff Manifold TensorProduct
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.GKModule.CommutingAction

open AdelicPoints PointTopology

section

variable {K H : Type*} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H] {L : Type*} [Monoid L] {j : L →* ∀ w, InfiniteLocalPoints K H w}
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K H)
    (∀ w, InfiniteLocalPoints K H w)) V]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K H)
    (∀ w, InfiniteLocalPoints K H w)) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K H)
    (∀ w, InfiniteLocalPoints K H w)) W]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K H)
    (∀ w, InfiniteLocalPoints K H w)) W]
  {M : GKModule ((Lie.complexAd (infinitePointsModel K H)
    (∀ w, InfiniteLocalPoints K H w)).comp j) V}
  {N : GKModule ((Lie.complexAd (infinitePointsModel K H)
    (∀ w, InfiniteLocalPoints K H w)).comp j) W}
  (χ : GroupLike K H)

variable (j) in
/-- The archimedean and the finite part of the character `η ∘ χ` of `G(𝔸_K)`, the pair of characters
by which `η` twists. It is a homomorphism in the Hecke character `η`. -/
def _root_.GroupLike.heckeTwistCharacter : HeckeCharacter K →*
    PairCharacter ((Lie.complexAd (infinitePointsModel K H)
      (∀ w, InfiniteLocalPoints K H w)).comp j) × (FiniteAdelicPoints (𝓞 K) K H →* ℂˣ) :=
  ((adelicSmoothFunctions.pairCharacter j).prod adelicSmoothFunctions.finitePart).comp
    χ.heckeCharacterComp

@[simp]
theorem _root_.GroupLike.heckeTwistCharacter_fst (η : HeckeCharacter K) :
    (χ.heckeTwistCharacter j η).1 =
      adelicSmoothFunctions.pairCharacter j (χ.heckeCharacterComp η) :=
  (rfl)

@[simp]
theorem _root_.GroupLike.heckeTwistCharacter_snd (η : HeckeCharacter K) :
    (χ.heckeTwistCharacter j η).2 = adelicSmoothFunctions.finitePart (χ.heckeCharacterComp η) :=
  (rfl)

variable (A : M.CommutingAction (FiniteAdelicPoints (𝓞 K) K H))
  {B : N.CommutingAction (FiniteAdelicPoints (𝓞 K) K H)}

/-- **The twist `π ⊗ (η ∘ χ)`** of a `(𝔤, L)`-module with a commuting action of the finite adelic
points of `G`, for a character `χ : G → 𝔾ₘ` over `K` and a Hecke character `η`. -/
abbrev heckeTwist (η : HeckeCharacter K) :
    (M.twist (χ.heckeTwistCharacter j η).1).CommutingAction (FiniteAdelicPoints (𝓞 K) K H) :=
  A.twist (χ.heckeTwistCharacter j η).1 (χ.heckeTwistCharacter j η).2

/-- **The group of self-twists along `χ`**: the Hecke characters `η` such that `π ⊗ (η ∘ χ)` is
equivalent to `π`. -/
def heckeSelfTwists : Subgroup (HeckeCharacter K) :=
  A.selfTwists.comap (χ.heckeTwistCharacter j)

/-- Twisting by the trivial Hecke character gives an equivalent module. -/
@[simp]
theorem isEquivalent_heckeTwist_one : (A.heckeTwist χ 1).IsEquivalent A :=
  mem_selfTwists.1 (Subgroup.mem_comap.1 (one_mem (A.heckeSelfTwists χ)))

/-- Twisting by `η` and then by `η'` is twisting by the product. -/
theorem isEquivalent_heckeTwist_mul (η η' : HeckeCharacter K) :
    ((A.heckeTwist χ η).heckeTwist χ η').IsEquivalent (A.heckeTwist χ (η' * η)) := by
  rw [heckeTwist, heckeTwist, heckeTwist, map_mul]
  exact A.isEquivalent_twist_mul _ _ _ _

variable {χ A} {η : HeckeCharacter K}

/-- A twist by a Hecke character is admissible exactly when the module is. -/
@[simp]
theorem isAdmissible_heckeTwist_iff : (A.heckeTwist χ η).IsAdmissible ↔ A.IsAdmissible :=
  isAdmissible_twist_iff (adelicSmoothFunctions.isSmoothCharacter_finitePart _)

/-- The twist of `B` by a Hecke character is an irreducible admissible subquotient of the twist of
`A` exactly when `B` is one of `A`. -/
@[simp]
theorem isIrreducibleAdmissibleSubquotientOf_heckeTwist_iff :
    (B.heckeTwist χ η).IsIrreducibleAdmissibleSubquotientOf (A.heckeTwist χ η) ↔
      B.IsIrreducibleAdmissibleSubquotientOf A :=
  isIrreducibleAdmissibleSubquotientOf_twist_iff
    (adelicSmoothFunctions.isSmoothCharacter_finitePart _)

/-- A Hecke character `η` is a self-twist along `χ` exactly when `π ⊗ (η ∘ χ)` is equivalent to
`π`. -/
@[simp]
theorem mem_heckeSelfTwists :
    η ∈ A.heckeSelfTwists χ ↔ (A.heckeTwist χ η).IsEquivalent A :=
  Subgroup.mem_comap.trans mem_selfTwists

/-- Equivalent modules have the same self-twists. -/
theorem IsEquivalent.heckeSelfTwists_eq (h : A.IsEquivalent B) :
    A.heckeSelfTwists χ = B.heckeSelfTwists χ :=
  congrArg (Subgroup.comap _) h.selfTwists_eq

/-- Twisting does not change the self-twists. -/
@[simp]
theorem heckeSelfTwists_heckeTwist (χ' : GroupLike K H) (η : HeckeCharacter K) :
    (A.heckeTwist χ' η).heckeSelfTwists χ = A.heckeSelfTwists χ :=
  congrArg (Subgroup.comap _) (selfTwists_twist _ _)

/-- A self-twist `η` along `χ` is trivial on the value of `χ` at every finite adelic point that acts
by a scalar. -/
theorem finitePart_characterValue_eq_one_of_mem_heckeSelfTwists_of_forall_apply_eq_smul
    [Nontrivial V] (hη : η ∈ A.heckeSelfTwists χ) {z : FiniteAdelicPoints (𝓞 K) K H} {c : ℂ}
    (hz : ∀ v, A.ρ z v = c • v) :
    η.finitePart (χ.characterValue (FiniteAdeleRing (𝓞 K) K) z) = 1 := by
  have h := snd_apply_eq_one_of_mem_selfTwists_of_forall_apply_eq_smul (Subgroup.mem_comap.1 hη) hz
  rwa [GroupLike.heckeTwistCharacter_snd, GroupLike.finitePart_heckeCharacterComp] at h

/-- The central finite adelic points act on an irreducible admissible module by scalars. -/
private theorem IsIrreducible.exists_forall_apply_eq_smul_of_mem_center (hA : A.IsIrreducible)
    (hadm : A.IsAdmissible) {z : FiniteAdelicPoints (𝓞 K) K H}
    (hz : z ∈ Subgroup.center (FiniteAdelicPoints (𝓞 K) K H)) : ∃ c : ℂ, ∀ v, A.ρ z v = c • v := by
  obtain ⟨J⟩ := (inferInstance : Nonempty (CompactOpenSubgroup (FiniteAdelicPoints (𝓞 K) K H)))
  exact hA.exists_forall_ρ_apply_eq_smul_of_mem_center hadm ⟨J.toOpenSubgroup, J.isCompact'⟩ hz

/-- A self-twist `η` along `χ` of an irreducible admissible module is trivial on the values of `χ`
at the central finite adelic points. -/
theorem IsIrreducible.finitePart_characterValue_eq_one_of_mem_heckeSelfTwists
    (hA : A.IsIrreducible) (hadm : A.IsAdmissible) (hη : η ∈ A.heckeSelfTwists χ)
    {z : FiniteAdelicPoints (𝓞 K) K H} (hz : z ∈ Subgroup.center (FiniteAdelicPoints (𝓞 K) K H)) :
    η.finitePart (χ.characterValue (FiniteAdeleRing (𝓞 K) K) z) = 1 := by
  have := hA.nontrivial
  obtain ⟨c, hc⟩ := hA.exists_forall_apply_eq_smul_of_mem_center hadm hz
  exact finitePart_characterValue_eq_one_of_mem_heckeSelfTwists_of_forall_apply_eq_smul hη hc

end

/-! ### The general linear group -/

section GeneralLinear

open TauCeti.GeneralLinear

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {L : Type*} [Monoid L]
  {j : L →* ∀ w, InfiniteLocalPoints K (coordinateHopfAlgebra K n) w}
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K (coordinateHopfAlgebra K n))
    (∀ w, InfiniteLocalPoints K (coordinateHopfAlgebra K n) w)) V]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K (coordinateHopfAlgebra K n))
    (∀ w, InfiniteLocalPoints K (coordinateHopfAlgebra K n) w)) V]
  {M : GKModule ((Lie.complexAd (infinitePointsModel K (coordinateHopfAlgebra K n))
    (∀ w, InfiniteLocalPoints K (coordinateHopfAlgebra K n) w)).comp j) V}
  {A : M.CommutingAction (FiniteAdelicPoints (𝓞 K) K (coordinateHopfAlgebra K n))}

/-- **A self-twist `η` for `GL_n` satisfies `η ^ n = 1`** if the centre of the group of finite
adelic points acts by scalars. -/
theorem pow_eq_one_of_mem_heckeSelfTwists_of_forall_mem_center [Nontrivial V]
    (hA : ∀ z ∈ Subgroup.center (FiniteAdelicPoints (𝓞 K) K (coordinateHopfAlgebra K n)),
      ∃ c : ℂ, ∀ v, A.ρ z v = c • v)
    {η : HeckeCharacter K} (hη : η ∈ A.heckeSelfTwists (determinantGroupLike K n)) :
    η ^ n = 1 := by
  rw [← HeckeCharacter.finitePart_eq_one_iff]
  refine ContinuousMonoidHom.ext fun a ↦ ?_
  let z := (pointsMulEquiv (R := K) n).symm (Matrix.GeneralLinearGroup.scalar (Fin n) a)
  have hz : z ∈ Subgroup.center (FiniteAdelicPoints (𝓞 K) K (coordinateHopfAlgebra K n)) :=
    Subgroup.mem_center_iff.2 fun g ↦ (pointsMulEquiv n).injective <| by
      simp [z, Matrix.GeneralLinearGroup.scalar_commute]
  obtain ⟨c, hc⟩ := hA z hz
  -- The determinant of the scalar matrix `a` is `a ^ n`.
  have h := finitePart_characterValue_eq_one_of_mem_heckeSelfTwists_of_forall_apply_eq_smul hη hc
  rw [characterValue_determinantGroupLike, MulEquiv.apply_symm_apply] at h
  rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at h
  rw [map_pow, pow_apply, ← map_pow, h, one_apply]

/-- **A self-twist `η` of an irreducible admissible module for `GL_n` satisfies `η ^ n = 1`.** -/
theorem IsIrreducible.pow_eq_one_of_mem_heckeSelfTwists (hA : A.IsIrreducible)
    (hadm : A.IsAdmissible) {η : HeckeCharacter K}
    (hη : η ∈ A.heckeSelfTwists (determinantGroupLike K n)) : η ^ n = 1 :=
  have := hA.nontrivial
  pow_eq_one_of_mem_heckeSelfTwists_of_forall_mem_center
    (fun _ ↦ hA.exists_forall_apply_eq_smul_of_mem_center hadm) hη

end GeneralLinear

/-! ### The non-CM condition for `GL₂` -/

section NonCM

open TauCeti.GeneralLinear

variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Monoid L]
  {j : L →* ∀ w, InfiniteLocalPoints K (coordinateHopfAlgebra K 2) w}
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K (coordinateHopfAlgebra K 2))
    (∀ w, InfiniteLocalPoints K (coordinateHopfAlgebra K 2) w)) V]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K (coordinateHopfAlgebra K 2))
    (∀ w, InfiniteLocalPoints K (coordinateHopfAlgebra K 2) w)) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K (coordinateHopfAlgebra K 2))
    (∀ w, InfiniteLocalPoints K (coordinateHopfAlgebra K 2) w)) W]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K (coordinateHopfAlgebra K 2))
    (∀ w, InfiniteLocalPoints K (coordinateHopfAlgebra K 2) w)) W]
  {M : GKModule ((Lie.complexAd (infinitePointsModel K (coordinateHopfAlgebra K 2))
    (∀ w, InfiniteLocalPoints K (coordinateHopfAlgebra K 2) w)).comp j) V}
  {N : GKModule ((Lie.complexAd (infinitePointsModel K (coordinateHopfAlgebra K 2))
    (∀ w, InfiniteLocalPoints K (coordinateHopfAlgebra K 2) w)).comp j) W}
  {A : M.CommutingAction (FiniteAdelicPoints (𝓞 K) K (coordinateHopfAlgebra K 2))}
  {B : N.CommutingAction (FiniteAdelicPoints (𝓞 K) K (coordinateHopfAlgebra K 2))}
  {η : HeckeCharacter K}

/-- **Quadratic self-twists.** A self-twist of an irreducible admissible module for `GL₂` satisfies
`η ^ 2 = 1`. -/
theorem IsIrreducible.sq_eq_one_of_mem_heckeSelfTwists (hA : A.IsIrreducible)
    (hadm : A.IsAdmissible) (hη : η ∈ A.heckeSelfTwists (determinantGroupLike K 2)) : η ^ 2 = 1 :=
  hA.pow_eq_one_of_mem_heckeSelfTwists hadm hη

/-- **The non-CM condition** for a module `π` of the kind of an automorphic representation of
`GL₂(𝔸_K)`: the group of Hecke characters `η` with `π ⊗ (η ∘ det) ≅ π` is trivial. -/
def IsNonCM (A : M.CommutingAction (FiniteAdelicPoints (𝓞 K) K (coordinateHopfAlgebra K 2))) :
    Prop :=
  A.heckeSelfTwists (determinantGroupLike K 2) = ⊥

theorem isNonCM_def : A.IsNonCM ↔ A.heckeSelfTwists (determinantGroupLike K 2) = ⊥ :=
  Iff.rfl

/-- **The self-twist criterion**: `π` is non-CM exactly when `π ⊗ (η ∘ det) ≅ π` only for the
trivial Hecke character `η`. -/
theorem isNonCM_iff : A.IsNonCM ↔
    ∀ η : HeckeCharacter K, (A.heckeTwist (determinantGroupLike K 2) η).IsEquivalent A → η = 1 :=
  isNonCM_def.trans <| (Subgroup.eq_bot_iff_forall _).trans <|
    forall_congr' fun _ ↦ imp_congr_left mem_heckeSelfTwists

/-- A module with a nontrivial self-twist is not non-CM. -/
theorem not_isNonCM_of_isEquivalent (hη : η ≠ 1)
    (h : (A.heckeTwist (determinantGroupLike K 2) η).IsEquivalent A) : ¬ A.IsNonCM :=
  fun hA ↦ hη (isNonCM_iff.1 hA η h)

/-- **The non-CM condition only depends on the equivalence class.** -/
theorem IsEquivalent.isNonCM_iff (h : A.IsEquivalent B) : A.IsNonCM ↔ B.IsNonCM := by
  rw [isNonCM_def, isNonCM_def, h.heckeSelfTwists_eq]

/-- **The non-CM condition is invariant under twisting** by a Hecke character. -/
@[simp]
theorem isNonCM_heckeTwist_iff :
    (A.heckeTwist (determinantGroupLike K 2) η).IsNonCM ↔ A.IsNonCM := by
  rw [isNonCM_def, isNonCM_def, heckeSelfTwists_heckeTwist]

/-- **For an irreducible admissible module it suffices to test quadratic characters**: `π` is non-CM
exactly when `π ⊗ (η ∘ det)` is not equivalent to `π` for any quadratic Hecke character `η`. -/
theorem IsIrreducible.isNonCM_iff_forall_sq_eq_one (hA : A.IsIrreducible)
    (hadm : A.IsAdmissible) : A.IsNonCM ↔ ∀ η : HeckeCharacter K, η ^ 2 = 1 → η ≠ 1 →
      ¬ (A.heckeTwist (determinantGroupLike K 2) η).IsEquivalent A := by
  rw [CommutingAction.isNonCM_iff]
  exact ⟨fun h η _ hη hE ↦ hη (h η hE), fun h η hE ↦ by_contra fun hη ↦
    h η (hA.sq_eq_one_of_mem_heckeSelfTwists hadm (mem_heckeSelfTwists.2 hE)) hη hE⟩

end NonCM

end TauCeti.GKModule.CommutingAction
