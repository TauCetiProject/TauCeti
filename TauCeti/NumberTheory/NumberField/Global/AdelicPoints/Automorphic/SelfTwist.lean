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

For `G = GL_n` and `χ = det`, comparison of central characters shows that a self-twist of an
irreducible admissible `π` satisfies `η ^ n = 1`. Only the finite part of the central character is
needed, as a Hecke character is determined by its restriction to the finite ideles.

For `G = GL₂` the representation `π` is called *non-CM* if it has no nontrivial self-twist. For
irreducible admissible `π` it suffices to test the quadratic Hecke characters. The condition only
depends on the equivalence class of `π` and is invariant under twisting. It is stated here for all
modules, so that it applies to every realization of a cuspidal automorphic representation, and it
makes no reference to automorphic induction from quadratic extensions.

## Main definitions

* `TauCeti.AdelicPoints.heckeTwist`: the twist `π ⊗ (η ∘ χ)`.
* `TauCeti.AdelicPoints.heckeSelfTwists`: the group of Hecke characters `η` with
  `π ⊗ (η ∘ χ) ≅ π`.
* `TauCeti.AdelicPoints.IsNonCM`: the non-CM condition for `GL₂`.

## Main results

* `TauCeti.AdelicPoints.pow_eq_one_of_mem_heckeSelfTwists`: self-twists for `GL_n` satisfy
  `η ^ n = 1`.
* `TauCeti.AdelicPoints.sq_eq_one_of_mem_heckeSelfTwists`: the case of `GL₂`.
* `TauCeti.AdelicPoints.isNonCM_iff`: the self-twist criterion.
* `TauCeti.AdelicPoints.isNonCM_heckeTwist_iff`: invariance under twisting.
* `TauCeti.AdelicPoints.isNonCM_iff_forall_sq_eq_one`: for irreducible admissible modules only
  quadratic characters have to be tested.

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

namespace TauCeti.AdelicPoints

open PointTopology GKModule GKModule.CommutingAction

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
def heckeTwistCharacter : HeckeCharacter K →*
    PairCharacter ((Lie.complexAd (infinitePointsModel K H)
      (∀ w, InfiniteLocalPoints K H w)).comp j) × (FiniteAdelicPoints (𝓞 K) K H →* ℂˣ) :=
  ((adelicSmoothFunctions.pairCharacter j).prod adelicSmoothFunctions.finitePart).comp
    χ.heckeCharacterComp

@[simp]
theorem heckeTwistCharacter_fst (η : HeckeCharacter K) : (heckeTwistCharacter j χ η).1 =
    adelicSmoothFunctions.pairCharacter j (χ.heckeCharacterComp η) :=
  (rfl)

@[simp]
theorem heckeTwistCharacter_snd (η : HeckeCharacter K) : (heckeTwistCharacter j χ η).2 =
    adelicSmoothFunctions.finitePart (χ.heckeCharacterComp η) :=
  (rfl)

variable (A : M.CommutingAction (FiniteAdelicPoints (𝓞 K) K H))
  {B : N.CommutingAction (FiniteAdelicPoints (𝓞 K) K H)}

/-- **The twist `π ⊗ (η ∘ χ)`** of a `(𝔤, L)`-module with a commuting action of the finite adelic
points of `G`, for a character `χ : G → 𝔾ₘ` over `K` and a Hecke character `η`. -/
abbrev heckeTwist (η : HeckeCharacter K) :
    (M.twist (heckeTwistCharacter j χ η).1).CommutingAction (FiniteAdelicPoints (𝓞 K) K H) :=
  A.twist (heckeTwistCharacter j χ η).1 (heckeTwistCharacter j χ η).2

/-- **The group of self-twists along `χ`**: the Hecke characters `η` such that `π ⊗ (η ∘ χ)` is
equivalent to `π`. -/
def heckeSelfTwists : Subgroup (HeckeCharacter K) :=
  A.selfTwists.comap (heckeTwistCharacter j χ)

variable {χ A} {η : HeckeCharacter K}

theorem mem_heckeSelfTwists :
    η ∈ heckeSelfTwists χ A ↔ (heckeTwist χ A η).IsEquivalent A :=
  Subgroup.mem_comap.trans mem_selfTwists

/-- Equivalent modules have the same self-twists. -/
theorem heckeSelfTwists_eq_of_isEquivalent (h : A.IsEquivalent B) :
    heckeSelfTwists χ A = heckeSelfTwists χ B :=
  congrArg (Subgroup.comap _) h.selfTwists_eq

/-- Twisting does not change the self-twists. -/
@[simp]
theorem heckeSelfTwists_heckeTwist (χ' : GroupLike K H) (η : HeckeCharacter K) :
    heckeSelfTwists χ (heckeTwist χ' A η) = heckeSelfTwists χ A :=
  congrArg (Subgroup.comap _) (selfTwists_twist _ _)

/-- A self-twist `η` along `χ` of an irreducible admissible module is trivial on the values of `χ`
at the central finite adelic points. -/
theorem finitePart_characterValue_eq_one_of_mem_heckeSelfTwists
    (hA : A.IsIrreducible) (hadm : A.IsAdmissible) (hη : η ∈ heckeSelfTwists χ A)
    {z : FiniteAdelicPoints (𝓞 K) K H} (hz : z ∈ Subgroup.center (FiniteAdelicPoints (𝓞 K) K H)) :
    η.finitePart (χ.characterValue (FiniteAdeleRing (𝓞 K) K) z) = 1 := by
  obtain ⟨J⟩ := (inferInstance : Nonempty (CompactOpenSubgroup (FiniteAdelicPoints (𝓞 K) K H)))
  have h := hA.snd_apply_eq_one_of_mem_selfTwists hadm ⟨J.toOpenSubgroup, J.isCompact'⟩
    (Subgroup.mem_comap.1 hη) hz
  rwa [heckeTwistCharacter_snd, GroupLike.finitePart_heckeCharacterComp] at h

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

/-- **A self-twist `η` of an irreducible admissible module for `GL_n` satisfies `η ^ n = 1`.** The
central character of `π ⊗ (η ∘ det)` is `η ^ n` times that of `π`, because the determinant of the
scalar matrix `a` is `a ^ n`. -/
theorem pow_eq_one_of_mem_heckeSelfTwists (hA : A.IsIrreducible) (hadm : A.IsAdmissible)
    {η : HeckeCharacter K} (hη : η ∈ heckeSelfTwists (determinantGroupLike K n) A) :
    η ^ n = 1 := by
  rw [← HeckeCharacter.finitePart_eq_one_iff]
  refine ContinuousMonoidHom.ext fun a ↦ ?_
  let z := (pointsMulEquiv (R := K) n).symm (Matrix.GeneralLinearGroup.scalar (Fin n) a)
  have hz : z ∈ Subgroup.center (FiniteAdelicPoints (𝓞 K) K (coordinateHopfAlgebra K n)) :=
    Subgroup.mem_center_iff.2 fun g ↦ (pointsMulEquiv n).injective <| by
      simp [z, Matrix.GeneralLinearGroup.scalar_commute]
  have h := finitePart_characterValue_eq_one_of_mem_heckeSelfTwists hA hadm hη hz
  rw [characterValue_determinantGroupLike, MulEquiv.apply_symm_apply] at h
  rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at h
  rw [map_pow, pow_apply, ← map_pow, h, one_apply]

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
theorem sq_eq_one_of_mem_heckeSelfTwists (hA : A.IsIrreducible) (hadm : A.IsAdmissible)
    (hη : η ∈ heckeSelfTwists (determinantGroupLike K 2) A) : η ^ 2 = 1 :=
  pow_eq_one_of_mem_heckeSelfTwists hA hadm hη

/-- **The non-CM condition** for a module `π` of the kind of an automorphic representation of
`GL₂(𝔸_K)`: the group of Hecke characters `η` with `π ⊗ (η ∘ det) ≅ π` is trivial. -/
def IsNonCM (A : M.CommutingAction (FiniteAdelicPoints (𝓞 K) K (coordinateHopfAlgebra K 2))) :
    Prop :=
  heckeSelfTwists (determinantGroupLike K 2) A = ⊥

theorem isNonCM_def : IsNonCM A ↔ heckeSelfTwists (determinantGroupLike K 2) A = ⊥ :=
  Iff.rfl

/-- **The self-twist criterion**: `π` is non-CM exactly when `π ⊗ (η ∘ det) ≅ π` only for the
trivial Hecke character `η`. -/
theorem isNonCM_iff : IsNonCM A ↔
    ∀ η : HeckeCharacter K, (heckeTwist (determinantGroupLike K 2) A η).IsEquivalent A → η = 1 :=
  isNonCM_def.trans <| (Subgroup.eq_bot_iff_forall _).trans <|
    forall_congr' fun _ ↦ imp_congr_left mem_heckeSelfTwists

/-- A module with a nontrivial self-twist is not non-CM. -/
theorem not_isNonCM_of_isEquivalent (hη : η ≠ 1)
    (h : (heckeTwist (determinantGroupLike K 2) A η).IsEquivalent A) : ¬ IsNonCM A :=
  fun hA ↦ hη (isNonCM_iff.1 hA η h)

/-- **The non-CM condition only depends on the equivalence class.** -/
theorem isNonCM_iff_of_isEquivalent (h : A.IsEquivalent B) : IsNonCM A ↔ IsNonCM B := by
  rw [isNonCM_def, isNonCM_def, heckeSelfTwists_eq_of_isEquivalent h]

/-- **The non-CM condition is invariant under twisting** by a Hecke character. -/
@[simp]
theorem isNonCM_heckeTwist_iff :
    IsNonCM (heckeTwist (determinantGroupLike K 2) A η) ↔ IsNonCM A := by
  rw [isNonCM_def, isNonCM_def, heckeSelfTwists_heckeTwist]

/-- **For an irreducible admissible module it suffices to test quadratic characters**: `π` is non-CM
exactly when `π ⊗ (η ∘ det)` is not equivalent to `π` for any quadratic Hecke character `η`. -/
theorem isNonCM_iff_forall_sq_eq_one (hA : A.IsIrreducible) (hadm : A.IsAdmissible) :
    IsNonCM A ↔ ∀ η : HeckeCharacter K, η ^ 2 = 1 → η ≠ 1 →
      ¬ (heckeTwist (determinantGroupLike K 2) A η).IsEquivalent A := by
  rw [isNonCM_iff]
  exact ⟨fun h η _ hη hE ↦ hη (h η hE), fun h η hE ↦ by_contra fun hη ↦
    h η (sq_eq_one_of_mem_heckeSelfTwists hA hadm (mem_heckeSelfTwists.2 hE)) hη hE⟩

end NonCM

end TauCeti.AdelicPoints
