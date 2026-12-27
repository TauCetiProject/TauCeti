/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Straight
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Framing
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Straight
import TauCeti.NumberTheory.HeckeStacks.ADLV.Lang
import TauCeti.NumberTheory.HeckeStacks.ADLV.Levi.Fundamental
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
import TauCeti.NumberTheory.LocalField.Unramified.ResidueField
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# Affine Deligne–Lusztig sets of straight elements for `GL_n`

Let `L` be the fraction field of a complete discrete valuation ring `O` with algebraically closed
residue field of characteristic `p`, and let `σ` be a lift of a nontrivial power of the Frobenius
which fixes a uniformizer `π`. Let `I` be the Iwahori subgroup of `GL_n(L)`, the matrices over `O`
that are upper triangular modulo `π`. An element `w` of the Iwahori–Weyl group `ℤ ^ n ⋊ S_n` is
*straight* if `ℓ(w ^ r) = r ℓ(w)` for all `r`. The Frobenius acts trivially on this group, so this
is `σ`-straightness.

Let `m` be the monomial lift of a straight `w` for the uniformizer `π`
(`TauCeti.GeneralLinear.iwahoriWeylLift`). This file proves that every element of `I m I` is
`σ`-conjugate to `m` by an element of `I`. So for `b ∈ GL_n(L)` the affine Deligne–Lusztig set
`X_w(b) = {g I | g⁻¹ b σ(g) ∈ I m I}` is nonempty exactly when `b` is `σ`-conjugate to `m`, and the
`σ`-centralizer of `b` acts transitively on it.

A straight element does not shift the fundamental alcove down along a root which is nonnegative on
its Newton point (`RootPairing.Base.isStraight_iff_forall_alcoveShift_nonneg`). In coordinates this
says that `m` is fundamental for the parabolic subgroup of the Newton point, and the result follows
from `TauCeti.ADLV.exists_twistedConjugate_eq_diagonal_mul_permutationGL`.

The results hold for the fraction field of the Witt vectors of an algebraically closed field, and
for the completion `Breve E` of the maximal unramified extension of a nonarchimedean local field `E`
of any characteristic.

## Main results

* `TauCeti.ADLV.exists_twistedConjugate_eq_iwahoriWeylLift_of_isStraight`: every element of `I m I`
  is `σ`-conjugate to `m` by an element of `I`.
* `TauCeti.ADLV.exists_twistedConjugate_eq_of_mem_affineDeligneLusztigPoints_of_isStraight`: every
  point of `X_w(b)` has a representative `g` with `g⁻¹ b σ(g) = m`.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_of_isStraight`: `X_w(b)` is nonempty if and
  only if `b` is `σ`-conjugate to `m`.
* `TauCeti.ADLV.isPretransitive_affineDeligneLusztigSubMulAction_of_isStraight`: the
  `σ`-centralizer of `b` acts transitively on `X_w(b)`.
* `TauCeti.ADLV.exists_twistedConjugate_eq_iwahoriWeylLift_wittVector_of_isStraight`,
  `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_wittVector_of_isStraight`,
  `TauCeti.ADLV.exists_twistedConjugate_eq_iwahoriWeylLift_breve_of_isStraight` and
  `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_breve_of_isStraight`: the first and the
  third result over the fraction field of the Witt vectors, and over `Breve E`.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, §3 and Theorem 4.8.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, Theorem 3.2.
* U. Görtz, T. J. Haines, R. E. Kottwitz and D. C. Reuman, *Affine Deligne–Lusztig varieties in
  affine flag varieties*, Compositio Math. 146 (2010), 1339–1382, §13.
* S. Nie, *Fundamental elements of an affine Weyl group*, Math. Ann. 362 (2015), 485–499,
  Theorem 1.3.
-/

public section

open Equiv Function IsLocalRing Matrix MonoidHom TauCeti.GeneralLinear
open scoped Isocrystal MatrixGroups

namespace TauCeti.ADLV

universe v

variable {n : ℕ} [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
  {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
  (hw : (MonoidHom.id _).IsStraight (diagonalRootBase n).iwahoriWeylLength
    (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w))

include hw in
/-- A straight element is fundamental for its Newton point, in coordinates. Here `ν` is a multiple
of the Newton point. -/
private theorem exists_fundamental_of_isStraight :
    ∃ ν : Fin (n + 1) → ℤ, (∀ i, ν (w.right i) = ν i) ∧ ∀ i j, ν i ≤ ν j →
      (if w.right j < w.right i then 1 else 0) ≤ (if j < i then 1 else 0) +
        -(w.left (w.right i)).toAdd - -(w.left (w.right j)).toAdd := by
  classical
  have := (diagonalRootDatum.{v} (n + 1)).finite_weylGroup_of_base (diagonalRootBase n)
  have hper : diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w ∈ periodicPts (MonoidHom.id _) :=
    mk_mem_periodicPts one_pos rfl
  obtain ⟨m, x, h⟩ := RootPairing.exists_isNormTranslation hper
  have hν := apply_up_right_apply_eq_of_isNormTranslation h
  refine ⟨fun i ↦ x (.up i), hν, fun i j hij ↦ ?_⟩
  obtain rfl | hne := eq_or_ne i j
  · simp
  -- the shift of the alcove along the root `(w j, w i)`
  have hs := (RootPairing.Base.isStraight_iff_forall_alcoveShift_nonneg (one_mem _)
    (fun f ↦ by simp) hper).1 hw ⟨(.up (w.right j), .up (w.right i)), by simpa using hne.symm⟩ (by
      rw [RootPairing.root'_newtonPoint h, diagonalRootDatum_root'_apply]
      refine div_nonneg (Int.cast_nonneg ?_) (Nat.cast_nonneg _)
      simpa [hν] using hij)
  rw [alcoveShift_diagonalExtendedAffineWeylGroupMulEquiv] at hs
  simp only [symm_apply_apply] at hs
  split_ifs at hs ⊢ <;> omega

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {σ : L →+* L}
  (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
  (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
  {b : GL (Fin (n + 1)) L} {u : Lˣ} (hu : (u : L) = algebraMap O L π)

/-- The Iwahori subgroup of `GL_n(L)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori (Fin (n + 1)) O)

include hσ hf hφ hπ hφπ hu hw

/-- **The Iwahori double coset of a straight element is a single `σ`-conjugacy class** under the
Iwahori subgroup `I`: every element of `I m I` is `σ`-conjugate to `m` by an element of `I`. -/
theorem exists_twistedConjugate_eq_iwahoriWeylLift_of_isStraight {x : GL (Fin (n + 1)) L}
    (hx : x ∈ DoubleCoset.doubleCoset (iwahoriWeylLift u w) I I) :
    ∃ g ∈ I, (GeneralLinearGroup.map σ).twistedConjugate x g = iwahoriWeylLift u w := by
  obtain ⟨ν, hν, hc⟩ := exists_fundamental_of_isStraight hw
  rw [iwahoriWeylLift_apply] at hx ⊢
  exact exists_twistedConjugate_eq_diagonal_mul_permutationGL hσ hf hφ hπ hφπ hu
    (fun i j ↦ by rw [hν, hν]) hc hx

/-- Every point of the affine Deligne–Lusztig set of `b` and a straight element `w` is the coset of
an element `g` with `g⁻¹ b σ(g) = m`. -/
theorem exists_twistedConjugate_eq_of_mem_affineDeligneLusztigPoints_of_isStraight
    {q : GL (Fin (n + 1)) L ⧸ I}
    (hq : q ∈ affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b (iwahoriWeylLift u w)) :
    ∃ g, (GeneralLinearGroup.map σ).twistedConjugate b g = iwahoriWeylLift u w ∧
      (g : GL (Fin (n + 1)) L ⧸ I) = q :=
  exists_twistedConjugate_eq_of_mem_affineDeligneLusztigPoints
    (fun _ ↦ exists_twistedConjugate_eq_iwahoriWeylLift_of_isStraight hw hσ hf hφ hπ hφπ hu) hq

/-- **Nonemptiness for straight elements.** The affine Deligne–Lusztig set of `b` and a straight
element `w` at Iwahori level is nonempty if and only if `b` is `σ`-conjugate to `m`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_of_isStraight :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b (iwahoriWeylLift u w)).Nonempty ↔
      TwistedConjClasses.mk (GeneralLinearGroup.map σ) b = .mk _ (iwahoriWeylLift u w) :=
  nonempty_affineDeligneLusztigPoints_iff_mk_eq_mk
    fun _ ↦ exists_twistedConjugate_eq_iwahoriWeylLift_of_isStraight hw hσ hf hφ hπ hφπ hu

variable (b) in
/-- **A single orbit.** The `σ`-centralizer of `b` acts transitively on the affine Deligne–Lusztig
set of `b` and a straight element at Iwahori level. -/
theorem isPretransitive_affineDeligneLusztigSubMulAction_of_isStraight :
    MulAction.IsPretransitive
      (@MulAction.stabilizer _ _ _ (GeneralLinearGroup.map σ).twistedConjAction b)
      (affineDeligneLusztigSubMulAction (GeneralLinearGroup.map σ) I b (iwahoriWeylLift u w)) :=
  isPretransitive_affineDeligneLusztigSubMulAction
    (fun _ ↦ exists_twistedConjugate_eq_iwahoriWeylLift_of_isStraight hw hσ hf hφ hπ hφπ hu) b

end DiscreteValuationRing

section WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [IsAlgClosed k] [CharP k p]
  {b : GL (Fin (n + 1)) K(p, k)} {u : K(p, k)ˣ} (hu : (u : K(p, k)) = p)

/-- The Iwahori subgroup of `GL_n(K(p, k))`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap (_root_.WittVector p k) K(p, k)))
    (iwahori (Fin (n + 1)) (_root_.WittVector p k))

include hu hw

/-- **The Iwahori double coset of a straight element over the Witt vectors** of an algebraically
closed field of characteristic `p`: every element of `I m I` is conjugate to `m` by an element of
`I`, twisted by the Frobenius of `K(p, k)`. Here `m` is the lift for the uniformizer `p`. -/
theorem exists_twistedConjugate_eq_iwahoriWeylLift_wittVector_of_isStraight
    {x : GL (Fin (n + 1)) K(p, k)}
    (hx : x ∈ DoubleCoset.doubleCoset (iwahoriWeylLift u w) I I) :
    ∃ g ∈ I, (GeneralLinearGroup.map φ(p, k)).twistedConjugate x g = iwahoriWeylLift u w :=
  exists_twistedConjugate_eq_iwahoriWeylLift_of_isStraight hw (O := _root_.WittVector p k)
    (φ := _root_.WittVector.frobenius) (f := 1)
    (_root_.WittVector.FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x ↦ by rw [_root_.WittVector.residue_frobenius, pow_one])
    (_root_.WittVector.irreducible p) (map_natCast _ p) (by rw [hu, map_natCast]) hx

/-- **Nonemptiness for straight elements over the Witt vectors** of an algebraically closed field of
characteristic `p`: the affine Deligne–Lusztig set of `b` and a straight element `w` at Iwahori
level is nonempty if and only if `b` is conjugate to `m`, twisted by the Frobenius of `K(p, k)`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_wittVector_of_isStraight :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map φ(p, k)) I b
      (iwahoriWeylLift u w)).Nonempty ↔
      TwistedConjClasses.mk (GeneralLinearGroup.map φ(p, k)) b = .mk _ (iwahoriWeylLift u w) :=
  nonempty_affineDeligneLusztigPoints_iff_mk_eq_mk
    fun _ ↦ exists_twistedConjugate_eq_iwahoriWeylLift_wittVector_of_isStraight hw hu

end WittVector

section LocalField

open MaxUnramifiedCompletion _root_.ValuativeRel

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π : 𝒪[E]} (hπ : Irreducible π)
  {b : GL (Fin (n + 1)) (Breve E)} {u : (Breve E)ˣ} (hu : (u : Breve E) = algebraMap E (Breve E) π)

/-- The arithmetic Frobenius of `Breve E`, acting entrywise on `GL_n(Breve E)`. -/
local notation "Φ" =>
  GeneralLinearGroup.map (n := Fin (n + 1)) (frobenius E : Breve E →+* Breve E)
/-- The Iwahori subgroup of `GL_n(Breve E)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E)))
    (iwahori (Fin (n + 1)) 𝒪[Breve E])

include hπ hu hw

/-- **The Iwahori double coset of a straight element over `Breve E`**: every element of `I m I` is
`σ`-conjugate to `m` by an element of `I`, for the arithmetic Frobenius `σ` of `Breve E` and the
lift `m` for a uniformizer of the nonarchimedean local field `E`. -/
theorem exists_twistedConjugate_eq_iwahoriWeylLift_breve_of_isStraight
    {x : GL (Fin (n + 1)) (Breve E)}
    (hx : x ∈ DoubleCoset.doubleCoset (iwahoriWeylLift u w) I I) :
    ∃ g ∈ I, (Φ).twistedConjugate x g = iwahoriWeylLift u w := by
  obtain ⟨p, f, _, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  rw [← Valuation.HasExtension.val_algebraMap (vA := valuation (Breve E)) π,
    ← Algebra.algebraMap_ofSubsemiring_apply] at hu
  exact exists_twistedConjugate_eq_iwahoriWeylLift_of_isStraight hw (O := 𝒪[Breve E])
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]))
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) hf hφ hπ.algebraMap_integer_breve (by simp)
    hu hx

/-- **Nonemptiness for straight elements over `Breve E`**: the affine Deligne–Lusztig set of `b` and
a straight element `w` at Iwahori level is nonempty if and only if `b` is `σ`-conjugate to `m`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_breve_of_isStraight :
    (affineDeligneLusztigPoints Φ I b (iwahoriWeylLift u w)).Nonempty ↔
      TwistedConjClasses.mk Φ b = .mk _ (iwahoriWeylLift u w) :=
  nonempty_affineDeligneLusztigPoints_iff_mk_eq_mk
    fun _ ↦ exists_twistedConjugate_eq_iwahoriWeylLift_breve_of_isStraight hw hπ hu

end LocalField

end TauCeti.ADLV
