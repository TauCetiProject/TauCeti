/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.AffineWeyl
public import TauCeti.GroupTheory.TwistedReduction
public import TauCeti.NumberTheory.HeckeStacks.ADLV.GenericClass.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.DoubleCoset.LengthAdditive
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.DoubleCoset.SimpleReflection
import TauCeti.NumberTheory.HeckeStacks.ADLV.Lang
import TauCeti.NumberTheory.HeckeStacks.ADLV.MinimalDisplacement
import TauCeti.NumberTheory.HeckeStacks.ADLV.ReductionPath
import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.IwahoriWeyl
import TauCeti.RingTheory.LocalRing.DifferenceEquation
import TauCeti.RingTheory.LocalRing.Frobenius.Lift
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# Affine Deligne–Lusztig sets of `GL_n` for elements of minimal length

Let `L` be the fraction field of a complete discrete valuation ring `O` with algebraically closed
residue field of characteristic `p`, and let `σ` be a lift of a nontrivial power of the Frobenius
which fixes a uniformizer `π`. Let `I` be the Iwahori subgroup of `GL_n(L)`, the matrices over `O`
that are upper triangular modulo `π`. An element `w` of the Iwahori–Weyl group `ℤ ^ n ⋊ S_n` has a
monomial lift `m` for the uniformizer `π` (`TauCeti.GeneralLinear.iwahoriWeylLift`). The Frobenius
acts trivially on this group.

The element `w` is *terminal* if no sequence of conjugations by simple affine reflections, none of
which increases the length, makes it shorter (`MonoidHom.IsTwistedTerminal`). An element of minimal
length in its conjugacy class is terminal (`MonoidHom.isTwistedTerminal_of_forall_length_le`).

This file proves that for a terminal `w` all elements of `I m I` are `σ`-conjugate to `m`. So for
`b ∈ GL_n(L)` the affine Deligne–Lusztig set `X_w(b) = {g I | g⁻¹ b σ(g) ∈ I m I}` is nonempty
exactly when `b` is `σ`-conjugate to `m`.

## The proof

Let `w` reduce to `g`: there is a sequence of conjugations by simple affine reflections, none of
which increases the length, from `w` to `g`. The multiplication rule for Iwahori double cosets shows
that `X_w(b)` is nonempty if `X_g(b)` is. If the lengths of `w` and `g` agree, then `g` also reduces
to `w`, and the converse holds. For a terminal `w` the lengths always agree. Every `w` reduces to an
element `g` which moves a point of the closed fundamental alcove by its Newton point, and for these
the statement is
`TauCeti.ADLV.exists_twistedReduces_forall_affineDeligneLusztigPoints_nonempty_iff`.

## Main results

* `TauCeti.ADLV.affineDeligneLusztigPoints_iwahoriWeylLift_nonempty_of_twistedReduces`: if `w`
  reduces to `g` and `X_g(b)` is nonempty, then `X_w(b)` is nonempty.
* `TauCeti.ADLV.affineDeligneLusztigPoints_iwahoriWeylLift_nonempty_iff_of_twistedReduces`: if
  moreover `g` is not shorter than `w`, then `X_w(b)` is nonempty if and only if `X_g(b)` is.
* `TauCeti.ADLV.occurringClasses_iwahoriWeylLift_eq_of_twistedReduces`: in this case the same
  classes occur for `w` and for `g`.
* `TauCeti.ADLV.occurringClasses_iwahoriWeylLift_mul_mul_of_length_eq`: conjugation by a simple
  affine reflection which preserves the length does not change the occurring classes.
* `TauCeti.ADLV.occurringClasses_iwahoriWeylLift_subset_of_hasReductionPath`: the classes which
  occur for the end of a reduction path occur for its beginning.
* `TauCeti.ADLV.mk_eq_mk_iwahoriWeylLift_of_isTwistedTerminal` and
  `TauCeti.ADLV.occurringClasses_iwahoriWeylLift_eq_singleton_of_isTwistedTerminal`: for a
  terminal `w` the elements of `I m I` are `σ`-conjugate to `m`, so only the class of `m` occurs.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_of_isTwistedTerminal` and
  `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_hasNewtonSlopes_of_isTwistedTerminal`: for
  a terminal `w` the set `X_w(b)` is nonempty if and only if `b` is `σ`-conjugate to `m`, or if and
  only if `b` has the Newton slopes `-x i / r`, where `w ^ r` is the translation by `x`. There are
  versions of the first criterion for the fraction field of the Witt vectors of an algebraically
  closed field, and for the completion `Breve E` of the maximal unramified extension of a
  nonarchimedean local field `E` of any characteristic.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, §2 for the reduction method and Theorem 4.8 for elements of minimal length.
* X. He and S. Nie, *Minimal length elements of extended affine Weyl groups*, Compositio Math. 150
  (2014), 1903–1927.
-/

public section

open Equiv Function IsLocalRing Matrix MonoidHom TauCeti.GeneralLinear
open scoped Isocrystal MatrixGroups

namespace TauCeti.ADLV

universe v

variable {n : ℕ} [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
  {w g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}

/-! ### Nonemptiness along reductions -/

section LocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O] {ϖ : O} {L : Type*} [CommRing L] [Algebra O L]
  {σ : L →+* L} {b : GL (Fin (n + 1)) L} {u : Lˣ}

/-- The Iwahori subgroup of `GL_(n+1)(L)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori (Fin (n + 1)) O)

/-- The hypotheses of the general theorems on reductions for the lifts of the elements of the
Iwahori–Weyl group: the products with a simple affine reflection which increase the length, on both
sides, and the exchange property. -/
private theorem iwahoriWeylLift_simple_mul_and_mul_simple_and_exchange
    (hϖ : maximalIdeal O = Ideal.span {ϖ}) (hu : (u : L) = algebraMap O L ϖ) :
    let ℓ := (diagonalRootBase.{v} n).iwahoriWeylLength
    let j := (iwahoriWeylLift u).comp
      (diagonalExtendedAffineWeylGroupMulEquiv.{v} (n + 1)).symm.toMonoidHom
    let s := fun s ↦ Subgroup.inclusion (RootPairing.affineWeylGroup_le_extendedAffineWeylGroup _)
      ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s)
    (∀ k x, ℓ x < ℓ (s k * x) →
      ∀ g ∈ I, j (s k) * g * j x ∈ DoubleCoset.doubleCoset (j (s k * x)) I I) ∧
    (∀ k x, ℓ x < ℓ (x * MonoidHom.id _ (s k)) → ∀ g ∈ I, j x * g * j (MonoidHom.id _ (s k)) ∈
      DoubleCoset.doubleCoset (j (x * MonoidHom.id _ (s k))) I I) ∧
    ∀ k x, ℓ (s k * x * (MonoidHom.id _ (s k))⁻¹) ≤ ℓ x →
      ℓ (s k * x) < ℓ x ∨ ℓ (x * MonoidHom.id _ (s k)) < ℓ x ∨
        s k * x = x * MonoidHom.id _ (s k) := by
  intro ℓ j s
  let e := diagonalExtendedAffineWeylGroupMulEquiv.{v} (n + 1)
  have hj (w) : j (e w) = iwahoriWeylLift u w := congrArg _ (e.symm_apply_apply w)
  have hmul (x y) (h : ℓ (x * y) = ℓ x + ℓ y) :
      ∀ k ∈ I, j x * k * j y ∈ DoubleCoset.doubleCoset (j (x * y)) I I := by
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [← map_mul] at h
    rw [← map_mul, hj, hj, hj]
    exact fun k hk ↦
      iwahoriWeylLift_mul_mul_mem_doubleCoset_of_iwahoriWeylLength_mul_eq.{v} hϖ hu h hk
  have hs (k) : ℓ (s k) = 1 := by
    simp only [ℓ, s, RootPairing.Base.iwahoriWeylLength_inclusion_affineWeylGroup,
      CoxeterSystem.length_simple]
  refine ⟨fun k x h ↦ hmul _ _ ?_, fun k x h ↦ hmul _ _ ?_, fun k x h ↦ ?_⟩
  · have : ℓ (s k * x) = ℓ x + 1 ∨ ℓ (s k * x) + 1 = ℓ x :=
      (diagonalRootBase.{v} n).iwahoriWeylLength_inclusion_simple_mul k x
    have := hs k
    omega
  · rw [id_apply] at h ⊢
    have : ℓ (x * s k) = ℓ x + 1 ∨ ℓ (x * s k) + 1 = ℓ x :=
      (diagonalRootBase.{v} n).iwahoriWeylLength_mul_inclusion_simple x k
    have := hs k
    omega
  · refine (diagonalRootBase.{v}
      n).iwahoriWeylLength_lt_or_lt_or_inclusion_simple_mul_eq_mul_inclusion_simple ?_
    rwa [id_apply, RootPairing.Base.inv_inclusion_simple] at h

/-- **Nonemptiness propagates backwards along reductions.** Let `O` be a local ring whose maximal
ideal is generated by `ϖ`, let `u` be the image of `ϖ` in the `O`-algebra `L`, and let `σ` be an
endomorphism of `L` which fixes `u` and preserves the Iwahori subgroup `I` of `GL_(n+1)(L)`. Suppose
that `w` reduces to `g` by conjugations with simple affine reflections, none of which increases the
length. If the affine Deligne–Lusztig set of `b` and `g` at Iwahori level is nonempty, then so is
the one of `b` and `w`. -/
theorem affineDeligneLusztigPoints_iwahoriWeylLift_nonempty_of_twistedReduces
    (hσ : (I).map (GeneralLinearGroup.map σ) = I) (hϖ : maximalIdeal O = Ideal.span {ϖ})
    (hu : (u : L) = algebraMap O L ϖ) (hσu : σ u = u)
    (hwg : (MonoidHom.id _).TwistedReduces (diagonalRootBase.{v} n).iwahoriWeylLength
      (fun s ↦ Subgroup.inclusion (RootPairing.affineWeylGroup_le_extendedAffineWeylGroup _)
        ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s))
      (diagonalExtendedAffineWeylGroupMulEquiv _ w) (diagonalExtendedAffineWeylGroupMulEquiv _ g))
    (hg : (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b
      (iwahoriWeylLift u g)).Nonempty) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b (iwahoriWeylLift u w)).Nonempty := by
  obtain ⟨hleft, hright, hexch⟩ :=
    iwahoriWeylLift_simple_mul_and_mul_simple_and_exchange.{v} (n := n) hϖ hu
  have h := affineDeligneLusztigPoints_nonempty_of_twistedReduces (b := b) hσ
    (fun _ ↦ map_iwahoriWeylLift_of_apply_eq hσu _)
    (RootPairing.Base.inclusion_simple_mul_self _) hleft hright hexch hwg
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h
  exact h hg

/-- **Nonemptiness is invariant under reductions which preserve the length.** Let `O` be a local
ring whose maximal ideal is generated by `ϖ`, let `u` be the image of `ϖ` in the `O`-algebra `L`,
and let `σ` be an endomorphism of `L` which fixes `u` and preserves the Iwahori subgroup `I` of
`GL_(n+1)(L)`. Suppose that `w` reduces to `g` by conjugations with simple affine reflections, none
of which increases the length, and that `g` is not shorter than `w`. Then the affine Deligne–Lusztig
set of `b` and `w` at Iwahori level is nonempty if and only if the one of `b` and `g` is. -/
theorem affineDeligneLusztigPoints_iwahoriWeylLift_nonempty_iff_of_twistedReduces
    (hσ : (I).map (GeneralLinearGroup.map σ) = I) (hϖ : maximalIdeal O = Ideal.span {ϖ})
    (hu : (u : L) = algebraMap O L ϖ) (hσu : σ u = u)
    (hwg : (MonoidHom.id _).TwistedReduces (diagonalRootBase.{v} n).iwahoriWeylLength
      (fun s ↦ Subgroup.inclusion (RootPairing.affineWeylGroup_le_extendedAffineWeylGroup _)
        ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s))
      (diagonalExtendedAffineWeylGroupMulEquiv _ w) (diagonalExtendedAffineWeylGroupMulEquiv _ g))
    (hle : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv _ w) ≤
      (diagonalRootBase.{v} n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv _ g)) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b (iwahoriWeylLift u w)).Nonempty ↔
      (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b
        (iwahoriWeylLift u g)).Nonempty :=
  ⟨affineDeligneLusztigPoints_iwahoriWeylLift_nonempty_of_twistedReduces hσ hϖ hu hσu
    (hwg.symm_of_length_le (fun s ↦ ⟨s, by rw [← map_inv, CoxeterSystem.inv_simple]⟩) hle),
    affineDeligneLusztigPoints_iwahoriWeylLift_nonempty_of_twistedReduces hσ hϖ hu hσu hwg⟩

/-- **Reductions which preserve the length do not change the occurring classes.** Let `O` be a local
ring whose maximal ideal is generated by `ϖ`, let `u` be the image of `ϖ` in the `O`-algebra `L`,
and let `σ` be an endomorphism of `L` which fixes `u` and preserves the Iwahori subgroup `I` of
`GL_(n+1)(L)`. Suppose that `w` reduces to `g` by conjugations with simple affine reflections, none
of which increases the length, and that `g` is not shorter than `w`. Then the same classes occur for
`w` and for `g`. -/
theorem occurringClasses_iwahoriWeylLift_eq_of_twistedReduces
    (hσ : (I).map (GeneralLinearGroup.map σ) = I) (hϖ : maximalIdeal O = Ideal.span {ϖ})
    (hu : (u : L) = algebraMap O L ϖ) (hσu : σ u = u)
    (hwg : (MonoidHom.id _).TwistedReduces (diagonalRootBase.{v} n).iwahoriWeylLength
      (fun s ↦ Subgroup.inclusion (RootPairing.affineWeylGroup_le_extendedAffineWeylGroup _)
        ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s))
      (diagonalExtendedAffineWeylGroupMulEquiv _ w) (diagonalExtendedAffineWeylGroupMulEquiv _ g))
    (hle : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv _ w) ≤
      (diagonalRootBase.{v} n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv _ g)) :
    occurringClasses (GeneralLinearGroup.map σ) I (iwahoriWeylLift u w) =
      occurringClasses (GeneralLinearGroup.map σ) I (iwahoriWeylLift u g) := by
  refine Set.ext ((TwistedConjClasses.mk_surjective _).forall.2 fun b ↦ ?_)
  rw [mk_mem_occurringClasses_iff, mk_mem_occurringClasses_iff]
  exact affineDeligneLusztigPoints_iwahoriWeylLift_nonempty_iff_of_twistedReduces hσ hϖ hu hσu hwg
    hle

/-- **Conjugation by a simple reflection** `t` of the affine Weyl group which preserves the length
of `w` does not change the classes which occur for `w`. Here `O` is a local ring whose maximal ideal
is generated by `ϖ`, `u` is the image of `ϖ` in the `O`-algebra `L`, and `σ` is an endomorphism of
`L` which fixes `u` and preserves the Iwahori subgroup `I` of `GL_(n+1)(L)`. -/
theorem occurringClasses_iwahoriWeylLift_mul_mul_of_length_eq
    (hσ : (I).map (GeneralLinearGroup.map σ) = I) (hϖ : maximalIdeal O = Ideal.span {ϖ})
    (hu : (u : L) = algebraMap O L ϖ) (hσu : σ u = u) (s : Option (Fin n))
    (hw : (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{v} _
        (affineSimpleReflection n s * w * affineSimpleReflection n s)) =
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w)) :
    occurringClasses (GeneralLinearGroup.map σ) I
        (iwahoriWeylLift u (affineSimpleReflection n s * w * affineSimpleReflection n s)) =
      occurringClasses (GeneralLinearGroup.map σ) I (iwahoriWeylLift u w) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨t, ht⟩ := exists_inclusion_simple_eq_affineSimpleReflection.{v} hn s
  have hconj : Subgroup.inclusion (RootPairing.affineWeylGroup_le_extendedAffineWeylGroup _)
        ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple t) *
      diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w *
      (MonoidHom.id _ (Subgroup.inclusion
        (RootPairing.affineWeylGroup_le_extendedAffineWeylGroup _)
        ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple t)))⁻¹ =
      diagonalExtendedAffineWeylGroupMulEquiv _
        (affineSimpleReflection n s * w * affineSimpleReflection n s) := by
    rw [MonoidHom.id_apply, RootPairing.Base.inv_inclusion_simple, ht, ← map_mul, ← map_mul]
  refine (occurringClasses_iwahoriWeylLift_eq_of_twistedReduces.{v} hσ hϖ hu hσu ?_ hw.ge).symm
  rw [← hconj] at hw ⊢
  exact (TwistedReduces.refl _).conj t hw.le

/-- **Occurring classes along a reduction path**: if there is a reduction path from `w` to `g` by
simple affine reflections, then the classes which occur for `g` occur for `w`. Here `O` is a local
ring whose maximal ideal is generated by `ϖ`, `u` is the image of `ϖ` in the `O`-algebra `L`, and
`σ` is an endomorphism of `L` which fixes `u` and preserves the Iwahori subgroup `I` of
`GL_(n+1)(L)`. -/
theorem occurringClasses_iwahoriWeylLift_subset_of_hasReductionPath
    (hσ : (I).map (GeneralLinearGroup.map σ) = I) (hϖ : maximalIdeal O = Ideal.span {ϖ})
    (hu : (u : L) = algebraMap O L ϖ) (hσu : σ u = u) {m : ℕ}
    (hwg : (MonoidHom.id _).HasReductionPath (diagonalRootBase.{v} n).iwahoriWeylLength
      (fun s ↦ Subgroup.inclusion (RootPairing.affineWeylGroup_le_extendedAffineWeylGroup _)
        ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s)) m
      (diagonalExtendedAffineWeylGroupMulEquiv _ w) (diagonalExtendedAffineWeylGroupMulEquiv _ g)) :
    occurringClasses (GeneralLinearGroup.map σ) I (iwahoriWeylLift u g) ⊆
      occurringClasses (GeneralLinearGroup.map σ) I (iwahoriWeylLift u w) := by
  obtain ⟨hleft, hright, hexch⟩ :=
    iwahoriWeylLift_simple_mul_and_mul_simple_and_exchange.{v} (n := n) hϖ hu
  refine (TwistedConjClasses.mk_surjective _).forall.2 fun b hg ↦ ?_
  rw [mk_mem_occurringClasses_iff] at hg ⊢
  have h := affineDeligneLusztigPoints_nonempty_of_hasReductionPath (b := b) hσ
    (fun _ ↦ map_iwahoriWeylLift_of_apply_eq hσu _)
    (RootPairing.Base.inclusion_simple_mul_self _) hleft hright (fun k ↦ ?_)
    (fun k x h ↦ hexch k x h.le) hwg
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h
    exact h hg
  · obtain ⟨t, ht⟩ := exists_affineSimpleReflection_eq_inclusion_simple k
    simpa only [← ht, id_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] using
      exists_mem_iwahori_affineSimpleReflection_mul_mul_mem_doubleCoset hu t

end LocalRing

/-! ### Terminal elements -/

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {σ : L →+* L}
  (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
  (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
  {b : GL (Fin (n + 1)) L} {u : Lˣ} (hu : (u : L) = algebraMap O L π)
  (hw : (MonoidHom.id _).IsTwistedTerminal (diagonalRootBase.{v} n).iwahoriWeylLength
    (fun s ↦ Subgroup.inclusion (RootPairing.affineWeylGroup_le_extendedAffineWeylGroup _)
      ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s))
    (diagonalExtendedAffineWeylGroupMulEquiv _ w))

/-- The Iwahori subgroup of `GL_(n+1)(L)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori (Fin (n + 1)) O)

include hσ hf hφ hπ hφπ hu hw

/-- **The Iwahori double coset of a terminal element lies in a single `σ`-conjugacy class** of
`GL_(n+1)(L)`: every element of `I m I` is `σ`-conjugate to the lift `m` of `w`. This applies to
the elements `w` of minimal length in their conjugacy class. -/
theorem mk_eq_mk_iwahoriWeylLift_of_isTwistedTerminal {x : GL (Fin (n + 1)) L}
    (hx : x ∈ DoubleCoset.doubleCoset (iwahoriWeylLift u w) I I) :
    TwistedConjClasses.mk (GeneralLinearGroup.map σ) x = .mk _ (iwahoriWeylLift u w) := by
  obtain ⟨g, hwg, hg⟩ :=
    exists_twistedReduces_forall_affineDeligneLusztigPoints_nonempty_iff hσ hf hφ hπ hφπ hu w
  rw [← hg, ← affineDeligneLusztigPoints_iwahoriWeylLift_nonempty_iff_of_twistedReduces
    (map_map_algebraMap_iwahori_of_surjective hσ
      (IsLocalRing.surjective_of_residue_eq_pow hφ hπ.maximalIdeal_eq hφπ))
    hπ.maximalIdeal_eq hu (by rw [hu, hσ, hφπ]) hwg (isTwistedTerminal_iff.1 hw _ hwg),
    ← mk_mem_occurringClasses_iff]
  exact mem_occurringClasses_iff.2 ⟨x, hx, rfl⟩

/-- **The occurring classes of a terminal element**: only the class of its lift occurs. This applies
to the elements of minimal length in their conjugacy class. -/
theorem occurringClasses_iwahoriWeylLift_eq_singleton_of_isTwistedTerminal :
    occurringClasses (GeneralLinearGroup.map σ) I (iwahoriWeylLift u w) =
      {.mk _ (iwahoriWeylLift u w)} := by
  refine Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.2 (mk_self_mem_occurringClasses _ _ _))
  rintro c hc
  obtain ⟨x, hx, rfl⟩ := mem_occurringClasses_iff.1 hc
  exact mk_eq_mk_iwahoriWeylLift_of_isTwistedTerminal hσ hf hφ hπ hφπ hu hw hx

/-- **Nonemptiness for terminal elements**, in particular for elements of minimal length in their
conjugacy class: the affine Deligne–Lusztig set of `b` and `w` at Iwahori level is nonempty if and
only if `b` is `σ`-conjugate to the lift of `w`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_of_isTwistedTerminal :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b (iwahoriWeylLift u w)).Nonempty ↔
      TwistedConjClasses.mk (GeneralLinearGroup.map σ) b = .mk _ (iwahoriWeylLift u w) :=
  affineDeligneLusztigPoints_nonempty_iff_of_forall_mk_eq fun _ ↦
    mk_eq_mk_iwahoriWeylLift_of_isTwistedTerminal hσ hf hφ hπ hφπ hu hw

/-- **Nonemptiness for terminal elements in terms of Newton slopes.** Let `w` be terminal, for
instance of minimal length in its conjugacy class, and let `w ^ r` be the translation by `x`, for
some `r ≠ 0`. The affine Deligne–Lusztig set of `b` and `w` at Iwahori level is nonempty if and only
if `b` has the Newton slopes `-x i / r`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_hasNewtonSlopes_of_isTwistedTerminal
    {r : ℕ} (hr : r ≠ 0) {x : Fin (n + 1) → Multiplicative ℤ}
    (hwr : w ^ r = SemidirectProduct.inl x) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b (iwahoriWeylLift u w)).Nonempty ↔
      (TwistedConjClasses.mk (GeneralLinearGroup.map σ) b).HasNewtonSlopes (algebraMap O L π)
        fun i ↦ ((-(x i).toAdd : ℤ) / r : ℚ) := by
  have hσπ : σ (algebraMap O L π) = algebraMap O L π := by rw [hσ, hφπ]
  have h := TwistedConjClasses.hasNewtonSlopes_mk_iwahoriWeylLift_of_pow_eq_inl hu hσπ hr hwr
  rw [affineDeligneLusztigPoints_nonempty_iff_of_isTwistedTerminal hσ hf hφ hπ hφπ hu hw]
  exact ⟨fun hb ↦ hb ▸ h, fun hb ↦ hb.eq_of_hasNewtonSlopes hσπ
    (fun _ ↦ IsLocalRing.exists_minimalPeriod_eq_of_injective (IsFractionRing.injective O L)
      hσ hf hφ) h⟩

end DiscreteValuationRing

section WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [IsAlgClosed k] [CharP k p]

/-- **Nonemptiness for terminal elements over the Witt vectors** of an algebraically closed field of
characteristic `p`. Let `w` be terminal, for instance of minimal length in its conjugacy class. The
affine Deligne–Lusztig set of `b` and `w` at Iwahori level is nonempty if and only if `b` is
conjugate to the lift of `w` for the uniformizer `p`, twisted by the Frobenius of `K(p, k)`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_wittVector_of_isTwistedTerminal
    {b : GL (Fin (n + 1)) K(p, k)} {u : K(p, k)ˣ} (hu : (u : K(p, k)) = p)
    (hw : (MonoidHom.id _).IsTwistedTerminal (diagonalRootBase.{v} n).iwahoriWeylLength
      (fun s ↦ Subgroup.inclusion (RootPairing.affineWeylGroup_le_extendedAffineWeylGroup _)
        ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s))
      (diagonalExtendedAffineWeylGroupMulEquiv _ w)) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map φ(p, k))
      ((iwahori (Fin (n + 1)) (_root_.WittVector p k)).map
        (GeneralLinearGroup.map (algebraMap (_root_.WittVector p k) K(p, k)))) b
      (iwahoriWeylLift u w)).Nonempty ↔
      TwistedConjClasses.mk (GeneralLinearGroup.map φ(p, k)) b = .mk _ (iwahoriWeylLift u w) :=
  affineDeligneLusztigPoints_nonempty_iff_of_isTwistedTerminal
    (φ := _root_.WittVector.frobenius) (f := 1)
    (_root_.WittVector.FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x ↦ by rw [_root_.WittVector.residue_frobenius, pow_one])
    (_root_.WittVector.irreducible p) (map_natCast _ p) (by rw [hu, map_natCast]) hw

end WittVector

section LocalField

open MaxUnramifiedCompletion _root_.ValuativeRel

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- **Nonemptiness for terminal elements over `Breve E`**, for the arithmetic Frobenius `σ` of a
nonarchimedean local field `E` of any characteristic. Let `w` be terminal, for instance of minimal
length in its conjugacy class. The affine Deligne–Lusztig set of `b` and `w` at Iwahori level is
nonempty if and only if `b` is `σ`-conjugate to the lift of `w` for a uniformizer of `E`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_breve_of_isTwistedTerminal
    {π : 𝒪[E]} (hπ : Irreducible π) {b : GL (Fin (n + 1)) (Breve E)} {u : (Breve E)ˣ}
    (hu : (u : Breve E) = algebraMap E (Breve E) π)
    (hw : (MonoidHom.id _).IsTwistedTerminal (diagonalRootBase.{v} n).iwahoriWeylLength
      (fun s ↦ Subgroup.inclusion (RootPairing.affineWeylGroup_le_extendedAffineWeylGroup _)
        ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s))
      (diagonalExtendedAffineWeylGroupMulEquiv _ w)) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E))
      ((iwahori (Fin (n + 1)) 𝒪[Breve E]).map
        (GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E)))) b
      (iwahoriWeylLift u w)).Nonempty ↔
      TwistedConjClasses.mk (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E)) b =
        .mk _ (iwahoriWeylLift u w) := by
  refine of_integer_breve (E := E) fun hσ hf hφ h ↦ ?_
  obtain ⟨ϖ, hϖ, hφϖ, hϖπ⟩ := h hπ
  exact affineDeligneLusztigPoints_nonempty_iff_of_isTwistedTerminal hσ hf hφ hϖ hφϖ
    (hu.trans hϖπ.symm) hw

end LocalField

end TauCeti.ADLV
