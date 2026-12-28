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
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.NewtonSlopes
public import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.Dynamics.PeriodicPts.MulHom
import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Straight.Classes
import TauCeti.LinearAlgebra.TensorProduct.Torsion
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
its Newton point. In coordinates this says that `m` is fundamental for the parabolic subgroup of the
Newton point (`TauCeti.GeneralLinear.isStraight_diagonalExtendedAffineWeylGroupMulEquiv_iff`), and
the result follows from
`TauCeti.ADLV.exists_twistedConjugate_eq_iwahoriWeylLift_of_forall_ite_le`.

The lifts of two straight elements are `σ`-conjugate in `GL_n(L)` exactly when the elements are
conjugate in the Iwahori–Weyl group. This holds over every field `L` with an endomorphism `σ` which
fixes `π` and preserves a valuation with `v π ≠ 1`. The Newton slopes of the lift of `w` are read
off from a power of `w` which is a translation, and they determine the dominant Newton point of `w`.

The statement about `I m I` and the nonemptiness criterion are also stated for the fraction field of
the Witt vectors of an algebraically closed field, and for the completion `Breve E` of the maximal
unramified extension of a nonarchimedean local field `E` of any characteristic.

## Main results

* `TauCeti.ADLV.hasNewtonSlopes_mk_iwahoriWeylLift`: the Newton slopes of the lift of any element of
  the Iwahori–Weyl group.
* `TauCeti.ADLV.dominantNewtonPoint_eq_of_mk_iwahoriWeylLift_eq`: elements with `σ`-conjugate lifts
  have the same dominant Newton point.
* `TauCeti.ADLV.mk_iwahoriWeylLift_eq_mk_iwahoriWeylLift_iff_of_isStraight`: the lifts of straight
  elements are `σ`-conjugate if and only if the elements are conjugate.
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
  179 (2014), 367–404, §3, in particular Theorem 3.3, and Theorem 4.8.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, Theorem 3.2.
* U. Görtz, T. J. Haines, R. E. Kottwitz and D. C. Reuman, *Affine Deligne–Lusztig varieties in
  affine flag varieties*, Compositio Math. 146 (2010), 1339–1382, §13.
* S. Nie, *Fundamental elements of an affine Weyl group*, Math. Ann. 362 (2015), 485–499,
  Theorem 1.3.
-/

public section

open Equiv Function IsLocalRing Matrix MonoidHom TauCeti.GeneralLinear
open scoped Isocrystal MatrixGroups TensorProduct

namespace TauCeti.ADLV

universe v

/-! ### The classes of the lifts -/

section Lift

variable {n : ℕ} {L : Type*} [Field L] {σ : L →+* L} {u : Lˣ} (hu : σ u = u)
  {w w' : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)}

include hu

/-- **The Newton slopes of the lift of `w`**: if `w ^ m` is the translation by `x`, for some
`m ≠ 0`, then the slopes are the numbers `-x i / m`. Here `σ` fixes the element `u` which defines
the lift. -/
theorem hasNewtonSlopes_mk_iwahoriWeylLift {m : ℕ} {x : ULift.{v} (Fin n) → ℤ}
    (h : (diagonalRootDatum.{v} n).extendedAffineWeylGroup.subtype.IsNormTranslation
      (.id _) (diagonalExtendedAffineWeylGroupMulEquiv n w) m x) :
    (TwistedConjClasses.mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w)).HasNewtonSlopes
      (u : L) fun i ↦ ((-x (.up i) : ℤ) / m : ℚ) := by
  -- the `m`-th power of `w` is the translation by `x`
  have hw : (MonoidHom.id _).twistedNorm m w = .inl fun i ↦ .ofAdd (x (.up i)) := by
    refine (diagonalExtendedAffineWeylGroupMulEquiv.{v} n).injective ?_
    rw [diagonalExtendedAffineWeylGroupMulEquiv_inl]
    exact (map_twistedNorm (diagonalExtendedAffineWeylGroupMulEquiv.{v} n).toMonoidHom
      (τ' := .id _) (fun _ ↦ by simp) m w).trans
        (RootPairing.twistedNorm_eq_cocharacterTranslation h)
  refine TwistedConjClasses.hasNewtonSlopes_mk.2
    (LinearMap.hasNewtonSlopes_of_twistedNorm_toMatrix_eq_diagonal (Pi.basisFun L _) h.ne_zero ?_)
  rw [toMatrix_basisFun_mulVecSemilinear, ← Units.coeHom_apply,
    ← map_twistedNorm (Units.coeHom _) (τ := GeneralLinearGroup.map σ) (fun g ↦ by ext; simp),
    ← map_twistedNorm (iwahoriWeylLift u) (τ := .id _)
      (fun g ↦ by rw [map_iwahoriWeylLift_of_apply_eq hu, id_apply]), hw]
  simp [iwahoriWeylLift_inl]

/-- **Elements with `σ`-conjugate lifts have the same dominant Newton point.** Here `σ` fixes the
element `u` which defines the lifts and preserves a valuation `v` with `v u ≠ 1`. -/
theorem dominantNewtonPoint_eq_of_mk_iwahoriWeylLift_eq {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x)
    (hvu : v u ≠ 1) (b : (diagonalRootDatum.{v} n).Base)
    (h : TwistedConjClasses.mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w) =
      .mk _ (iwahoriWeylLift u w')) :
    b.dominantNewtonPoint (.id _) (diagonalExtendedAffineWeylGroupMulEquiv n w) =
      b.dominantNewtonPoint (.id _) (diagonalExtendedAffineWeylGroupMulEquiv n w') := by
  have := (diagonalRootDatum.{v} n).finite_weylGroup_of_base b
  let e := diagonalExtendedAffineWeylGroupMulEquiv.{v} n
  obtain ⟨m, x, hx⟩ := RootPairing.exists_isNormTranslation (mem_periodicPts_monoidHom_id (e w))
  obtain ⟨m', x', hx'⟩ := RootPairing.exists_isNormTranslation (mem_periodicPts_monoidHom_id (e w'))
  replace hx := hx.mul_right hx'.ne_zero
  replace hx' := mul_comm m m' ▸ hx'.mul_right (left_ne_zero_of_mul hx.ne_zero)
  -- the translation vectors for a common exponent agree up to a permutation `τ`
  obtain ⟨τ, hτ⟩ := (hasNewtonSlopes_mk_iwahoriWeylLift hu hx).exists_equiv hv hvu
    (h ▸ hasNewtonSlopes_mk_iwahoriWeylLift hu hx')
  replace hτ (i) : (m • x') (.up (τ i)) = (m' • x) (.up i) := by
    have := congrFun hτ i
    rw [Function.comp_apply, div_left_inj₀ (Nat.cast_ne_zero.2 hx.ne_zero)] at this
    exact neg_injective (by exact_mod_cast this)
  -- so the conjugate of `w'` by `τ⁻¹` has the same norm as `w`
  have hinl (y : ULift.{v} (Fin n) → ℤ) : (diagonalRootDatum n).cocharacterTranslation (.ofAdd y) =
      e (.inl fun i ↦ .ofAdd (y (.up i))) := by simp [e]
  have ht : (diagonalRootDatum.{v} n).extendedAffineWeylGroup.subtype.IsNormTranslation (.id _)
      (e (.inr τ⁻¹) * e w' * (MonoidHom.id _ (e (.inr τ⁻¹)))⁻¹) (m * m') (m' • x) := by
    have : e (.inr τ⁻¹) * (diagonalRootDatum n).cocharacterTranslation (.ofAdd (m • x')) *
        (e (.inr τ⁻¹))⁻¹ = (diagonalRootDatum n).cocharacterTranslation (.ofAdd (m' • x)) := by
      rw [hinl, hinl, ← map_inv, ← map_mul, ← map_mul]
      congr 1
      ext i <;> simp [← hτ]
    refine ⟨hx.ne_zero, by simp [IsPeriodicPt, IsFixedPt], ?_⟩
    rw [id_apply, twistedNorm_mul_mul_inv_of_apply_eq_self _ (id_apply _ _),
      RootPairing.twistedNorm_eq_cocharacterTranslation hx', this]
    simp
  rw [← b.dominantNewtonPoint_mul_mul_inv (e w') (mem_periodicPts_monoidHom_id (e (.inr τ⁻¹))),
    b.dominantNewtonPoint_eq_tmul hx, b.dominantNewtonPoint_eq_tmul ht]

end Lift

variable {n : ℕ} [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
  {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
  (hw : (MonoidHom.id _).IsStraight (diagonalRootBase n).iwahoriWeylLength
    (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w))

include hw in
/-- **The straight conjugacy classes embed into the `σ`-conjugacy classes of `GL_n(L)`**: the lifts
of two straight elements are `σ`-conjugate if and only if the elements are conjugate in the
Iwahori–Weyl group. Here `σ` fixes the element `u` which defines the lifts and preserves a valuation
`v` with `v u ≠ 1`. -/
theorem mk_iwahoriWeylLift_eq_mk_iwahoriWeylLift_iff_of_isStraight {L : Type*} [Field L]
    {σ : L →+* L} {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}
    (hv : ∀ x, v (σ x) = v x) {u : Lˣ} (hu : σ u = u) (hvu : v u ≠ 1)
    {w' : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (hw' : (MonoidHom.id _).IsStraight (diagonalRootBase n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w')) :
    TwistedConjClasses.mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w) =
        .mk _ (iwahoriWeylLift u w') ↔
      TwistedConjClasses.mk (.id _) (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w) =
        .mk _ (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w') := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- the dominant Newton points agree, so the Kottwitz classes agree up to torsion
    have hν := dominantNewtonPoint_eq_of_mk_iwahoriWeylLift_eq hu hv hvu (diagonalRootBase.{v} n) h
    let P := diagonalRootDatum.{v} (n + 1)
    let μ : Unit →* P.Aut := 1
    have hσ (f : P.extendedAffineWeylGroup) :
        MonoidHom.id _ f = P.conjExtendedAffineWeylGroup (μ ()) f := by simp [μ]
    refine (RootPairing.Base.twistedConjClasses_mk_eq_mk_iff_of_isStraight (φ := ()) (one_mem _)
      IsOfFinOrder.one (fun _ ↦ one_mem _) hσ hw hw').2 ⟨hν, ?_⟩
    have := P.finite_weylGroup_of_base (diagonalRootBase n)
    have hex (g : P.extendedAffineWeylGroup) := RootPairing.exists_isNormTranslation
      (mem_periodicPts_monoidHom_id g)
    have hκ := congrArg ((P.hodgeSharp μ).baseChange ℚ) hν
    rw [RootPairing.Base.baseChange_hodgeSharp_dominantNewtonPoint (fun _ ↦ rfl) _ (hex _),
      RootPairing.Base.baseChange_hodgeSharp_dominantNewtonPoint (fun _ ↦ rfl) _ (hex _),
      ← sub_eq_zero, ← TensorProduct.tmul_sub, one_tmul_eq_zero_iff_isOfFinAddOrder, ← map_sub,
      isOfFinAddOrder_iff_nsmul_eq_zero] at hκ
    obtain ⟨k, hk, hκ⟩ := hκ
    -- the fundamental group of `GL_n` is torsion-free
    have hker (x) : P.hodgeSharp μ x = 0 ↔ ∑ i, x i = 0 := by
      rw [← map_zero (P.hodgeSharp μ),
        P.hodgeSharp_eq_hodgeSharp_iff_exists_mem_corootSpan (φ := ()) μ fun _ ↦ one_mem _]
      have h1 (z) : (RootPairing.Equiv.coweightEquiv (1 : P.Aut)).symm z = z :=
        (LinearEquiv.symm_apply_eq _).2
          (LinearMap.congr_fun (RootPairing.Equiv.coweightEquiv_one P) z).symm
      simp [μ, h1, P, mem_corootSpan_diagonalRootDatum_iff]
    rw [← map_nsmul, hker] at hκ
    rw [← sub_eq_zero, ← map_sub, hker]
    simpa [← Finset.mul_sum, hk.ne'] using hκ
  · simpa using congrArg (TwistedConjClasses.map ((iwahoriWeylLift u).comp
      (diagonalExtendedAffineWeylGroupMulEquiv.{v} (n + 1)).symm.toMonoidHom) (by
        ext1 g; simp [-map_iwahoriWeylLift, map_iwahoriWeylLift_of_apply_eq hu])) h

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
  have := (diagonalRootDatum.{v} (n + 1)).finite_weylGroup_of_base (diagonalRootBase n)
  -- `y` is a positive multiple of the Newton point of `w`
  obtain ⟨m, y, h⟩ := RootPairing.exists_isNormTranslation <|
    mem_periodicPts_monoidHom_id (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w)
  exact exists_twistedConjugate_eq_iwahoriWeylLift_of_forall_ite_le hσ hf hφ hπ hφπ hu
    (ν := fun i ↦ y (.up i)) (fun i j ↦ by simp [apply_up_right_apply_eq_of_isNormTranslation h])
    ((isStraight_diagonalExtendedAffineWeylGroupMulEquiv_iff h).1 hw) hx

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
  affineDeligneLusztigPoints_nonempty_iff_mk_eq_mk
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
  affineDeligneLusztigPoints_nonempty_iff_mk_eq_mk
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
  affineDeligneLusztigPoints_nonempty_iff_mk_eq_mk
    fun _ ↦ exists_twistedConjugate_eq_iwahoriWeylLift_breve_of_isStraight hw hπ hu

end LocalField

end TauCeti.ADLV
