/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Sparsity

import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.Unramified.Existence
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic

/-!
# Galois orbits of sparse places above a prime

Let `P : TauCeti.OneSidedBound.Parameters` and `s : ℕ`, with cyclotomic host field
`E = P.hostField s = ℚ(√-d)(ζ)` (`ζ = P.hostRoot s` of order `q₁(s)`) and infinite-place labels
`P.hostPlaceEquiv s : InfinitePlace E ≃ (ZMod (P.q₁ s))ˣ`.

Every complex embedding `σ : E →+* ℂ` sends `P.baseRoot` to `ε(σ) · P.baseRoot` with CM sign
`ε(σ) = P.hostEmbeddingSign s σ ∈ {±1}` (`1` when `σ` extends the fixed inclusion of `P.baseField`
and `-1` when it conjugates it), and sends `ζ` to `ζ ^ (ε(σ) · u(σ))` where `u(σ)` is the place
label of `σ` (`Parameters.apply_hostRoot_eq_pow`).

Consequently, when two embeddings `σ = ι⁻¹ ∘ g⁻¹ ∘ e` and `σ' = ι⁻¹ ∘ g'⁻¹ ∘ e` through a field
isomorphism `ι : ℂ ≃+* K` satisfy `(g' * g⁻¹)(e(ζ) ^ ℓ ^ a) = (e(ζ) ^ ℓ ^ a) ^ ℓ ^ n`, the place
labels satisfy `u(σ) ≡ ε(σ) ε(σ') ℓ ^ n u(σ')` modulo `ordCompl[ℓ] (P.q₁ s)`
(`Parameters.hostPlaceEquiv_eq_sign_mul_pow`). Sparsity of a set `S ⊆ (ZMod (P.q₁ s))ˣ` up to `L`
then excludes three places of `S` along a short `ℓ`-power arc `0 < i < n < l₀(s)` for any prime
`ℓ ≤ L` (`Parameters.notMem_of_isSparse_of_pow_eq`).

Over `AlgebraicClosure ℚ_[ℓ]` for a prime `ℓ ∣ P.q₁ s * P.d`, two embeddings `σ`, `σ'` whose place
labels lie in the class `-1` modulo `P.q₀` have the same CM sign
(`Parameters.hostEmbeddingSign_eq_of_dvd_q₁_mul_d`): when `ℓ ∣ P.q₁ s`, `4 * ℓ ∣ P.d + 1` forces
every `ℚ_[ℓ]`-automorphism to fix `e(P.baseRoot)` via the ultrametric norm
(`Parameters.hostEmbeddingSign_eq_of_dvd_q₁`); when `ℓ = P.d`, `gcd(P.q₀, P.d) = 1` forces
`g' * g⁻¹` to act on `e(ζ_q₀)` as a power of Frobenius `d ^ k`, and opposite signs would yield
`d ^ k ≡ -1 (mod P.q₀)`, contradicting `Parameters.d_pow_ne_neg_one`
(`Parameters.hostEmbeddingSign_eq_of_eq_d`).

## Main definitions

* `TauCeti.OneSidedBound.Parameters.hostEmbeddingSign`: the CM sign `∈ ℤˣ` of a complex embedding
  of `P.hostField s`.

## Main results

* `TauCeti.OneSidedBound.Parameters.hostEmbeddingSign_apply_baseRoot`,
  `TauCeti.OneSidedBound.Parameters.hostEmbeddingSign_hostEmbedding`,
  `TauCeti.OneSidedBound.Parameters.hostEmbeddingSign_conjugate`: basic evaluation and conjugation
  properties of `hostEmbeddingSign`.
* `TauCeti.OneSidedBound.Parameters.apply_hostRoot_eq_pow`: evaluating a complex embedding `σ` on
  `P.hostRoot s` yields `(P.hostRoot s : ℂ) ^ (ε(σ) · u(σ))`.
* `TauCeti.OneSidedBound.Parameters.hostPlaceEquiv_eq_sign_mul_pow`: modulo `ordCompl[ℓ] (P.q₁ s)`,
  the place labels of `σ` and `σ'` differ by `ε(σ) ε(σ') ℓ ^ n`.
* `TauCeti.OneSidedBound.Parameters.notMem_of_isSparse_of_pow_eq`: no three places of a sparse set
  lie on a short `ℓ`-power arc `0 < i < n < l₀(s)`.
* `TauCeti.OneSidedBound.Parameters.hostEmbeddingSign_eq_of_dvd_q₁`,
  `TauCeti.OneSidedBound.Parameters.hostEmbeddingSign_eq_of_eq_d`,
  `TauCeti.OneSidedBound.Parameters.hostEmbeddingSign_eq_of_dvd_q₁_mul_d`: equality of CM signs for
  Galois-conjugate embeddings above a prime `ℓ ∣ P.q₁ s * P.d`.

## Provenance

Adapted from `New.Selmer.placeClass_eq_cmSign_mul_pow`, `New.Selmer.notMem_bPlaces_of_short_arc`,
and `New.Selmer.cmSign_eq_of_mem_bPlaces` in `src/New/Congruences/LocalLoss/Basic.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
expressed over TauCeti's `Parameters.hostField`, `Parameters.hostPlaceEquiv`, `Parameters.IsSparse`,
and `TauCeti.exists_forall_apply_eq_pow_natCard_pow_of_pow_eq_one`.
-/

public section

noncomputable section

open Complex NumberField
open scoped ValuativeRel

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters) (s : ℕ)

/-- The CM sign of a complex embedding `σ : P.hostField s →+* ℂ`: `1` if `σ` agrees with the fixed
complex inclusion on `P.baseRoot`, and `-1` otherwise. -/
def hostEmbeddingSign (σ : P.hostField s →+* ℂ) : ℤˣ :=
  if σ (algebraMap P.baseField (P.hostField s) P.baseRoot) = (P.baseRoot : ℂ) then 1 else -1

private theorem baseRoot_sq_complex : (P.baseRoot : ℂ) ^ 2 = -(P.d : ℂ) := by
  have h := congrArg (algebraMap P.baseField ℂ) P.baseRoot_sq
  rw [map_pow, map_neg, map_natCast] at h
  exact h

private theorem baseRoot_ne_zero : (P.baseRoot : ℂ) ≠ 0 := by
  intro h
  have hsq := P.baseRoot_sq_complex
  rw [h, zero_pow two_ne_zero] at hsq
  exact (Nat.cast_ne_zero.mpr P.prime_d.ne_zero) (neg_eq_zero.mp hsq.symm)

private theorem conj_baseRoot : starRingEnd ℂ (P.baseRoot : ℂ) = -(P.baseRoot : ℂ) := by
  have hsq : starRingEnd ℂ (P.baseRoot : ℂ) ^ 2 = (P.baseRoot : ℂ) ^ 2 := by
    rw [← map_pow, P.baseRoot_sq_complex, map_neg, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exfalso
    have him : (P.baseRoot : ℂ).im = 0 := Complex.conj_eq_iff_im.mp h
    have hre : ((P.baseRoot : ℂ) ^ 2).re = (P.baseRoot : ℂ).re ^ 2 := by
      rw [sq, Complex.mul_re, him, mul_zero, sub_zero, sq]
    have hneg : ((P.baseRoot : ℂ) ^ 2).re = -(P.d : ℝ) := by
      rw [P.baseRoot_sq_complex]
      simp
    have hd : (0 : ℝ) < P.d := Nat.cast_pos.mpr P.prime_d.pos
    nlinarith [sq_nonneg (P.baseRoot : ℂ).re]
  · exact h

/-- Every complex embedding of `P.hostField s` scales `P.baseRoot` by its CM sign. -/
theorem hostEmbeddingSign_apply_baseRoot (σ : P.hostField s →+* ℂ) :
    σ (algebraMap P.baseField (P.hostField s) P.baseRoot) =
      ((P.hostEmbeddingSign s σ : ℤ) : ℂ) * (P.baseRoot : ℂ) := by
  have hsq : σ (algebraMap P.baseField (P.hostField s) P.baseRoot) ^ 2 = (P.baseRoot : ℂ) ^ 2 := by
    rw [← map_pow, ← map_pow, P.baseRoot_sq, P.baseRoot_sq_complex]
    simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · simp only [hostEmbeddingSign, h, ite_true, Units.val_one, Int.cast_one, one_mul]
  · have hne : σ (algebraMap P.baseField (P.hostField s) P.baseRoot) ≠ (P.baseRoot : ℂ) := by
      rw [h]
      intro heq
      exact P.baseRoot_ne_zero (neg_eq_self.mp heq)
    simp only [hostEmbeddingSign, hne, ite_false]
    simp [h]

/-- The reference embeddings `P.hostEmbedding s u` all have CM sign `1`. -/
@[simp]
theorem hostEmbeddingSign_hostEmbedding (u : (ZMod (P.q₁ s))ˣ) :
    P.hostEmbeddingSign s (P.hostEmbedding s u) = 1 := by
  have h : ((P.hostEmbedding s u : P.hostField s →+* ℂ)
      (algebraMap P.baseField (P.hostField s) P.baseRoot)) = (P.baseRoot : ℂ) :=
    (P.hostEmbedding s u).commutes P.baseRoot
  simp only [hostEmbeddingSign, h, ite_true]

/-- Complex conjugation negates the CM sign of a complex embedding. -/
@[simp]
theorem hostEmbeddingSign_conjugate (σ : P.hostField s →+* ℂ) :
    P.hostEmbeddingSign s (ComplexEmbedding.conjugate σ) = -P.hostEmbeddingSign s σ := by
  have h1 := P.hostEmbeddingSign_apply_baseRoot s σ
  have h2 := congrArg (starRingEnd ℂ) h1
  rw [map_mul, map_intCast, P.conj_baseRoot] at h2
  have h3 : ComplexEmbedding.conjugate σ (algebraMap P.baseField (P.hostField s) P.baseRoot) =
      ((-P.hostEmbeddingSign s σ : ℤˣ) : ℤ) * (P.baseRoot : ℂ) := by
    simpa [ComplexEmbedding.conjugate_coe_eq, mul_neg, neg_mul] using h2
  rcases Int.units_eq_one_or (P.hostEmbeddingSign s σ) with hε | hε
  · have hne : ComplexEmbedding.conjugate σ (algebraMap P.baseField (P.hostField s) P.baseRoot) ≠
        (P.baseRoot : ℂ) := by
      rw [h3, hε]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      intro heq
      exact P.baseRoot_ne_zero (neg_eq_self.mp heq)
    rw [hε]
    simp only [hostEmbeddingSign, hne, ite_false]
  · have heq : ComplexEmbedding.conjugate σ (algebraMap P.baseField (P.hostField s) P.baseRoot) =
        (P.baseRoot : ℂ) := by
      rw [h3, hε]
      simp
    rw [hε]
    simp only [hostEmbeddingSign, heq, ite_true, neg_neg]

/-- A complex embedding `σ` of `P.hostField s` with CM sign `1` equals `P.hostEmbedding s u` for
its place label `u = P.hostPlaceEquiv s (InfinitePlace.mk σ)`. -/
private theorem eq_hostEmbedding_of_sign_eq_one (σ : P.hostField s →+* ℂ)
    (hσ : P.hostEmbeddingSign s σ = 1) :
    σ = (P.hostEmbedding s (P.hostPlaceEquiv s (InfinitePlace.mk σ))) := by
  let u := P.hostPlaceEquiv s (InfinitePlace.mk σ)
  have hmk : InfinitePlace.mk σ = InfinitePlace.mk (P.hostEmbedding s u) := by
    rw [P.mk_hostEmbedding s u, Equiv.symm_apply_apply]
  rcases InfinitePlace.mk_eq_iff.mp hmk with h | h
  · exact h
  · exfalso
    have hsign := congrArg (P.hostEmbeddingSign s) h
    rw [P.hostEmbeddingSign_conjugate, P.hostEmbeddingSign_hostEmbedding, hσ] at hsign
    exact (by decide : (1 : ℤˣ) ≠ -1) hsign.symm

private theorem conj_hostRoot :
    starRingEnd ℂ (P.hostRoot s : ℂ) = (P.hostRoot s : ℂ)⁻¹ := by
  rw [coe_hostRoot, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [neg_div, mul_comm, map_ofNat]

private theorem isPrimitiveRoot_hostRoot_complex :
    IsPrimitiveRoot (P.hostRoot s : ℂ) (P.q₁ s) :=
  (P.isPrimitiveRoot_hostRoot s).map_of_injective (algebraMap (P.hostField s) ℂ).injective

private theorem isPrimitiveRoot_q₀Root_complex :
    IsPrimitiveRoot ((P.hostRoot s ^ towerDeg s : P.hostField s) : ℂ) P.q₀ := by
  simpa using (P.isPrimitiveRoot_hostRoot_complex s).pow (P.q₁_pos s) (by rw [P.q₁_def, mul_comm])

/-- Evaluating a complex embedding `σ : P.hostField s →+* ℂ` on `P.hostRoot s` raises
`(P.hostRoot s : ℂ)` to the power `ε(σ) · u(σ)` in `ZMod (P.q₁ s)`, where `ε(σ)` is the CM sign
and `u(σ)` is the place label of `σ`. -/
theorem apply_hostRoot_eq_pow (σ : P.hostField s →+* ℂ) :
    σ (P.hostRoot s) =
      (P.hostRoot s : ℂ) ^
        (((P.hostEmbeddingSign s σ : ℤ) : ZMod (P.q₁ s)) *
          (P.hostPlaceEquiv s (InfinitePlace.mk σ) : ZMod (P.q₁ s))).val := by
  let u := P.hostPlaceEquiv s (InfinitePlace.mk σ)
  have hζ := P.isPrimitiveRoot_hostRoot_complex s
  rcases Int.units_eq_one_or (P.hostEmbeddingSign s σ) with hε | hε
  · have hσ := P.eq_hostEmbedding_of_sign_eq_one s σ hε
    rw [hε]
    conv_lhs => rw [hσ]
    simp
  · have hconj : P.hostEmbeddingSign s (ComplexEmbedding.conjugate σ) = 1 := by simp [hε]
    have hσ := P.eq_hostEmbedding_of_sign_eq_one s (ComplexEmbedding.conjugate σ) hconj
    have hmk : InfinitePlace.mk (ComplexEmbedding.conjugate σ) = InfinitePlace.mk σ :=
      (InfinitePlace.mk_eq_iff.mpr (.inr rfl)).symm
    rw [hmk] at hσ
    have heval : starRingEnd ℂ (σ (P.hostRoot s)) =
        (P.hostRoot s : ℂ) ^ (u : ZMod (P.q₁ s)).val := by
      have := congrArg (fun f : P.hostField s →+* ℂ ↦ f (P.hostRoot s)) hσ
      simpa [ComplexEmbedding.conjugate_coe_eq, u] using this
    have hpow := congrArg (starRingEnd ℂ) heval
    rw [starRingEnd_self_apply, map_pow, P.conj_hostRoot s, inv_pow] at hpow
    rw [hpow, hε]
    have hmul : (P.hostRoot s : ℂ) ^ (u : ZMod (P.q₁ s)).val *
        (P.hostRoot s : ℂ) ^ ((-1 : ZMod (P.q₁ s)) * (u : ZMod (P.q₁ s))).val = 1 := by
      rw [← pow_add]
      have hdiv : P.q₁ s ∣ (u : ZMod (P.q₁ s)).val +
          ((-1 : ZMod (P.q₁ s)) * (u : ZMod (P.q₁ s))).val := by
        rw [← ZMod.natCast_eq_zero_iff]; push_cast; simp
      obtain ⟨k, hk⟩ := hdiv
      rw [hk, pow_mul, hζ.pow_eq_one, one_pow]
    simpa [Units.val_neg, Units.val_one, u] using (eq_inv_of_mul_eq_one_right hmul).symm

section GaloisOrbit

variable {s}

/-- Cancel the `ℓ`-part from a power relation `σ(ζ) ^ ℓ ^ a = (σ'(ζ) ^ ℓ ^ a) ^ ℓ ^ n` in `ℂ`
to obtain the place-label congruence modulo `ordCompl[ℓ] (P.q₁ s)`. -/
private theorem hostPlaceEquiv_eq_sign_mul_pow_of_pow_eq {σ σ' : P.hostField s →+* ℂ}
    {ℓ a n : ℕ} (hℓ : ℓ.Prime)
    (hrel : σ (P.hostRoot s) ^ ℓ ^ a = (σ' (P.hostRoot s) ^ ℓ ^ a) ^ ℓ ^ n) :
    (ZMod.unitsMap (Nat.ordCompl_dvd (P.q₁ s) ℓ)
        (P.hostPlaceEquiv s (InfinitePlace.mk σ)) : ZMod (ordCompl[ℓ] (P.q₁ s))) =
      ((P.hostEmbeddingSign s σ * P.hostEmbeddingSign s σ' : ℤˣ) : ℤ) *
        (ℓ : ZMod (ordCompl[ℓ] (P.q₁ s))) ^ n *
        (ZMod.unitsMap (Nat.ordCompl_dvd (P.q₁ s) ℓ)
          (P.hostPlaceEquiv s (InfinitePlace.mk σ')) : ZMod (ordCompl[ℓ] (P.q₁ s))) := by
  rw [P.apply_hostRoot_eq_pow s σ, P.apply_hostRoot_eq_pow s σ', ← pow_mul, ← pow_mul, ← pow_mul]
    at hrel
  have hζ := P.isPrimitiveRoot_hostRoot_complex s
  have hmod := (hζ.isOfFinOrder (P.q₁_pos s).ne').pow_eq_pow_iff_modEq.mp hrel
  rw [← hζ.eq_orderOf] at hmod
  let r := ZMod.castHom (Nat.ordCompl_dvd (P.q₁ s) ℓ) (ZMod (ordCompl[ℓ] (P.q₁ s)))
  have hzmod : ((((P.hostEmbeddingSign s σ : ℤ) : ZMod (P.q₁ s)) *
      (P.hostPlaceEquiv s (InfinitePlace.mk σ) : ZMod (P.q₁ s))) * (ℓ : ZMod (P.q₁ s)) ^ a) =
      (((P.hostEmbeddingSign s σ' : ℤ) : ZMod (P.q₁ s)) *
        (P.hostPlaceEquiv s (InfinitePlace.mk σ') : ZMod (P.q₁ s))) *
        ((ℓ : ZMod (P.q₁ s)) ^ a * (ℓ : ZMod (P.q₁ s)) ^ n) := by
    simpa [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using
      (ZMod.natCast_eq_natCast_iff _ _ (P.q₁ s)).mpr hmod
  have hred := congrArg r hzmod
  simp only [map_mul, map_pow, map_intCast, map_natCast] at hred
  have hunit : IsUnit ((ℓ : ZMod (ordCompl[ℓ] (P.q₁ s))) ^ a) := by
    rw [← Nat.cast_pow]
    exact (ZMod.isUnit_iff_coprime _ _).mpr
      ((Nat.coprime_ordCompl hℓ (P.q₁_pos s).ne').pow_left a)
  have hcancel :
      ((P.hostEmbeddingSign s σ : ℤ) : ZMod (ordCompl[ℓ] (P.q₁ s))) *
        r (P.hostPlaceEquiv s (InfinitePlace.mk σ) : ZMod (P.q₁ s)) =
      ((P.hostEmbeddingSign s σ' : ℤ) : ZMod (ordCompl[ℓ] (P.q₁ s))) *
        r (P.hostPlaceEquiv s (InfinitePlace.mk σ') : ZMod (P.q₁ s)) *
        (ℓ : ZMod (ordCompl[ℓ] (P.q₁ s))) ^ n :=
    hunit.mul_right_cancel (by linear_combination hred)
  have hεsq : ((P.hostEmbeddingSign s σ : ℤ) : ZMod (ordCompl[ℓ] (P.q₁ s))) *
      ((P.hostEmbeddingSign s σ : ℤ) : ZMod (ordCompl[ℓ] (P.q₁ s))) = 1 := by
    rcases Int.units_eq_one_or (P.hostEmbeddingSign s σ) with h | h <;> simp [h]
  have hfin := congrArg (fun x ↦ ((P.hostEmbeddingSign s σ : ℤ) : ZMod (ordCompl[ℓ] (P.q₁ s))) * x)
    hcancel
  simp only [← mul_assoc, hεsq, one_mul, Units.val_mul, Int.cast_mul, ZMod.unitsMap_val,
    r, ZMod.castHom_apply] at hfin ⊢
  linear_combination hfin

/-- **Place-label ratio along a Galois orbit.** If `σ = ι⁻¹ ∘ g⁻¹ ∘ e` and `σ' = ι⁻¹ ∘ g'⁻¹ ∘ e`
through a field isomorphism `ι : ℂ ≃+* K` and `(g' * g⁻¹)(e(ζ) ^ ℓ ^ a) = (e(ζ) ^ ℓ ^ a) ^ ℓ ^ n`
for a prime `ℓ`, then modulo `ordCompl[ℓ] (P.q₁ s)` the place label of `σ` equals
`ε(σ) ε(σ') ℓ ^ n` times the place label of `σ'`. -/
theorem hostPlaceEquiv_eq_sign_mul_pow {K : Type*} [Field K] (ι : ℂ ≃+* K)
    (e : P.hostField s →+* K) {g g' : K ≃+* K} {ℓ a n : ℕ} (hℓ : ℓ.Prime)
    (hpow : (g' * g⁻¹) (e (P.hostRoot s) ^ ℓ ^ a) = (e (P.hostRoot s) ^ ℓ ^ a) ^ ℓ ^ n) :
    let σ := (ι.symm.toRingHom.comp g.symm.toRingHom).comp e
    let σ' := (ι.symm.toRingHom.comp g'.symm.toRingHom).comp e
    (ZMod.unitsMap (Nat.ordCompl_dvd (P.q₁ s) ℓ)
        (P.hostPlaceEquiv s (InfinitePlace.mk σ)) : ZMod (ordCompl[ℓ] (P.q₁ s))) =
      ((P.hostEmbeddingSign s σ * P.hostEmbeddingSign s σ' : ℤˣ) : ℤ) *
        (ℓ : ZMod (ordCompl[ℓ] (P.q₁ s))) ^ n *
        (ZMod.unitsMap (Nat.ordCompl_dvd (P.q₁ s) ℓ)
          (P.hostPlaceEquiv s (InfinitePlace.mk σ')) : ZMod (ordCompl[ℓ] (P.q₁ s))) := by
  intro σ σ'
  have hrel : σ (P.hostRoot s) ^ ℓ ^ a = (σ' (P.hostRoot s) ^ ℓ ^ a) ^ ℓ ^ n := by
    have h1 := congrArg (fun x ↦ ι.symm (g'.symm x)) hpow
    have hcancel : g'.symm ((g' * g⁻¹) (e (P.hostRoot s) ^ ℓ ^ a)) =
        g.symm (e (P.hostRoot s) ^ ℓ ^ a) :=
      g'.symm_apply_apply _
    rw [hcancel] at h1
    simp only [map_pow] at h1
    simpa only [σ, σ', RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using h1
  exact P.hostPlaceEquiv_eq_sign_mul_pow_of_pow_eq hℓ hrel

/-- **No three sparse places on a short `ℓ`-power arc.** If `S ⊆ (ZMod (P.q₁ s))ˣ` is sparse up
to `L`, `ℓ ≤ L` is prime, `0 < i < n < l₀ s`, `(g' * g⁻¹)` raises `e(ζ) ^ ℓ ^ a` to the `ℓ ^ n`-th
power, `(g' * g₁⁻¹)` raises it to the `ℓ ^ i`-th power, and the places of `σ` and `σ'` lie in `S`,
then the place of `σ₁` does not lie in `S`. -/
theorem notMem_of_isSparse_of_pow_eq {K : Type*} [Field K] {L : ℕ}
    {S : Set (ZMod (P.q₁ s))ˣ} (hS : P.IsSparse s L S) (ι : ℂ ≃+* K)
    (e : P.hostField s →+* K) {g g' g₁ : K ≃+* K} {ℓ a i n : ℕ} (hℓ : ℓ.Prime) (hℓL : ℓ ≤ L)
    (hi : 0 < i) (hin : i < n) (hn : n < l₀ s)
    (hpow : (g' * g⁻¹) (e (P.hostRoot s) ^ ℓ ^ a) = (e (P.hostRoot s) ^ ℓ ^ a) ^ ℓ ^ n)
    (hpow₁ : (g' * g₁⁻¹) (e (P.hostRoot s) ^ ℓ ^ a) = (e (P.hostRoot s) ^ ℓ ^ a) ^ ℓ ^ i)
    (hg : P.hostPlaceEquiv s (InfinitePlace.mk ((ι.symm.toRingHom.comp g.symm.toRingHom).comp e))
      ∈ S)
    (hg' : P.hostPlaceEquiv s (InfinitePlace.mk ((ι.symm.toRingHom.comp g'.symm.toRingHom).comp e))
      ∈ S) :
    P.hostPlaceEquiv s
      (InfinitePlace.mk ((ι.symm.toRingHom.comp g₁.symm.toRingHom).comp e)) ∉ S := by
  intro hg₁
  have h1 := P.hostPlaceEquiv_eq_sign_mul_pow ι e hℓ hpow₁
  have h2 := P.hostPlaceEquiv_eq_sign_mul_pow ι e hℓ hpow
  exact (isSparse_iff.mp hS) hℓ hℓL hi hin hn _ hg' _ hg₁ _ hg ⟨_, _, h1, h2⟩

private theorem units_int_eq_neg_of_ne {a b : ℤˣ} (h : a ≠ b) : a = -b := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> simp_all

private theorem aut_baseRoot_eq_neg_of_sign_ne {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : ℂ ≃+* AlgebraicClosure ℚ_[ℓ]) (e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ])
    (g g' : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ])
    (hne : P.hostEmbeddingSign s ((ι.symm.toRingHom.comp g.symm.toRingHom).comp e) ≠
      P.hostEmbeddingSign s ((ι.symm.toRingHom.comp g'.symm.toRingHom).comp e)) :
    (g * g'⁻¹) (e (algebraMap P.baseField (P.hostField s) P.baseRoot)) =
      -e (algebraMap P.baseField (P.hostField s) P.baseRoot) := by
  have hsign := units_int_eq_neg_of_ne hne
  let σ := (ι.symm.toRingHom.comp g.symm.toRingHom).comp e
  let σ' := (ι.symm.toRingHom.comp g'.symm.toRingHom).comp e
  have h1 := P.hostEmbeddingSign_apply_baseRoot s σ
  have h2 := P.hostEmbeddingSign_apply_baseRoot s σ'
  rw [hsign, Units.val_neg, Int.cast_neg, neg_mul, ← h2] at h1
  have h3 := congrArg (fun x ↦ g (ι x)) h1
  rw [map_neg, map_neg] at h3
  have hl : g (ι (σ (algebraMap P.baseField (P.hostField s) P.baseRoot))) =
      e (algebraMap P.baseField (P.hostField s) P.baseRoot) := by simp [σ]
  have hr : g (ι (σ' (algebraMap P.baseField (P.hostField s) P.baseRoot))) =
      (g * g'⁻¹) (e (algebraMap P.baseField (P.hostField s) P.baseRoot)) := by
    simp [σ', AlgEquiv.mul_apply]
  rw [hl, hr] at h3
  exact neg_eq_iff_eq_neg.mp h3.symm

private theorem norm_half_one_add_baseRoot_mul_conj_lt_one {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : ℓ ∣ P.q₁ s) (e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ]) :
    ‖((1 + e (algebraMap P.baseField (P.hostField s) P.baseRoot)) / 2) *
      ((1 - e (algebraMap P.baseField (P.hostField s) P.baseRoot)) / 2)‖ < 1 := by
  have hprod :
      ((1 + e (algebraMap P.baseField (P.hostField s) P.baseRoot)) / 2) *
        ((1 - e (algebraMap P.baseField (P.hostField s) P.baseRoot)) / 2) =
      (((P.d + 1) / 4 : ℕ) : AlgebraicClosure ℚ_[ℓ]) := by
    have hsq : e (algebraMap P.baseField (P.hostField s) P.baseRoot) ^ 2 =
        -(P.d : AlgebraicClosure ℚ_[ℓ]) := by
      rw [← map_pow, ← map_pow, P.baseRoot_sq]; simp
    have h4dvd : 4 ∣ P.d + 1 := (dvd_mul_right 4 ℓ).trans
      (P.four_mul_dvd_d_add_one (Fact.out : ℓ.Prime)
        (P.dvd_q₀_of_dvd_q₁ (Fact.out : ℓ.Prime) hℓ))
    have h4C : (4 : AlgebraicClosure ℚ_[ℓ]) * (((P.d + 1) / 4 : ℕ) : AlgebraicClosure ℚ_[ℓ]) =
        (P.d : AlgebraicClosure ℚ_[ℓ]) + 1 := by exact_mod_cast Nat.mul_div_cancel' h4dvd
    field_simp [(two_ne_zero : (2 : AlgebraicClosure ℚ_[ℓ]) ≠ 0)]
    linear_combination -hsq - h4C
  obtain ⟨m, hm⟩ := P.dvd_d_add_one_div_four (Fact.out : ℓ.Prime) hℓ
  rw [hprod, hm, Nat.cast_mul, norm_mul]
  have hnorm_nat (k : ℕ) : ‖(k : AlgebraicClosure ℚ_[ℓ])‖ = ‖(k : ℚ_[ℓ])‖ := by
    have hk : (k : AlgebraicClosure ℚ_[ℓ]) = (k : ℚ_[ℓ]) • (1 : AlgebraicClosure ℚ_[ℓ]) := by
      rw [Algebra.smul_def, map_natCast, mul_one]
    rw [hk, norm_smul, norm_one, mul_one]
  have hℓ_lt : ‖(ℓ : AlgebraicClosure ℚ_[ℓ])‖ < 1 := by
    rw [hnorm_nat, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt)
  have hm_le : ‖(m : AlgebraicClosure ℚ_[ℓ])‖ ≤ 1 := by
    rw [hnorm_nat]; exact IsUltrametricDist.norm_natCast_le_one (R := ℚ_[ℓ]) m
  calc ‖(ℓ : AlgebraicClosure ℚ_[ℓ])‖ * ‖(m : AlgebraicClosure ℚ_[ℓ])‖
      ≤ ‖(ℓ : AlgebraicClosure ℚ_[ℓ])‖ * 1 := mul_le_mul_of_nonneg_left hm_le (norm_nonneg _)
    _ < 1 := by simpa using hℓ_lt

/-- **Equal CM signs when `ℓ ∣ P.q₁ s`.** Since `4 * ℓ ∣ P.d + 1`, the algebraic integer
`(1 + √-d) / 2` and its conjugate have product `(P.d + 1) / 4` of `ℓ`-adic norm `< 1` and sum `1`,
so every `ℚ_[ℓ]`-automorphism of `AlgebraicClosure ℚ_[ℓ]` fixes `e(P.baseRoot)`. -/
theorem hostEmbeddingSign_eq_of_dvd_q₁ {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ P.q₁ s)
    (ι : ℂ ≃+* AlgebraicClosure ℚ_[ℓ]) (e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ])
    (g g' : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ]) :
    P.hostEmbeddingSign s ((ι.symm.toRingHom.comp g.symm.toRingHom).comp e) =
      P.hostEmbeddingSign s ((ι.symm.toRingHom.comp g'.symm.toRingHom).comp e) := by
  by_contra hne
  have hneg := P.aut_baseRoot_eq_neg_of_sign_ne ι e g g' hne
  let α : AlgebraicClosure ℚ_[ℓ] :=
    (1 + e (algebraMap P.baseField (P.hostField s) P.baseRoot)) / 2
  let α' : AlgebraicClosure ℚ_[ℓ] :=
    (1 - e (algebraMap P.baseField (P.hostField s) P.baseRoot)) / 2
  have hnorm_eq : ‖α'‖ = ‖α‖ := by
    have hmap : (g * g'⁻¹) α = α' := by
      simp only [α, α', map_div₀, map_add, map_one, map_ofNat, hneg, sub_eq_add_neg]
    rw [← hmap, AlgEquiv.norm_apply]
  have hprod_lt : ‖α * α'‖ < 1 := P.norm_half_one_add_baseRoot_mul_conj_lt_one hℓ e
  have hα_lt : ‖α‖ < 1 := by rw [norm_mul, hnorm_eq] at hprod_lt; nlinarith [norm_nonneg α]
  have h1 : (1 : ℝ) ≤ max ‖α‖ ‖α'‖ := by
    calc (1 : ℝ) = ‖(1 : AlgebraicClosure ℚ_[ℓ])‖ := by simp
      _ = ‖α + α'‖ := by congr 1; simp only [α, α']; ring
      _ ≤ max ‖α‖ ‖α'‖ := IsUltrametricDist.norm_add_le_max α α'
  rw [hnorm_eq, max_self] at h1
  linarith

private theorem apply_q₀Root_eq_pow_neg_sign (τ : P.hostField s →+* ℂ)
    (hτ : ZMod.unitsMap (P.q₀_dvd_q₁ s) (P.hostPlaceEquiv s (InfinitePlace.mk τ)) = -1) :
    τ (P.hostRoot s ^ towerDeg s) =
      ((P.hostRoot s ^ towerDeg s : P.hostField s) : ℂ) ^
        ((-P.hostEmbeddingSign s τ : ℤˣ) : ZMod P.q₀).val := by
  have hζ₀_prim := P.isPrimitiveRoot_q₀Root_complex s
  rw [map_pow, P.apply_hostRoot_eq_pow s τ, pow_right_comm]
  have hζ₀_coe : (P.hostRoot s : ℂ) ^ towerDeg s =
      ((P.hostRoot s ^ towerDeg s : P.hostField s) : ℂ) := by simp
  rw [hζ₀_coe]
  apply (hζ₀_prim.isOfFinOrder P.q₀_pos.ne').pow_eq_pow_iff_modEq.mpr
  rw [← hζ₀_prim.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,
    ← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := P.q₀_dvd_q₁ s), map_mul]
  simp [ZMod.castHom_apply, ← ZMod.unitsMap_val (P.q₀_dvd_q₁ s), hτ]

/-- **Equal CM signs when `ℓ = P.d`.** For `b`-places (class `-1` modulo `P.q₀`), `g' * g⁻¹` acts
on the `P.q₀`-th roots of unity as a power of Frobenius `d ^ k`; opposite CM signs would force
`d ^ k ≡ -1 (mod P.q₀)`, contradicting `Parameters.d_pow_ne_neg_one`. -/
theorem hostEmbeddingSign_eq_of_eq_d {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ = P.d)
    (ι : ℂ ≃+* AlgebraicClosure ℚ_[ℓ]) (e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ])
    (g g' : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ])
    (hg : ZMod.unitsMap (P.q₀_dvd_q₁ s)
      (P.hostPlaceEquiv s (InfinitePlace.mk ((ι.symm.toRingHom.comp g.symm.toRingHom).comp e))) =
        -1)
    (hg' : ZMod.unitsMap (P.q₀_dvd_q₁ s)
      (P.hostPlaceEquiv s (InfinitePlace.mk ((ι.symm.toRingHom.comp g'.symm.toRingHom).comp e))) =
        -1) :
    P.hostEmbeddingSign s ((ι.symm.toRingHom.comp g.symm.toRingHom).comp e) =
      P.hostEmbeddingSign s ((ι.symm.toRingHom.comp g'.symm.toRingHom).comp e) := by
  by_contra hne
  have hsign := units_int_eq_neg_of_ne hne
  let σ := (ι.symm.toRingHom.comp g.symm.toRingHom).comp e
  let σ' := (ι.symm.toRingHom.comp g'.symm.toRingHom).comp e
  have hcop : (Nat.card 𝓀[ℚ_[ℓ]]).Coprime P.q₀ := by
    rw [Padic.natCard_residueField, hℓ]
    exact (P.coprime_q₁_d s).symm.coprime_dvd_right (P.q₀_dvd_q₁ s)
  obtain ⟨k, hk⟩ := TauCeti.exists_forall_apply_eq_pow_natCard_pow_of_pow_eq_one hcop (g' * g⁻¹)
  rw [Padic.natCard_residueField] at hk
  let ζ₀ : P.hostField s := P.hostRoot s ^ towerDeg s
  have hζ₀_prim := P.isPrimitiveRoot_q₀Root_complex s
  have hpow : (g' * g⁻¹) (e ζ₀) = e ζ₀ ^ ℓ ^ k := hk (e ζ₀) <| by
    rw [← map_pow, ← pow_mul, mul_comm, ← P.q₁_def, (P.isPrimitiveRoot_hostRoot s).pow_eq_one,
      map_one]
  have hrel : σ ζ₀ = σ' ζ₀ ^ ℓ ^ k := by
    have h1 := congrArg (fun x ↦ ι.symm (g'.symm x)) hpow
    rw [AlgEquiv.mul_apply, g'.symm_apply_apply] at h1
    simpa only [σ, σ', RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv,
      AlgEquiv.aut_inv, RingHom.coe_coe, map_pow] using h1
  rw [P.apply_q₀Root_eq_pow_neg_sign σ hg, P.apply_q₀Root_eq_pow_neg_sign σ' hg', ← pow_mul] at hrel
  have hmod := (hζ₀_prim.isOfFinOrder P.q₀_pos.ne').pow_eq_pow_iff_modEq.mp hrel
  rw [← hζ₀_prim.eq_orderOf] at hmod
  have hzmod : ((-P.hostEmbeddingSign s σ : ℤˣ) : ZMod P.q₀) =
      ((-P.hostEmbeddingSign s σ' : ℤˣ) : ZMod P.q₀) * (P.d : ZMod P.q₀) ^ k := by
    simpa [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val, hℓ] using
      (ZMod.natCast_eq_natCast_iff _ _ P.q₀).mpr hmod
  rw [hsign, neg_neg] at hzmod
  have hd : (P.d : ZMod P.q₀) ^ k = -1 := by
    rcases Int.units_eq_one_or (P.hostEmbeddingSign s σ') with h | h <;> rw [h] at hzmod
    · simp only [Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg, neg_one_mul] at hzmod
      exact neg_eq_iff_eq_neg.mp hzmod.symm
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_neg,
        one_mul] at hzmod
      exact hzmod.symm
  exact P.d_pow_ne_neg_one k hd

/-- **Equal CM signs for `b`-places above `ℓ ∣ P.q₁ s * P.d`.** -/
theorem hostEmbeddingSign_eq_of_dvd_q₁_mul_d {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ P.q₁ s * P.d)
    (ι : ℂ ≃+* AlgebraicClosure ℚ_[ℓ]) (e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ])
    (g g' : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ])
    (hg : ZMod.unitsMap (P.q₀_dvd_q₁ s)
      (P.hostPlaceEquiv s (InfinitePlace.mk ((ι.symm.toRingHom.comp g.symm.toRingHom).comp e))) =
        -1)
    (hg' : ZMod.unitsMap (P.q₀_dvd_q₁ s)
      (P.hostPlaceEquiv s (InfinitePlace.mk ((ι.symm.toRingHom.comp g'.symm.toRingHom).comp e))) =
        -1) :
    P.hostEmbeddingSign s ((ι.symm.toRingHom.comp g.symm.toRingHom).comp e) =
      P.hostEmbeddingSign s ((ι.symm.toRingHom.comp g'.symm.toRingHom).comp e) := by
  rcases (Fact.out : ℓ.Prime).dvd_mul.mp hℓ with h | h
  · exact P.hostEmbeddingSign_eq_of_dvd_q₁ h ι e g g'
  · exact P.hostEmbeddingSign_eq_of_eq_d
      ((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) P.prime_d).mp h) ι e g g' hg hg'

end GaloisOrbit

end TauCeti.OneSidedBound.Parameters
