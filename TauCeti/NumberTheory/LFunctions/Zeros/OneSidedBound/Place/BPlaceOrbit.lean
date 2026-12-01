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

import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity
import TauCeti.RingTheory.RootsOfUnity.ZMod

/-!
# Galois orbits of sparse places above a prime

Let `P : TauCeti.OneSidedBound.Parameters` and `s : ℕ`, with cyclotomic host field
`E = P.hostField s = ℚ(√-d)(ζ)` (`ζ = P.hostRoot s` of order `q₁(s)`), infinite-place labels
`P.hostPlaceEquiv s : InfinitePlace E ≃ (ZMod (P.q₁ s))ˣ`, and CM signs
`P.hostEmbeddingSign s : (E →+* ℂ) → ℤˣ` (from `Place/Host.lean`).

Given a field isomorphism `ι : ℂ ≃+* K`, a ring embedding `e : E →+* K`, and an automorphism
`g : K ≃+* K`, we package the pulled-back complex embedding `σ_e(g) = ι⁻¹ ∘ g⁻¹ ∘ e` as
`Parameters.orbitEmbedding`. When two complex embeddings `σ, σ'` satisfy a power relation
`σ (ζ ^ c) = σ' (ζ ^ c) ^ r` on a primitive `m`-th root `ζ ^ c` (`m ∣ q₁(s)`), their place labels
modulo `m` satisfy `u(σ) ≡ ε(σ) ε(σ') r u(σ') (mod m)`
(`Parameters.unitsMap_hostPlaceEquiv_eq_sign_mul_natCast_mul_of_pow_eq`). For orbit embeddings with
`(g' * g⁻¹)(e(ζ) ^ ℓ ^ a) = (e(ζ) ^ ℓ ^ a) ^ ℓ ^ n` (`ℓ` prime), cancelling the `ℓ`-part yields
`u(σ) ≡ ε(σ) ε(σ') ℓ ^ n u(σ')` modulo `ordCompl[ℓ] (P.q₁ s)`
(`Parameters.unitsMap_hostPlaceEquiv_eq_sign_mul_pow`). Sparsity of a set
`S ⊆ (ZMod (P.q₁ s))ˣ` up to `L` then excludes three places of `S` along a short `ℓ`-power arc
`0 < i < n < l₀(s)` for any prime `ℓ ≤ L` (`Parameters.notMem_of_isSparse_of_pow_eq`).

Over `AlgebraicClosure ℚ_[ℓ]`, we establish CM-sign equality for `P.orbitEmbedding s ι e g` and
`P.orbitEmbedding s ι e g'` (`g, g' : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ]`):
* When `ℓ ∣ (P.d + 1) / 4` (in particular whenever `ℓ ∣ P.q₁ s`), the ultrametric norm on
  `(1 ± √-d) / 2` forces every `ℚ_[ℓ]`-automorphism to fix `e(P.baseRoot)`, giving equal CM signs
  with no place-label restriction (`Parameters.hostEmbeddingSign_eq_of_dvd_d_add_one_div_four`).
* When `ℓ = P.d`, `gcd(q₁(s), d) = 1` forces `g' * g⁻¹` to act on `e(ζ)` as a power of Frobenius
  `d ^ k`; if the two embeddings have equal reduced place labels modulo `P.q₀`, opposite CM signs
  would yield `d ^ k ≡ -1 (mod P.q₀)`, contradicting `Parameters.d_pow_ne_neg_one`
  (`Parameters.hostEmbeddingSign_eq_of_eq_d`).
* Combining both cases yields CM-sign equality for any prime `ℓ ∣ P.q₁ s * P.d` when the two
  embeddings have equal reduced place labels modulo `P.q₀`
  (`Parameters.hostEmbeddingSign_eq_of_dvd_q₁_mul_d`).

## Main definitions

* `TauCeti.OneSidedBound.Parameters.orbitEmbedding`: the pulled-back complex embedding
  `ι⁻¹ ∘ g⁻¹ ∘ e : P.hostField s →+* ℂ` associated with `ι : ℂ ≃+* K`, `e : P.hostField s →+* K`,
  and `g : K ≃+* K`.

## Main results

* `TauCeti.OneSidedBound.Parameters.orbitEmbedding_apply`: evaluation rule for `orbitEmbedding`.
* `TauCeti.OneSidedBound.Parameters.unitsMap_hostPlaceEquiv_eq_sign_mul_natCast_mul_of_pow_eq`:
  intrinsic place-label congruence modulo `m ∣ P.q₁ s` from a power relation on a primitive `m`-th
  root `P.hostRoot s ^ c`.
* `TauCeti.OneSidedBound.Parameters.unitsMap_hostPlaceEquiv_eq_sign_mul_pow`: modulo
  `ordCompl[ℓ] (P.q₁ s)`, the place labels of `orbitEmbedding s ι e g` and
  `orbitEmbedding s ι e g'` differ by `ε(σ) ε(σ') ℓ ^ n`.
* `TauCeti.OneSidedBound.Parameters.notMem_of_isSparse_of_pow_eq`: no three places of a sparse set
  lie on a short `ℓ`-power arc `0 < i < n < l₀(s)`.
* `TauCeti.OneSidedBound.Parameters.hostEmbeddingSign_eq_of_dvd_d_add_one_div_four`: equality of CM
  signs for `orbitEmbedding s ι e g` and `orbitEmbedding s ι e g'` above a prime
  `ℓ ∣ (P.d + 1) / 4` (no place-label restriction).
* `TauCeti.OneSidedBound.Parameters.hostEmbeddingSign_eq_of_eq_d`: equality of CM signs above
  `ℓ = P.d` when both orbit embeddings have the same reduced place label modulo `P.q₀`.
* `TauCeti.OneSidedBound.Parameters.hostEmbeddingSign_eq_of_dvd_q₁_mul_d`: combined CM-sign
  equality above any prime `ℓ ∣ P.q₁ s * P.d` when both orbit embeddings have the same reduced
  place label modulo `P.q₀`.

## Provenance

Adapted from `New.Selmer.placeClass_eq_cmSign_mul_pow`, `New.Selmer.notMem_bPlaces_of_short_arc`,
and `New.Selmer.cmSign_eq_of_mem_bPlaces` in `src/New/Congruences/LocalLoss/Basic.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
expressed over TauCeti's `Parameters.hostField`, `Parameters.hostPlaceEquiv`, `Parameters.IsSparse`,
and `TauCeti.PadicAlgCl.exists_forall_apply_eq_pow_prime_pow_of_pow_eq_one`.
-/

public section

noncomputable section

open Complex NumberField
open scoped ValuativeRel

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters) (s : ℕ)

/-- The complex embedding `ι⁻¹ ∘ g⁻¹ ∘ e : P.hostField s →+* ℂ` obtained by pulling back
`e : P.hostField s →+* K` along `g : K ≃+* K` and `ι : ℂ ≃+* K`. -/
def orbitEmbedding {K : Type*} [Field K] (ι : ℂ ≃+* K) (e : P.hostField s →+* K)
    (g : K ≃+* K) : P.hostField s →+* ℂ :=
  (ι.symm.toRingHom.comp g.symm.toRingHom).comp e

/-- Evaluation of `P.orbitEmbedding s ι e g` at an element of `P.hostField s`. -/
@[simp] theorem orbitEmbedding_apply {K : Type*} [Field K] (ι : ℂ ≃+* K)
    (e : P.hostField s →+* K) (g : K ≃+* K) (x : P.hostField s) :
    P.orbitEmbedding s ι e g x = ι.symm (g.symm (e x)) := by
  simp [orbitEmbedding]

section GaloisOrbit

variable {s}

private theorem zmod_natCast_val_intCast_mul_eq {n m : ℕ} [NeZero n] (hm : m ∣ n)
    (ε : ℤ) (u : (ZMod n)ˣ) :
    (((ε * (u : ZMod n)).val : ℕ) : ZMod m) = (ε : ZMod m) * (ZMod.unitsMap hm u : ZMod m) := by
  rw [← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := hm), map_mul, map_intCast,
    ZMod.castHom_apply, ← ZMod.unitsMap_val hm]

private theorem zmod_castHom_unitsMap {n k m : ℕ} (hmk : m ∣ k) (hkn : k ∣ n) (hmn : m ∣ n)
    (u : (ZMod n)ˣ) :
    ZMod.castHom hmk (ZMod m) (ZMod.unitsMap hkn u : ZMod k) = (ZMod.unitsMap hmn u : ZMod m) := by
  rw [ZMod.unitsMap_val, ZMod.unitsMap_val, ← ZMod.castHom_apply (h := hkn),
    ← ZMod.castHom_apply (h := hmn), ← RingHom.comp_apply, ZMod.castHom_comp]

private theorem orbitEmbedding_apply_eq_pow_of_mul_inv_apply {K : Type*} [Field K]
    (ι : ℂ ≃+* K) (e : P.hostField s →+* K) {g g' : K ≃+* K} {x : P.hostField s} {r : ℕ}
    (hpow : (g' * g⁻¹) (e x) = e x ^ r) :
    P.orbitEmbedding s ι e g x = P.orbitEmbedding s ι e g' x ^ r := by
  have h1 := congrArg (fun y ↦ ι.symm (g'.symm y)) hpow
  have hcancel : g'.symm ((g' * g⁻¹) (e x)) = g.symm (e x) := by
    simp [RingAut.mul_apply, RingAut.inv_apply]
  rw [hcancel, map_pow, map_pow] at h1
  exact h1

/-- **Intrinsic place-label congruence from a root-power relation.** If `m ∣ P.q₁ s`,
`P.hostRoot s ^ c` is a primitive `m`-th root of unity, and two complex embeddings `σ, σ'` satisfy
`σ (P.hostRoot s ^ c) = σ' (P.hostRoot s ^ c) ^ r`, then modulo `m` the place label of `σ` equals
`ε(σ) ε(σ') r` times the place label of `σ'`. -/
theorem unitsMap_hostPlaceEquiv_eq_sign_mul_natCast_mul_of_pow_eq {σ σ' : P.hostField s →+* ℂ}
    {m c r : ℕ} (hm : m ∣ P.q₁ s) (hprim : IsPrimitiveRoot (P.hostRoot s ^ c) m)
    (hrel : σ (P.hostRoot s ^ c) = σ' (P.hostRoot s ^ c) ^ r) :
    (ZMod.unitsMap hm (P.hostPlaceEquiv s (InfinitePlace.mk σ)) : ZMod m) =
      ((P.hostEmbeddingSign s σ * P.hostEmbeddingSign s σ' : ℤˣ) : ℤ) * (r : ZMod m) *
        (ZMod.unitsMap hm (P.hostPlaceEquiv s (InfinitePlace.mk σ')) : ZMod m) := by
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero (P.q₁_pos s).ne' hm
  have hprimℂ : IsPrimitiveRoot ((P.hostRoot s : ℂ) ^ c) m := by
    simpa [map_pow] using hprim.map_of_injective (algebraMap (P.hostField s) ℂ).injective
  rw [map_pow, map_pow, P.apply_hostRoot_eq_pow s σ, P.apply_hostRoot_eq_pow s σ',
    pow_right_comm _ _ c, pow_right_comm _ _ c, ← pow_mul ((P.hostRoot s : ℂ) ^ c)] at hrel
  have hzmod := (hprimℂ.pow_eq_pow_iff_natCast_eq hm0 _ _).mp hrel
  rw [Nat.cast_mul, zmod_natCast_val_intCast_mul_eq hm, zmod_natCast_val_intCast_mul_eq hm] at hzmod
  have hεsq : ((P.hostEmbeddingSign s σ : ℤ) : ZMod m) *
      ((P.hostEmbeddingSign s σ : ℤ) : ZMod m) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hfin := congrArg (fun x ↦ ((P.hostEmbeddingSign s σ : ℤ) : ZMod m) * x) hzmod
  simp only [← mul_assoc, hεsq, one_mul, Units.val_mul, Int.cast_mul] at hfin ⊢
  linear_combination hfin

/-- **Place-label ratio along a Galois orbit.** If `σ = P.orbitEmbedding s ι e g` and
`σ' = P.orbitEmbedding s ι e g'` through a field isomorphism `ι : ℂ ≃+* K` and
`(g' * g⁻¹)(e(ζ) ^ ℓ ^ a) = (e(ζ) ^ ℓ ^ a) ^ ℓ ^ n` for a prime `ℓ`, then modulo
`ordCompl[ℓ] (P.q₁ s)` the place label of `σ` equals `ε(σ) ε(σ') ℓ ^ n` times the place label of
`σ'`. -/
theorem unitsMap_hostPlaceEquiv_eq_sign_mul_pow {K : Type*} [Field K] (ι : ℂ ≃+* K)
    (e : P.hostField s →+* K) {g g' : K ≃+* K} {ℓ a n : ℕ} (hℓ : ℓ.Prime)
    (hpow : (g' * g⁻¹) (e (P.hostRoot s) ^ ℓ ^ a) = (e (P.hostRoot s) ^ ℓ ^ a) ^ ℓ ^ n) :
    let σ := P.orbitEmbedding s ι e g
    let σ' := P.orbitEmbedding s ι e g'
    (ZMod.unitsMap (Nat.ordCompl_dvd (P.q₁ s) ℓ)
        (P.hostPlaceEquiv s (InfinitePlace.mk σ)) : ZMod (ordCompl[ℓ] (P.q₁ s))) =
      ((P.hostEmbeddingSign s σ * P.hostEmbeddingSign s σ' : ℤˣ) : ℤ) *
        (ℓ : ZMod (ordCompl[ℓ] (P.q₁ s))) ^ n *
        (ZMod.unitsMap (Nat.ordCompl_dvd (P.q₁ s) ℓ)
          (P.hostPlaceEquiv s (InfinitePlace.mk σ')) : ZMod (ordCompl[ℓ] (P.q₁ s))) := by
  intro σ σ'
  have hrel : σ (P.hostRoot s ^ ℓ ^ a) = σ' (P.hostRoot s ^ ℓ ^ a) ^ ℓ ^ n :=
    P.orbitEmbedding_apply_eq_pow_of_mul_inv_apply ι e (by simpa [map_pow] using hpow)
  let m := ordCompl[ℓ] (P.q₁ s)
  have hm : m ∣ P.q₁ s := Nat.ordCompl_dvd (P.q₁ s) ℓ
  have hcop : Nat.Coprime (ℓ ^ a) m := (Nat.coprime_ordCompl hℓ (P.q₁_pos s).ne').pow_left a
  let pℓ := ℓ ^ (P.q₁ s).factorization ℓ
  have hrel_c : σ (P.hostRoot s ^ pℓ) ^ ℓ ^ a = (σ' (P.hostRoot s ^ pℓ) ^ ℓ ^ a) ^ ℓ ^ n := by
    have := congrArg (· ^ pℓ) hrel
    simpa [map_pow, pow_right_comm] using this
  have hprim : IsPrimitiveRoot (P.hostRoot s ^ pℓ) m :=
    (P.isPrimitiveRoot_hostRoot s).pow (P.q₁_pos s)
      (Nat.ordProj_mul_ordCompl_eq_self (P.q₁ s) ℓ).symm
  have hprim_pow : IsPrimitiveRoot ((P.hostRoot s ^ pℓ) ^ (ℓ ^ a)) m :=
    hprim.pow_of_coprime (ℓ ^ a) hcop
  have hprim_comb : IsPrimitiveRoot (P.hostRoot s ^ (pℓ * ℓ ^ a)) m := by
    rwa [pow_mul]
  have hrel' : σ (P.hostRoot s ^ (pℓ * ℓ ^ a)) = σ' (P.hostRoot s ^ (pℓ * ℓ ^ a)) ^ (ℓ ^ n) := by
    simpa [pow_mul, map_pow] using hrel_c
  simpa [Nat.cast_pow] using
    P.unitsMap_hostPlaceEquiv_eq_sign_mul_natCast_mul_of_pow_eq hm hprim_comb hrel'

/-- **No three sparse places on a short `ℓ`-power arc.** Let `σ = P.orbitEmbedding s ι e g`,
`σ' = P.orbitEmbedding s ι e g'`, and `σ₁ = P.orbitEmbedding s ι e g₁`. If `S ⊆ (ZMod (P.q₁ s))ˣ`
is sparse up to `L`, `ℓ ≤ L` is prime, `0 < i < n < l₀ s`, `(g' * g⁻¹)` raises `e(ζ) ^ ℓ ^ a` to
the `ℓ ^ n`-th power, `(g' * g₁⁻¹)` raises it to the `ℓ ^ i`-th power, and the places of `σ` and
`σ'` lie in `S`, then the place of `σ₁` does not lie in `S`. -/
theorem notMem_of_isSparse_of_pow_eq {K : Type*} [Field K] {L : ℕ}
    {S : Set (ZMod (P.q₁ s))ˣ} (hS : P.IsSparse s L S) (ι : ℂ ≃+* K)
    (e : P.hostField s →+* K) {g g' g₁ : K ≃+* K} {ℓ a i n : ℕ} (hℓ : ℓ.Prime) (hℓL : ℓ ≤ L)
    (hi : 0 < i) (hin : i < n) (hn : n < l₀ s)
    (hpow : (g' * g⁻¹) (e (P.hostRoot s) ^ ℓ ^ a) = (e (P.hostRoot s) ^ ℓ ^ a) ^ ℓ ^ n)
    (hpow₁ : (g' * g₁⁻¹) (e (P.hostRoot s) ^ ℓ ^ a) = (e (P.hostRoot s) ^ ℓ ^ a) ^ ℓ ^ i)
    (hg : P.hostPlaceEquiv s (InfinitePlace.mk (P.orbitEmbedding s ι e g)) ∈ S)
    (hg' : P.hostPlaceEquiv s (InfinitePlace.mk (P.orbitEmbedding s ι e g')) ∈ S) :
    P.hostPlaceEquiv s (InfinitePlace.mk (P.orbitEmbedding s ι e g₁)) ∉ S := by
  intro hg₁
  have h1 := P.unitsMap_hostPlaceEquiv_eq_sign_mul_pow ι e hℓ hpow₁
  have h2 := P.unitsMap_hostPlaceEquiv_eq_sign_mul_pow ι e hℓ hpow
  exact (isSparse_iff.mp hS) hℓ hℓL hi hin hn _ hg' _ hg₁ _ hg ⟨_, _, h1, h2⟩

private theorem aut_baseRoot_eq_neg_of_sign_ne {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : ℂ ≃+* AlgebraicClosure ℚ_[ℓ]) (e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ])
    (g g' : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ])
    (hne : P.hostEmbeddingSign s (P.orbitEmbedding s ι e g.toRingEquiv) ≠
      P.hostEmbeddingSign s (P.orbitEmbedding s ι e g'.toRingEquiv)) :
    (g * g'⁻¹) (e (algebraMap P.baseField (P.hostField s) P.baseRoot)) =
      -e (algebraMap P.baseField (P.hostField s) P.baseRoot) := by
  have hsign := Int.units_ne_iff_eq_neg.mp hne
  let σ := P.orbitEmbedding s ι e g.toRingEquiv
  let σ' := P.orbitEmbedding s ι e g'.toRingEquiv
  have h1 := P.apply_baseRoot_eq_sign_mul s σ
  have h2 := P.apply_baseRoot_eq_sign_mul s σ'
  rw [hsign, Units.val_neg, Int.cast_neg, neg_mul, ← h2] at h1
  have h3 := congrArg (fun x ↦ g (ι x)) h1
  simp only [σ, σ', orbitEmbedding_apply, map_neg, RingEquiv.apply_symm_apply] at h3
  have hl : g (g.toRingEquiv.symm (e (algebraMap P.baseField (P.hostField s) P.baseRoot))) =
      e (algebraMap P.baseField (P.hostField s) P.baseRoot) := by
    rw [AlgEquiv.toRingEquiv_symm, AlgEquiv.coe_toRingEquiv, AlgEquiv.apply_symm_apply]
  have hr : g (g'.toRingEquiv.symm (e (algebraMap P.baseField (P.hostField s) P.baseRoot))) =
      (g * g'⁻¹) (e (algebraMap P.baseField (P.hostField s) P.baseRoot)) := by
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.toRingEquiv_symm, AlgEquiv.coe_toRingEquiv]
  rw [hl, hr] at h3
  exact neg_eq_iff_eq_neg.mp h3.symm

private theorem norm_half_one_add_baseRoot_mul_conj_lt_one {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : ℓ ∣ (P.d + 1) / 4) (e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ]) :
    ‖((1 + e (algebraMap P.baseField (P.hostField s) P.baseRoot)) / 2) *
      ((1 - e (algebraMap P.baseField (P.hostField s) P.baseRoot)) / 2)‖ < 1 := by
  have hprod :
      ((1 + e (algebraMap P.baseField (P.hostField s) P.baseRoot)) / 2) *
        ((1 - e (algebraMap P.baseField (P.hostField s) P.baseRoot)) / 2) =
      (((P.d + 1) / 4 : ℕ) : AlgebraicClosure ℚ_[ℓ]) := by
    have hsq : e (algebraMap P.baseField (P.hostField s) P.baseRoot) ^ 2 =
        -(P.d : AlgebraicClosure ℚ_[ℓ]) := by
      rw [← map_pow, ← map_pow, P.baseRoot_sq]; simp
    have h4dvd : 4 ∣ P.d + 1 := by have := P.d_mod_eight; omega
    have h4C : (4 : AlgebraicClosure ℚ_[ℓ]) * (((P.d + 1) / 4 : ℕ) : AlgebraicClosure ℚ_[ℓ]) =
        (P.d : AlgebraicClosure ℚ_[ℓ]) + 1 := by exact_mod_cast Nat.mul_div_cancel' h4dvd
    field_simp [(two_ne_zero : (2 : AlgebraicClosure ℚ_[ℓ]) ≠ 0)]
    linear_combination -hsq - h4C
  rw [hprod, ← map_natCast (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])), norm_algebraMap']
  exact Padic.norm_natCast_lt_one_iff.mpr hℓ

/-- **Equal CM signs when `ℓ ∣ (P.d + 1) / 4`.** For any field isomorphism
`ι : ℂ ≃+* AlgebraicClosure ℚ_[ℓ]`, embedding `e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ]`, and
`ℚ_[ℓ]`-automorphisms `g, g'`, the orbit embeddings `P.orbitEmbedding s ι e g.toRingEquiv` and
`P.orbitEmbedding s ι e g'.toRingEquiv` have the same CM sign (with no place-label restriction),
since the ultrametric norm on `(1 ± √-d) / 2` forces `g * g'⁻¹` to fix `e(P.baseRoot)`. -/
theorem hostEmbeddingSign_eq_of_dvd_d_add_one_div_four {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : ℓ ∣ (P.d + 1) / 4) (ι : ℂ ≃+* AlgebraicClosure ℚ_[ℓ])
    (e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ])
    (g g' : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ]) :
    P.hostEmbeddingSign s (P.orbitEmbedding s ι e g.toRingEquiv) =
      P.hostEmbeddingSign s (P.orbitEmbedding s ι e g'.toRingEquiv) := by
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

/-- **Equal CM signs when `ℓ = P.d`.** For `ι : ℂ ≃+* AlgebraicClosure ℚ_[ℓ]`,
`e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ]`, and `ℚ_[ℓ]`-automorphisms `g, g'`, if the orbit
embeddings `P.orbitEmbedding s ι e g.toRingEquiv` and `P.orbitEmbedding s ι e g'.toRingEquiv` have
the same reduced place label modulo `P.q₀`, then they have the same CM sign. -/
theorem hostEmbeddingSign_eq_of_eq_d {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ = P.d)
    (ι : ℂ ≃+* AlgebraicClosure ℚ_[ℓ]) (e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ])
    (g g' : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ])
    (hplace : ZMod.unitsMap (P.q₀_dvd_q₁ s)
        (P.hostPlaceEquiv s (InfinitePlace.mk (P.orbitEmbedding s ι e g.toRingEquiv))) =
      ZMod.unitsMap (P.q₀_dvd_q₁ s)
        (P.hostPlaceEquiv s (InfinitePlace.mk (P.orbitEmbedding s ι e g'.toRingEquiv)))) :
    P.hostEmbeddingSign s (P.orbitEmbedding s ι e g.toRingEquiv) =
      P.hostEmbeddingSign s (P.orbitEmbedding s ι e g'.toRingEquiv) := by
  by_contra hne
  have hndvd : ¬ ℓ ∣ P.q₁ s := by
    rw [hℓ]
    exact P.prime_d.coprime_iff_not_dvd.mp (P.coprime_q₁_d s).symm
  obtain ⟨k, hk⟩ :=
    TauCeti.PadicAlgCl.exists_forall_apply_eq_pow_prime_pow_of_pow_eq_one hndvd (g' * g⁻¹)
  have hpow : (g'.toRingEquiv * g.toRingEquiv⁻¹) (e (P.hostRoot s) ^ ℓ ^ 0) =
      (e (P.hostRoot s) ^ ℓ ^ 0) ^ ℓ ^ k := by
    simpa [pow_zero, pow_one] using
      hk (e (P.hostRoot s)) ((P.isPrimitiveRoot_hostRoot s).map_of_injective e.injective).pow_eq_one
  have hratio := P.unitsMap_hostPlaceEquiv_eq_sign_mul_pow ι e (Fact.out : ℓ.Prime) hpow
  have hord : ordCompl[ℓ] (P.q₁ s) = P.q₁ s := by
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero, Nat.div_one]
  have hq₀_dvd : P.q₀ ∣ ordCompl[ℓ] (P.q₁ s) := by
    rw [hord]; exact P.q₀_dvd_q₁ s
  have hred := congrArg (ZMod.castHom hq₀_dvd (ZMod P.q₀)) hratio
  have hsign : ((P.hostEmbeddingSign s (P.orbitEmbedding s ι e g.toRingEquiv) *
      P.hostEmbeddingSign s (P.orbitEmbedding s ι e g'.toRingEquiv) : ℤˣ) : ℤ) = -1 := by
    rw [Int.units_ne_iff_eq_neg.mp hne, neg_mul, Int.units_mul_self, Units.val_neg, Units.val_one]
  have hmap (x : (ZMod (P.q₁ s))ˣ) :
      ZMod.castHom hq₀_dvd (ZMod P.q₀)
          (ZMod.unitsMap (Nat.ordCompl_dvd (P.q₁ s) ℓ) x : ZMod (ordCompl[ℓ] (P.q₁ s))) =
        (ZMod.unitsMap (P.q₀_dvd_q₁ s) x : ZMod P.q₀) :=
    zmod_castHom_unitsMap hq₀_dvd (Nat.ordCompl_dvd (P.q₁ s) ℓ) (P.q₀_dvd_q₁ s) x
  simp only [map_mul, map_pow, map_natCast, hsign, Int.cast_neg, Int.cast_one, map_neg, map_one,
    hmap, hplace, hℓ] at hred
  set u := ZMod.unitsMap (P.q₀_dvd_q₁ s)
    (P.hostPlaceEquiv s (InfinitePlace.mk (P.orbitEmbedding s ι e g'.toRingEquiv)))
  have hmul : (u : ZMod P.q₀) * 1 = (u : ZMod P.q₀) * (-(P.d : ZMod P.q₀) ^ k) := by
    linear_combination hred
  have hdk : (P.d : ZMod P.q₀) ^ k = -1 := by
    have h1 := u.isUnit.mul_left_cancel hmul
    exact neg_eq_iff_eq_neg.mp h1.symm
  exact P.d_pow_ne_neg_one k hdk

/-- **Equal CM signs above `ℓ ∣ P.q₁ s * P.d`.** For `ι : ℂ ≃+* AlgebraicClosure ℚ_[ℓ]`,
`e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ]`, and `ℚ_[ℓ]`-automorphisms `g, g'`, if the orbit
embeddings `P.orbitEmbedding s ι e g.toRingEquiv` and `P.orbitEmbedding s ι e g'.toRingEquiv` have
the same reduced place label modulo `P.q₀`, then they have the same CM sign. -/
theorem hostEmbeddingSign_eq_of_dvd_q₁_mul_d {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ P.q₁ s * P.d)
    (ι : ℂ ≃+* AlgebraicClosure ℚ_[ℓ]) (e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ])
    (g g' : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ])
    (hplace : ZMod.unitsMap (P.q₀_dvd_q₁ s)
        (P.hostPlaceEquiv s (InfinitePlace.mk (P.orbitEmbedding s ι e g.toRingEquiv))) =
      ZMod.unitsMap (P.q₀_dvd_q₁ s)
        (P.hostPlaceEquiv s (InfinitePlace.mk (P.orbitEmbedding s ι e g'.toRingEquiv)))) :
    P.hostEmbeddingSign s (P.orbitEmbedding s ι e g.toRingEquiv) =
      P.hostEmbeddingSign s (P.orbitEmbedding s ι e g'.toRingEquiv) := by
  rcases (Fact.out : ℓ.Prime).dvd_mul.mp hℓ with h | h
  · exact P.hostEmbeddingSign_eq_of_dvd_d_add_one_div_four
      (P.dvd_d_add_one_div_four (Fact.out : ℓ.Prime) h) ι e g g'
  · exact P.hostEmbeddingSign_eq_of_eq_d
      ((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) P.prime_d).mp h) ι e g g' hplace

end GaloisOrbit

end TauCeti.OneSidedBound.Parameters
