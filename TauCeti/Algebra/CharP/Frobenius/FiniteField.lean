/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharP.Frobenius.Fixed

import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic

/-!
# Embeddings of finite fields identify with Frobenius-fixed subrings

Let `k` be a finite field of cardinality `p ^ f` and `R` an integral domain of characteristic `p`.
Any ring homomorphism `σ : k →+* R` is injective and maps every `x ∈ k` to a root of
`X ^ (p ^ f) - X`, so its image lies in `TauCeti.frobeniusFixedSubring R p f`. Since a domain has
at most `p ^ f` roots of `X ^ (p ^ f) - X`, `σ` corestricts to a ring isomorphism
`k ≃+* TauCeti.frobeniusFixedSubring R p f` (`TauCeti.ringEquivFrobeniusFixedSubring`).

## Main definitions

* `TauCeti.ringEquivFrobeniusFixedSubring`: the ring isomorphism
  `k ≃+* TauCeti.frobeniusFixedSubring R p f` induced by any ring homomorphism `σ : k →+* R` from a
  finite field of cardinality `p ^ f` into a domain `R` of characteristic `p`.

## Main results

* `TauCeti.ringEquivFrobeniusFixedSubring_apply`: evaluation of `ringEquivFrobeniusFixedSubring`
  coerced to `R` is `σ`.
* `TauCeti.subtype_comp_ringEquivFrobeniusFixedSubring`: composing with the subring inclusion
  recovers `σ`.
-/

public section

open Polynomial

namespace TauCeti

/-- Any ring homomorphism `σ : k →+* R` from a finite field `k` of cardinality `p ^ f` into a
domain `R` of characteristic `p` corestricts to a ring isomorphism
`k ≃+* frobeniusFixedSubring R p f`. -/
noncomputable def ringEquivFrobeniusFixedSubring {k R : Type*} [Field k] [Finite k] [CommRing R]
    [IsDomain R] (p f : ℕ) [Fact p.Prime] [CharP R p] (σ : k →+* R) (hcard : Nat.card k = p ^ f) :
    k ≃+* frobeniusFixedSubring R p f := by
  have hf : f ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hcard
    have h1 : 1 < Nat.card k := Finite.one_lt_card
    omega
  have hmem : ∀ x : k, σ x ∈ frobeniusFixedSubring R p f := fun x ↦ by
    rw [mem_frobeniusFixedSubring, ← map_pow, ← hcard]
    let _ : Fintype k := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card, FiniteField.pow_card]
  let φ : k →+* frobeniusFixedSubring R p f := σ.codRestrict (frobeniusFixedSubring R p f) hmem
  have hbij : Function.Bijective φ := by
    classical
    have hinj : Function.Injective φ := fun x y hxy ↦ σ.injective (congrArg Subtype.val hxy)
    have hfin : Finite ↥(frobeniusFixedSubring R p f) := finite_frobeniusFixedSubring R p f hf
    let _ : Fintype k := Fintype.ofFinite k
    let _ : Fintype ↥(frobeniusFixedSubring R p f) := Fintype.ofFinite _
    have hle : Fintype.card ↥(frobeniusFixedSubring R p f) ≤ Fintype.card k := by
      rw [← Nat.card_eq_fintype_card (α := k), hcard]
      have hsub : (Finset.univ : Finset ↥(frobeniusFixedSubring R p f)).image Subtype.val ⊆
          (X ^ p ^ f - X : R[X]).roots.toFinset := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨⟨a, ha⟩, -, rfl⟩
        rw [Multiset.mem_toFinset]
        exact (mem_frobeniusFixedSubring_iff_mem_roots R p hf).mp ha
      have hdeg : (X ^ p ^ f - X : R[X]).natDegree ≤ p ^ f := by
        refine (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le _) ?_)
        have hp : 1 ≤ p ^ f := Nat.one_le_pow f p (Fact.out : p.Prime).pos
        exact natDegree_X_le.trans hp
      calc
        Fintype.card ↥(frobeniusFixedSubring R p f)
            = ((Finset.univ : Finset ↥(frobeniusFixedSubring R p f)).image Subtype.val).card := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
        _ ≤ (X ^ p ^ f - X : R[X]).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (X ^ p ^ f - X : R[X]).roots.card := Multiset.toFinset_card_le _
        _ ≤ (X ^ p ^ f - X : R[X]).natDegree := card_roots' _
        _ ≤ p ^ f := hdeg
    exact (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hinj, le_antisymm (Fintype.card_le_of_injective φ hinj) hle⟩
  exact RingEquiv.ofBijective φ hbij

/-- Coercing `ringEquivFrobeniusFixedSubring p f σ hcard x` to `R` gives `σ x`. -/
@[simp]
theorem ringEquivFrobeniusFixedSubring_apply {k R : Type*} [Field k] [Finite k] [CommRing R]
    [IsDomain R] (p f : ℕ) [Fact p.Prime] [CharP R p] (σ : k →+* R) (hcard : Nat.card k = p ^ f)
    (x : k) :
    (ringEquivFrobeniusFixedSubring p f σ hcard x : R) = σ x := by
  simp [ringEquivFrobeniusFixedSubring]

/-- Composing `ringEquivFrobeniusFixedSubring` with the subring inclusion recovers `σ`. -/
theorem subtype_comp_ringEquivFrobeniusFixedSubring {k R : Type*} [Field k] [Finite k]
    [CommRing R] [IsDomain R] (p f : ℕ) [Fact p.Prime] [CharP R p] (σ : k →+* R)
    (hcard : Nat.card k = p ^ f) :
    (frobeniusFixedSubring R p f).subtype.comp
      (ringEquivFrobeniusFixedSubring p f σ hcard).toRingHom = σ :=
  RingHom.ext fun x ↦ ringEquivFrobeniusFixedSubring_apply p f σ hcard x

end TauCeti
