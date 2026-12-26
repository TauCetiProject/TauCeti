/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Automorphisms of a finite field

The order of the field automorphism group contributes the field degree factor in
the order of semilinear groups. Every automorphism fixes the prime field, so the
count follows from `IsGalois.card_aut_eq_finrank`. Every automorphism is moreover a power of the
Frobenius, so it extends to an iterated Frobenius endomorphism of any field over the finite field.

## Main results

* `TauCeti.FiniteField.natCard_ringAut`: a field of order `p ^ e` has exactly `e` automorphisms.
* `TauCeti.FiniteField.exists_ringHom_extend_ringEquiv`: every automorphism of a finite field `k`
  extends to a ring endomorphism of any field `K` over `k`.

## Provenance

`exists_ringHom_extend_ringEquiv` is extracted from the proof of
`TauCeti.HallAlgebra.map_symm_greenTau`, which adapts the irreducible-factor step of
`New.evalGL_labelChar_map` in `src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC); the Frobenius
extension itself is not in that source.
-/

public section

namespace TauCeti.FiniteField

/-- A field of order `p ^ e` for prime `p` has exactly `e` automorphisms. -/
theorem natCard_ringAut (K : Type*) [Field K] {p e : ℕ} (hp : p.Prime)
    (hK : Nat.card K = p ^ e) : Nat.card (RingAut K) = e := by
  have := Nat.finite_of_card_ne_zero (α := K) (by rw [hK]; exact pow_ne_zero e hp.ne_zero)
  let := Fintype.ofFinite K
  have : Fact p.Prime := ⟨hp⟩
  have := charP_of_card_eq_prime_pow (Nat.card_eq_fintype_card.symm.trans hK)
  let := ZMod.algebra K p
  have h : Function.Bijective (AlgEquiv.toRingEquiv : (K ≃ₐ[ZMod p] K) → RingAut K) := by
    refine ⟨AlgEquiv.toRingEquiv_injective, fun σ ↦ ⟨AlgEquiv.ofCommutes σ ?_, rfl⟩⟩
    exact DFunLike.congr_fun (Subsingleton.elim
      (σ.toRingHom.comp (algebraMap (ZMod p) K)) (algebraMap (ZMod p) K))
  rw [← Nat.card_congr (Equiv.ofBijective _ h), IsGalois.card_aut_eq_finrank]
  exact Nat.pow_right_injective hp.one_lt ((FiniteField.pow_finrank_eq_natCard p K).trans hK)

/-- **Automorphisms of a finite field extend to every overfield.** An automorphism `σ` of a finite
field `k` is a power `a ↦ a ^ p ^ n` of the Frobenius, so the iterated Frobenius endomorphism of a
field `K` over `k` extends it. -/
theorem exists_ringHom_extend_ringEquiv {k : Type*} [Field k] [Finite k] (K : Type*) [Field K]
    [Algebra k K] (σ : k ≃+* k) :
    ∃ ψ : K →+* K, ∀ a, ψ (algebraMap k K a) = algebraMap k K (σ a) := by
  have := Fintype.ofFinite k
  obtain ⟨p, _⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let := ZMod.algebra k p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let σ' : k ≃ₐ[ZMod p] k :=
    AlgEquiv.ofCommutes σ fun r ↦ RingHom.congr_fun
      (Subsingleton.elim ((σ : k →+* k).comp (algebraMap (ZMod p) k)) (algebraMap (ZMod p) k)) r
  obtain ⟨n, hn⟩ := (_root_.FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) k).2 σ'.toAlgHom
  refine ⟨iterateFrobenius K p n, fun a ↦ ?_⟩
  have h := congr($hn a)
  simp only [AlgHom.coe_pow, _root_.FiniteField.coe_frobeniusAlgHom, pow_iterate,
    ZMod.card] at h
  simp [iterateFrobenius_def, ← map_pow, h, σ']

end TauCeti.FiniteField
