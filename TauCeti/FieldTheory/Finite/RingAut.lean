/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Aut
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Automorphisms of a finite field

The order of the field automorphism group contributes the field degree factor in
the order of semilinear groups. Every automorphism fixes the prime field, so the
count follows from `IsGalois.card_aut_eq_finrank`.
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

end TauCeti.FiniteField
