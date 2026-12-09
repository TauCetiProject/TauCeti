/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Ideal.Quotient.Nilpotent
import TauCeti.RingTheory.LocalRing.RingHom.Basic

/-!
# General linear group orders at a thickened modulus

For a nonzero modulus `I ^ a * Q` with finite quotient over a Dedekind domain, with `0 < a`,
raising the exponent of `I` by `b` multiplies the order of the residue general linear group by
`absNorm(I) ^ (b n²)`. The count uses `Matrix.natCard_GL_eq_natCard_ker_pow_mul` for the
reduction of the residue rings, which is local because its kernel is nilpotent.

## Provenance

* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #51682](https://github.com/TauCetiProject/TauCeti/pull/51682).
-/

public section

namespace Matrix

open Ideal

/-- Raising the exponent of the factor `I` of a nonzero modulus `I ^ a * Q` with finite quotient
from `a > 0` to `a + b` multiplies the residue general linear group order by
`absNorm(I) ^ (b n²)`. The two ideal factors need not be comaximal. -/
theorem natCard_GL_quotient_pow_add_mul {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I Q : Ideal R} {a : ℕ} (ha : 0 < a) (h : (I ^ a * Q).absNorm ≠ 0) (b : ℕ)
    (n : Type*) [Fintype n] [DecidableEq n] :
    Nat.card (GL n (R ⧸ (I ^ (a + b) * Q))) =
      I.absNorm ^ (b * Fintype.card n ^ 2) * Nat.card (GL n (R ⧸ (I ^ a * Q))) := by
  have hle : I ^ (a + b) * Q ≤ I ^ a * Q :=
    Ideal.mul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_right a b))
  have hpow : (I ^ a * Q) ^ (b + 1) ≤ I ^ (a + b) * Q := by
    rw [mul_pow, ← pow_mul]
    exact Ideal.mul_mono (Ideal.pow_le_pow_right (by nlinarith)) (Ideal.pow_le_self (by omega))
  have : IsLocalHom (Ideal.Quotient.factor hle) := by
    refine RingHom.isLocalHom_of_surjective_of_isNilpotent_ker _
      (Ideal.Quotient.factor_surjective hle) fun x hx ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
    simpa only [Ideal.Quotient.factor_mk] using
      (Ideal.Quotient.isNilpotent_mk_pow_of_mem hx (b + 1)).map (Ideal.Quotient.factor hpow)
  have hbot : I ^ a * Q ≠ ⊥ := fun he ↦ h (by simp [he])
  have hbot₀ : I ^ a * Q ≠ 0 := by rwa [Submodule.zero_eq_bot]
  have hbig : I ^ (a + b) * Q ≠ ⊥ := by
    rw [← Submodule.zero_eq_bot, pow_add, mul_right_comm]
    exact mul_ne_zero hbot₀ (pow_ne_zero _ (ne_zero_pow ha.ne' (left_ne_zero_of_mul hbot₀)))
  have : Finite (R ⧸ (I ^ a * Q)) :=
    Submodule.finite_quotient_of_cardQuot_ne_zero (by rwa [← Ideal.absNorm_of_ne_bot hbot])
  have hker : Nat.card (RingHom.ker (Ideal.Quotient.factor hle)) = I.absNorm ^ b := by
    apply Nat.mul_right_cancel (Nat.card_pos (α := R ⧸ (I ^ a * Q)))
    have hk : Nat.card (RingHom.ker (Ideal.Quotient.factor hle)) =
        Nat.card (Ideal.Quotient.factor hle).toAddMonoidHom.ker :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
        rw [RingHom.mem_ker, AddMonoidHom.mem_ker, RingHom.toAddMonoidHom_eq_coe,
          AddMonoidHom.coe_ofClass])
    calc
      _ = Nat.card (R ⧸ (I ^ (a + b) * Q)) := by
        rw [hk]
        exact AddSubgroup.card_ker_mul_card_of_surjective (Ideal.Quotient.factor_surjective hle)
      _ = (I ^ (a + b) * Q).absNorm := by
        rw [Ideal.absNorm_of_ne_bot hbig, Submodule.cardQuot_apply]
      _ = I.absNorm ^ b * (I ^ a * Q).absNorm := by
        rw [pow_add, map_mul, map_mul, map_mul, map_pow, map_pow]
        ring
      _ = I.absNorm ^ b * Nat.card (R ⧸ (I ^ a * Q)) := by
        rw [Ideal.absNorm_of_ne_bot hbot, Submodule.cardQuot_apply]
  rw [natCard_GL_eq_natCard_ker_pow_mul (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle), hker, ← pow_mul, pow_two]

end Matrix
