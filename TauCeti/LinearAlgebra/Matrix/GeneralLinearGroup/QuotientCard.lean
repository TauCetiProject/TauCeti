/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.RingTheory.LocalRing.RingHom.Basic

/-!
# General linear group orders at a thickened modulus

Increasing the exponent of an ideal in a modulus with finite quotient multiplies the order of
the residue general linear group by a power of its absolute ideal norm. The exponent is the
product of the added multiplicity and the square of the matrix size. The count uses
`Matrix.natCard_GL_eq_natCard_ker_pow_mul` for the reduction of the residue rings, which is
local because its kernel is nilpotent.
-/

public section

namespace Matrix

open Ideal

/-- Thickening the factor `I` of a nonzero modulus `I * Q` with finite quotient from exponent
one to `b + 1` multiplies the residue general linear group order by `absNorm(I)^(b * n²)`.
The two ideal factors need not be comaximal. -/
theorem natCard_GL_quotient_pow_succ_mul {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I Q : Ideal R} (h : (I * Q).absNorm ≠ 0) (b : ℕ)
    (n : Type*) [Fintype n] [DecidableEq n] :
    Nat.card (GL n (R ⧸ (I ^ (b + 1) * Q))) =
      I.absNorm ^ (b * Fintype.card n ^ 2) * Nat.card (GL n (R ⧸ (I * Q))) := by
  have hle : I ^ (b + 1) * Q ≤ I * Q :=
    Ideal.mul_mono_left (Ideal.pow_le_self (Nat.succ_ne_zero b))
  have : IsLocalHom (Ideal.Quotient.factor hle) := by
    refine RingHom.isLocalHom_of_surjective_of_isNilpotent_ker _
      (Ideal.Quotient.factor_surjective hle) fun x hx ↦ ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
    refine ⟨b + 1, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, mul_comm]
    have := Ideal.pow_mem_pow hx (b + 1)
    rw [mul_pow, mul_comm] at this
    exact Ideal.mul_mono_left (Ideal.pow_le_self (Nat.succ_ne_zero b)) this
  have hbot : I * Q ≠ ⊥ := fun he ↦ h (by simp [he])
  have hbot₀ : I * Q ≠ 0 := by rwa [Submodule.zero_eq_bot]
  have hbig : I ^ (b + 1) * Q ≠ ⊥ := by
    rw [← Submodule.zero_eq_bot, pow_succ, mul_assoc]
    exact mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul hbot₀)) hbot₀
  have : Finite (R ⧸ (I * Q)) := Nat.finite_of_card_ne_zero (by
    rwa [← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot hbot])
  have hker : Nat.card (RingHom.ker (Ideal.Quotient.factor hle)) = I.absNorm ^ b := by
    apply Nat.mul_right_cancel (Nat.card_pos (α := R ⧸ (I * Q)))
    calc
      _ = Nat.card (R ⧸ (I ^ (b + 1) * Q)) :=
        AddSubgroup.card_ker_mul_card_of_surjective
          (f := (Ideal.Quotient.factor hle).toAddMonoidHom) (Ideal.Quotient.factor_surjective hle)
      _ = I.absNorm ^ b * Nat.card (R ⧸ (I * Q)) := by
        rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot hbig,
          pow_succ, mul_assoc, map_mul, map_pow, Ideal.absNorm_of_ne_bot hbot,
          Submodule.cardQuot_apply]
  rw [natCard_GL_eq_natCard_ker_pow_mul (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle), hker, ← pow_mul, pow_two]

end Matrix
