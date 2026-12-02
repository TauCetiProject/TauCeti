/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.RingTheory.Ideal.Quotient.LocalHom

/-!
# General linear group orders at a thickened modulus

Increasing the exponent of an ideal in a nonzero modulus multiplies the order of the
residue general linear group by a power of its absolute ideal norm. The exponent is the
product of the added multiplicity and the square of the matrix size. The count uses
`Matrix.natCard_GL_eq_natCard_ker_pow_mul` for the reduction of the residue rings.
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
  have hle : I ^ (b + 1) * Q ≤ I * Q := Ideal.mul_mono_left (Ideal.pow_le_self (by omega))
  have hrad : (I ^ (b + 1) * Q).radical = (I * Q).radical := by
    simp only [Ideal.radical_mul, Ideal.radical_pow _ (Nat.succ_ne_zero b)]
  have := (Ideal.Quotient.isLocalHom_factor_iff hle).mpr
    (Ideal.le_radical.trans (hrad ▸ Ideal.radical_le_jacobson :
      (I * Q).radical ≤ (I ^ (b + 1) * Q).jacobson))
  have hbot : I * Q ≠ ⊥ := fun he ↦ h (by simp [he])
  have hbig : I ^ (b + 1) * Q ≠ ⊥ := by
    rw [pow_succ, mul_assoc]
    exact mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul (show I * Q ≠ 0 from hbot))) hbot
  have : Finite (R ⧸ (I * Q)) := Nat.finite_of_card_ne_zero (by
    rwa [← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot hbot])
  have hker : Nat.card (RingHom.ker (Ideal.Quotient.factor hle)) = I.absNorm ^ b := by
    apply Nat.mul_right_cancel (Nat.card_pos (α := R ⧸ (I * Q)))
    calc
      _ = Nat.card (R ⧸ (I ^ (b + 1) * Q)) := by
        exact AddSubgroup.card_ker_mul_card_of_surjective
          (f := (Ideal.Quotient.factor hle).toAddMonoidHom) (Ideal.Quotient.factor_surjective hle)
      _ = I.absNorm ^ b * Nat.card (R ⧸ (I * Q)) := by
        rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot hbig,
          pow_succ, mul_assoc, map_mul, map_pow, Ideal.absNorm_of_ne_bot hbot]
        rfl
  rw [natCard_GL_eq_natCard_ker_pow_mul (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle), hker, ← pow_mul, pow_two]

end Matrix
