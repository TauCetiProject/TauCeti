/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Summing finite character pairings

An additive homomorphism `B →+ AddChar A K` pairs the two groups by evaluation.
Nondegeneracy in a variable makes the sum over that variable detect the identity in the
other. Summing in both orders compares the two group orders in the coefficient ring.
-/

public section

open Finset

namespace AddMonoidHom

variable {A B K : Type*} [AddMonoid A] [AddGroup B] [CommSemiring K] [IsDomain K]
    (χ : B →+ AddChar A K)

open Classical in
/-- The sum over the second group detects the identity of the first if the pairing
separates points of the first group. -/
theorem sum_apply_eq_ite_of_separates [Fintype B] (hsep : ∀ a ≠ 0, ∃ b, χ b a ≠ 1) (a : A) :
    ∑ b, χ b a = if a = 0 then (Fintype.card B : K) else 0 := by
  let ψ := (AddChar.doubleDualEmb (A := A) (M := K) a).compAddMonoidHom χ
  by_cases ha : a = 0
  · simp [ha, nsmul_eq_mul]
  · obtain ⟨b, hb⟩ := hsep a ha
    have hψ : ψ ≠ 0 := fun h ↦ hb (by simpa [ψ] using DFunLike.congr_fun h b)
    simpa [ψ, hψ, ha] using ψ.sum_eq_ite

/-- A character pairing separating both finite groups forces their cardinalities to agree
in the coefficient ring. -/
theorem cast_card_eq_of_separates {A B K : Type*} [AddGroup A] [AddGroup B] [CommSemiring K]
    [IsDomain K] [Fintype A] [Fintype B] (χ : B →+ AddChar A K) (hχ : Function.Injective χ)
    (hsep : ∀ a ≠ 0, ∃ b, χ b a ≠ 1) : (Fintype.card B : K) = Fintype.card A := by
  classical
  calc
    (Fintype.card B : K) = ∑ a : A, ∑ b : B, χ b a := by
      simp [χ.sum_apply_eq_ite_of_separates hsep]
    _ = ∑ b : B, ∑ a : A, χ b a := sum_comm
    _ = (Fintype.card A : K) := by
      simp_rw [AddChar.sum_eq_ite, ← χ.map_zero, hχ.eq_iff]
      simp

end AddMonoidHom
