/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.SignedCheckedR.L2
public import TauCeti.Data.Finset.Inversions
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
import TauCeti.Data.Fintype.Fiber.Basic

/-!
# Inversion gauge on Hilbert word spaces

The diagonal sign of a word is reversed by an adjacent exchange of unequal letters.
Conjugation by this sign changes the off-diagonal entries of the signed checked R-matrix
while preserving every diagonal observable. This lets one interchange the positive and
negative sectors by complementing the generators or inverting the parameter.

The signs themselves depend on the word length. On matrix coefficients between words
with the same multiplicities, their product is unchanged by appending any common tail.
Thus the conjugations are compatible on balanced coefficients even for infinite alphabets.
-/

public section

open Finset
open scoped lp ENNReal

namespace TauCeti

variable {𝕜 ι : Type*} [RCLike 𝕜] [LinearOrder ι] {n m : ℕ}

/-- The diagonal operator multiplying each basis word by its inversion sign. -/
noncomputable def inversionGauge (𝕜 ι : Type*) [RCLike 𝕜] [LinearOrder ι] (n : ℕ) :
    ℓ²(Fin n → ι, 𝕜) →L[𝕜] ℓ²(Fin n → ι, 𝕜) :=
  lp.diagonalCLM ⟨fun w ↦ (-1 : 𝕜) ^ #(univ.inversions w), memℓp_infty_iff.2 ⟨1, by
    rintro _ ⟨w, rfl⟩
    simp [norm_pow]⟩⟩

@[simp]
theorem inversionGauge_apply (x : ℓ²(Fin n → ι, 𝕜)) (w : Fin n → ι) :
    inversionGauge 𝕜 ι n x w = (-1 : 𝕜) ^ #(univ.inversions w) * x w := by
  simp [inversionGauge, lp.diagonalCLM_apply]

@[simp]
theorem inversionGauge_single [DecidableEq (Fin n → ι)] (w : Fin n → ι) (a : 𝕜) :
    inversionGauge 𝕜 ι n (lp.single 2 w a) =
      lp.single 2 w ((-1 : 𝕜) ^ #(univ.inversions w) * a) := by
  simp [inversionGauge, lp.diagonalCLM_single]

@[simp]
theorem inversionGauge_mul_self :
    inversionGauge 𝕜 ι n * inversionGauge 𝕜 ι n = 1 := by
  ext x w
  simp [← mul_assoc, ← pow_add, ← two_mul, pow_mul]

/-- The inversion gauge is self-adjoint. -/
theorem isSelfAdjoint_inversionGauge : IsSelfAdjoint (inversionGauge 𝕜 ι n) := by
  unfold inversionGauge
  apply (lp.isSelfAdjoint_diagonalCLM_iff _).2
  intro w
  simp [star_pow]

/-- The inversion gauge is unitary on the entire Hilbert word space. -/
theorem inversionGauge_mem_unitary : inversionGauge 𝕜 ι n ∈ unitary _ := by
  simp [Unitary.mem_iff, isSelfAdjoint_inversionGauge.star_eq]

/-- In particular the gauge preserves product densities and site colour projections. -/
theorem commute_inversionGauge_diagonalCLM (d : ℓ^∞(Fin n → ι, 𝕜)) :
    Commute (inversionGauge 𝕜 ι n) (lp.diagonalCLM d) := by
  unfold Commute SemiconjBy
  ext x w
  simp [lp.diagonalCLM_apply, mul_left_comm]

section Coefficients

variable [DecidableEq (Fin n → ι)]
  (X : ℓ²(Fin n → ι, 𝕜) →L[𝕜] ℓ²(Fin n → ι, 𝕜))

/-- Conjugation acts on a matrix coefficient by the product of the two inversion signs. -/
theorem inversionGauge_mul_mul_inversionGauge_single_apply (u v : Fin n → ι) :
    (inversionGauge 𝕜 ι n * X * inversionGauge 𝕜 ι n) (lp.single 2 v 1) u =
      (-1 : 𝕜) ^ (#(univ.inversions u) + #(univ.inversions v)) * X (lp.single 2 v 1) u := by
  simp only [mul_apply_eq_comp, inversionGauge_single, inversionGauge_apply, pow_add]
  rw [← smul_eq_mul _ (1 : 𝕜), lp.single_smul, map_smul]
  simp [mul_assoc]

/-- Every diagonal matrix coefficient is preserved, hence so is any diagonal state. -/
@[simp↓]
theorem inversionGauge_mul_mul_inversionGauge_single_apply_self (u : Fin n → ι) :
    (inversionGauge 𝕜 ι n * X * inversionGauge 𝕜 ι n) (lp.single 2 u 1) u =
      X (lp.single 2 u 1) u := by
  rw [inversionGauge_mul_mul_inversionGauge_single_apply]
  simp [← two_mul, pow_mul]

variable [DecidableEq (Fin (n + m) → ι)]
  (Y : ℓ²(Fin (n + m) → ι, 𝕜) →L[𝕜] ℓ²(Fin (n + m) → ι, 𝕜))

/-- Compatibility with adjoining identity sites. If the matrix of `X` is supported on
pairs with equal colour multiplicities and `Y` has the coefficients of `X ⊗ 1`, the
conjugates obey the same tensor identity. The tail has arbitrary length. -/
theorem inversionGauge_mul_mul_inversionGauge_single_apply_append
    (hX : ∀ u v, X (lp.single 2 v 1) u ≠ 0 → univ.val.map u = univ.val.map v)
    (hY : ∀ u v (a b : Fin m → ι),
      Y (lp.single 2 (Fin.append v b) 1) (Fin.append u a) =
        if a = b then X (lp.single 2 v 1) u else 0)
    (u v : Fin n → ι) (a b : Fin m → ι) :
    (inversionGauge 𝕜 ι (n + m) * Y * inversionGauge 𝕜 ι (n + m))
        (lp.single 2 (Fin.append v b) 1) (Fin.append u a) =
      if a = b then (inversionGauge 𝕜 ι n * X * inversionGauge 𝕜 ι n) (lp.single 2 v 1) u
      else 0 := by
  rw [inversionGauge_mul_mul_inversionGauge_single_apply, hY,
    inversionGauge_mul_mul_inversionGauge_single_apply]
  by_cases hab : a = b
  · subst b
    by_cases h : X (lp.single 2 v 1) u = 0
    · simp [h]
    obtain ⟨σ, rfl⟩ := Function.exists_perm_of_map_univ_eq (hX u v h)
    have cross : (∑ i, #{j | a j < (v ∘ σ) i}) = ∑ i, #{j | a j < v i} :=
      Equiv.sum_comp σ fun i ↦ #{j | a j < v i}
    rw [card_univ_inversions_append, card_univ_inversions_append, cross]
    rw [add_assoc _ _ (#(univ.inversions a)), add_assoc (#(univ.inversions v)),
      add_add_add_comm]
    simp [← two_mul, pow_add, pow_mul]
  · simp [hab]

end Coefficients

variable (pos : ι → Prop) [DecidablePred pos] (s : 𝕜) {j k : Fin n}

/-- Conjugation changes the sign of the scale on each adjacent checked R-matrix,
including on words with repeated letters. -/
theorem inversionGauge_mul_l2SignedCheckedR_mul_inversionGauge (h : j ⋖ k) :
    inversionGauge 𝕜 ι n * l2SignedCheckedR pos s j k * inversionGauge 𝕜 ι n =
      l2SignedCheckedR pos (-s) j k := by
  suffices he : inversionGauge 𝕜 ι n * l2SignedCheckedR pos s j k =
      l2SignedCheckedR pos (-s) j k * inversionGauge 𝕜 ι n by
    rw [he, mul_assoc, inversionGauge_mul_self, mul_one]
  ext x w
  simp only [mul_apply_eq_comp, inversionGauge_apply, l2SignedCheckedR_apply]
  by_cases hw : w j = w k
  · simp [hw, mul_left_comm]
  · rw [ite_eq_right hw, ite_eq_right hw,
      neg_one_pow_card_inversions_comp_swap h (mem_univ _) (mem_univ _) hw]
    split <;> ring

/-- Complementing the checked generator, reversing the alphabet order and exchanging
the two signs restores the original scale after gauge conjugation. The dual order uses
the same underlying word space. -/
theorem inversionGauge_mul_sub_l2SignedCheckedR_mul_inversionGauge (h : j ⋖ k) :
    inversionGauge 𝕜 ι n * ((s ^ 2 - 1) • (1 : ℓ²(Fin n → ι, 𝕜) →L[𝕜] _) -
      l2SignedCheckedR pos s j k) * inversionGauge 𝕜 ι n =
      @l2SignedCheckedR 𝕜 _ ι (inferInstanceAs (LinearOrder ιᵒᵈ))
        (fun a ↦ ¬ pos a) _ n s j k := by
  rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, inversionGauge_mul_self,
    inversionGauge_mul_l2SignedCheckedR_mul_inversionGauge pos s h]
  ext x w
  -- Order duality only reverses the comparison of the two letters.
  simp only [sub_apply, smul_apply, one_apply_eq_self, smul_eq_mul, l2SignedCheckedR_apply,
    neg_sq, ite_not]
  split_ifs <;> try ring1
  · rename_i _ hab hba
    exact (hab.not_gt hba).elim
  · rename_i hne hab hba
    exact (hba (lt_of_le_of_ne (le_of_not_gt hab) (Ne.symm hne))).elim

/-- At nonzero scale, conjugating the generator rescaled by the negative reciprocal of
the quadratic parameter exchanges the signs and inverts the scale, preserving the order. -/
theorem inversionGauge_mul_smul_l2SignedCheckedR_mul_inversionGauge (h : j ⋖ k) (hs : s ≠ 0) :
    inversionGauge 𝕜 ι n * ((-(s ^ 2)⁻¹) • l2SignedCheckedR pos s j k) *
      inversionGauge 𝕜 ι n = l2SignedCheckedR (fun a ↦ ¬ pos a) s⁻¹ j k := by
  rw [mul_smul_comm, smul_mul_assoc, inversionGauge_mul_l2SignedCheckedR_mul_inversionGauge pos s h]
  ext x w
  simp [l2SignedCheckedR_apply]
  split_ifs <;> field_simp
  ring

end TauCeti
