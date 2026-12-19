/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Grade
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Eulerian posets

A poset `P` graded by `ℕ` is Eulerian when its Möbius function is
`μ(s, t) = (-1) ^ (ρ(t) - ρ(s))` for all `s ≤ t`, where `ρ` is the grade.

## Main definitions

* `TauCeti.IsEulerian P`: the poset `P` is Eulerian.

## Main statements

* `TauCeti.IsEulerian.mu_pow_apply`: in an Eulerian poset,
  `μ ^ m (s, t) = (-1) ^ ρ(s) ζ ^ m (s, t) (-1) ^ ρ(t)`.
-/

public section

open Finset IncidenceAlgebra

namespace TauCeti

variable {P : Type*} [PartialOrder P]

variable (P) in
/-- A poset graded by `ℕ` is Eulerian when its Möbius function is
`μ(s, t) = (-1) ^ (ρ(t) - ρ(s))` for all `s ≤ t`, where `ρ` is the grade. -/
def IsEulerian [LocallyFiniteOrder P] [DecidableEq P] [GradeOrder ℕ P] : Prop :=
  ∀ s t : P, s ≤ t → mu ℤ s t = (-1) ^ (grade ℕ t - grade ℕ s)

variable [LocallyFiniteOrder P] [DecidableEq P]

theorem isEulerian_iff [GradeOrder ℕ P] :
    IsEulerian P ↔ ∀ s t : P, s ≤ t → mu ℤ s t = (-1) ^ (grade ℕ t - grade ℕ s) :=
  Iff.rfl

/-- In an Eulerian poset, `μ ^ m (s, t) = (-1) ^ ρ(s) ζ ^ m (s, t) (-1) ^ ρ(t)`. -/
theorem IsEulerian.mu_pow_apply {𝕜 : Type*} [Ring 𝕜] [GradeOrder ℕ P] [DecidableLE P]
    (hP : IsEulerian P)
    (m : ℕ) (s t : P) :
    (mu 𝕜 ^ m : IncidenceAlgebra 𝕜 P) s t =
      (-1) ^ grade ℕ s * (zeta 𝕜 ^ m : IncidenceAlgebra 𝕜 P) s t * (-1) ^ grade ℕ t := by
  have hsq (x : P) : ((-1 : 𝕜) ^ grade ℕ x) * (-1) ^ grade ℕ x = 1 := by
    rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  induction m generalizing t with
  | zero =>
    rw [pow_zero, pow_zero, IncidenceAlgebra.one_apply]
    split_ifs with h
    · rw [h, mul_one, hsq]
    · rw [mul_zero, zero_mul]
  | succ m ih =>
    rw [pow_succ, pow_succ, IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply, mul_sum,
      sum_mul]
    refine sum_congr rfl fun x hx ↦ ?_
    have hxt := (mem_Icc.1 hx).2
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (grade_mono hxt : grade ℕ x ≤ grade ℕ t)
    have hμ : mu 𝕜 x t = (-1) ^ d := by
      rw [← map_mu (Int.castRingHom 𝕜) (map_one _), hP x t hxt, hd, Nat.add_sub_cancel_left]
      simp
    rw [ih, hμ, zeta_of_le hxt, hd]
    simp [pow_add, mul_assoc]

end TauCeti
