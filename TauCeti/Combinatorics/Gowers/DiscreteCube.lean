/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Fintype.Basic

/-!
# Conjugation on discrete cubes

The `weight` of a Boolean cube vertex counts its true coordinates. The ring endomorphism
`conjPow` is the identity at even weight and complex conjugation at odd weight. Its evaluation
rule `conjPow_apply` gives the norm preservation `norm_conjPow` and commutation with
complex conjugation `conjPow_conj`.
-/

public section

open ComplexConjugate

namespace TauCeti.DiscreteCube

/-- The number of true coordinates in the Boolean cube vertex `ω`. -/
def weight {k : ℕ} (ω : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ ω i = true).card

/-- The weight of a Boolean cube vertex is the cardinality of its true coordinates. -/
 theorem weight_def {k : ℕ} (ω : Fin k → Bool) :
    weight ω = (Finset.univ.filter fun i ↦ ω i = true).card := by
  rfl

/-- The all-false vertex of a Boolean cube has weight zero. -/
@[simp]
theorem weight_const_false (k : ℕ) : weight (fun _ : Fin k ↦ false) = 0 := by
  rw [weight_def]
  simp only [Bool.false_eq_true, Finset.filter_false, Finset.card_empty]

/-- The ring endomorphism of `ℂ` given by the identity when `weight ω` is even and complex
conjugation when it is odd. -/
noncomputable def conjPow {k : ℕ} (ω : Fin k → Bool) : ℂ →+* ℂ :=
  if Even (weight ω) then RingHom.id ℂ else starRingEnd ℂ

/-- Evaluating `conjPow ω` leaves its argument unchanged at even weight and conjugates it
at odd weight. -/
@[simp]
theorem conjPow_apply {k : ℕ} (ω : Fin k → Bool) (z : ℂ) :
    conjPow ω z = if Even (weight ω) then z else conj z := by
  rw [conjPow, DFunLike.ite_apply, RingHom.id_apply]

/-- The endomorphism `conjPow ω` preserves the complex norm. -/
theorem norm_conjPow {k : ℕ} (ω : Fin k → Bool) (z : ℂ) : ‖conjPow ω z‖ = ‖z‖ := by
  rw [conjPow_apply]
  split
  · rfl
  · exact Complex.norm_conj z

/-- The endomorphism `conjPow ω` commutes with complex conjugation. -/
theorem conjPow_conj {k : ℕ} (ω : Fin k → Bool) (z : ℂ) :
    conjPow ω (conj z) = conj (conjPow ω z) := by
  by_cases h : Even (weight ω)
  · simp only [conjPow_apply, ite_eq_left h]
  · simp only [conjPow_apply, ite_eq_right h]

end TauCeti.DiscreteCube
