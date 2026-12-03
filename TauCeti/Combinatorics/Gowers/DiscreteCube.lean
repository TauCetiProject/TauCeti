/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Fintype.Fin
public import Mathlib.InformationTheory.Hamming

/-!
# Conjugation on discrete cubes

In a Gowers product $\prod_\omega C^{|\omega|} f(x + \omega \cdot h)$, the operator
$C$ is complex conjugation and $|\omega|$ counts the true coordinates of the vertex.
Here `weight ω` is this count and `conjPow ω` is the operator $C^{|\omega|}$.
The operator preserves the complex norm and commutes with complex conjugation.
-/

public section

open ComplexConjugate

namespace TauCeti.DiscreteCube

/-- The number of true coordinates in the Boolean cube vertex `ω`. -/
def weight {k : ℕ} (ω : Fin k → Bool) : ℕ :=
  hammingNorm ω

/-- The weight of a Boolean cube vertex is the cardinality of its true coordinates. -/
theorem weight_eq_card_filter {k : ℕ} (ω : Fin k → Bool) :
    weight ω = (Finset.univ.filter fun i ↦ ω i = true).card := by
  rw [weight, hammingNorm]
  simp only [Bool.zero_eq_false, Bool.ne_false_iff]

/-- The all-false vertex of a Boolean cube has weight zero. -/
@[simp]
theorem weight_const_false (k : ℕ) : weight (fun _ : Fin k ↦ false) = 0 := by
  simp [weight_eq_card_filter]

/-- Prepending a coordinate with `Fin.cons` adds one to the weight exactly when it is true. -/
@[simp]
theorem weight_cons {k : ℕ} (b : Bool) (ω : Fin k → Bool) :
    weight (Fin.cons b ω) = weight ω + (if b then 1 else 0) := by
  rw [weight_eq_card_filter, weight_eq_card_filter, Fin.card_filter_univ_succ']
  simp only [Fin.cons_zero, Fin.cons_succ, Nat.add_comm]

/-- The ring endomorphism of `ℂ` given by the identity when `weight ω` is even and complex
conjugation when it is odd. -/
noncomputable def conjPow {k : ℕ} (ω : Fin k → Bool) : ℂ →+* ℂ :=
  if Even (weight ω) then RingHom.id ℂ else starRingEnd ℂ

/-- At even weight, `conjPow ω` is the identity endomorphism. -/
theorem conjPow_of_even {k : ℕ} {ω : Fin k → Bool} (h : Even (weight ω)) :
    conjPow ω = RingHom.id ℂ :=
  ite_eq_left h

/-- At odd weight, `conjPow ω` is the complex conjugation endomorphism. -/
theorem conjPow_of_odd {k : ℕ} {ω : Fin k → Bool} (h : Odd (weight ω)) :
    conjPow ω = starRingEnd ℂ :=
  ite_eq_right (Nat.not_even_iff_odd.mpr h)

/-- At the all-false vertex, `conjPow` is the identity endomorphism. -/
@[simp]
theorem conjPow_const_false (k : ℕ) : conjPow (fun _ : Fin k ↦ false) = RingHom.id ℂ :=
  conjPow_of_even (by simpa only [weight_const_false] using (Even.zero : Even (0 : ℕ)))

/-- Evaluating `conjPow ω` leaves its argument unchanged at even weight and conjugates it
at odd weight. This is a rewrite lemma rather than a simp rule, so that `simp` can use the
norm and conjugation rules without expanding an unknown parity into an `if`. -/
theorem conjPow_apply_eq_ite {k : ℕ} (ω : Fin k → Bool) (z : ℂ) :
    conjPow ω z = if Even (weight ω) then z else conj z := by
  rw [conjPow, DFunLike.ite_apply, RingHom.id_apply]

/-- At even weight, applying `conjPow ω` leaves its argument unchanged. -/
@[simp]
theorem conjPow_apply_of_even {k : ℕ} {ω : Fin k → Bool} (h : Even (weight ω)) (z : ℂ) :
    conjPow ω z = z := by
  rw [conjPow_of_even h, RingHom.id_apply]

/-- At odd weight, applying `conjPow ω` conjugates its argument. -/
@[simp]
theorem conjPow_apply_of_odd {k : ℕ} {ω : Fin k → Bool} (h : Odd (weight ω)) (z : ℂ) :
    conjPow ω z = conj z := by
  rw [conjPow_of_odd h]

/-- The endomorphism `conjPow ω` preserves the complex norm. -/
@[simp]
theorem norm_conjPow {k : ℕ} (ω : Fin k → Bool) (z : ℂ) : ‖conjPow ω z‖ = ‖z‖ := by
  rw [conjPow_apply_eq_ite]
  split
  · rfl
  · exact Complex.norm_conj z

/-- The endomorphism `conjPow ω` commutes with complex conjugation. -/
@[simp]
theorem conjPow_conj {k : ℕ} (ω : Fin k → Bool) (z : ℂ) :
    conjPow ω (conj z) = conj (conjPow ω z) := by
  by_cases h : Even (weight ω)
  · simp only [conjPow_apply_of_even h]
  · simp only [conjPow_apply_of_odd (Nat.not_even_iff_odd.mp h)]

end TauCeti.DiscreteCube
