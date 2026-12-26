/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Combinatorics.Young.PlanePartition.Box.Basic

/-!
# The generating polynomial of the plane partitions in a box

There are finitely many plane partitions in the `a × b × c` box, so their generating function by
size is a polynomial `∑ q ^ |π|` in `ℤ[q]`. This file defines it, computes its values and
coefficients, and rewrites it as a sum over the box model `TauCeti.BoxPlanePartition a b c`, the
antitone maps `Fin a × Fin b → Fin (c + 1)`.

## Main definitions

* `TauCeti.PlanePartition.boxPoly a b c`: the generating polynomial of the plane partitions in the
  `a × b × c` box by size.

## Main results

* `TauCeti.PlanePartition.boxPoly_eq_sum_boxPlanePartition`: the generating polynomial as a sum over
  the box model.
* `TauCeti.PlanePartition.coeff_boxPoly`: its coefficients count the plane partitions in the box of
  a given size.
* `TauCeti.PlanePartition.boxPoly_comm`: it is symmetric in the first two sides of the box.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Section 7.21.
* D. M. Bressoud, *Proofs and Confirmations*, Chapter 3.
-/

public section

open Finset Polynomial

namespace TauCeti

namespace PlanePartition

/-- The **generating polynomial of the plane partitions in the `a × b × c` box** by size,
`∑ q ^ |π|` in `ℤ[q]`. -/
noncomputable def boxPoly (a b c : ℕ) : ℤ[X] :=
  ∑ π : {π : PlanePartition // π.IsInBox a b c}, X ^ π.val.size

theorem boxPoly_def (a b c : ℕ) :
    boxPoly a b c = ∑ π : {π : PlanePartition // π.IsInBox a b c}, X ^ π.val.size := (rfl)

/-- The generating polynomial of the plane partitions in a box is the sum of `q` to the power of
the sum of the values, over the antitone maps `Fin a × Fin b → Fin (c + 1)`. -/
theorem boxPoly_eq_sum_boxPlanePartition (a b c : ℕ) :
    boxPoly a b c = ∑ π : BoxPlanePartition a b c, X ^ ∑ p, (π.val p : ℕ) := by
  simp only [boxPoly_def, ← (boxEquiv a b c).sum_comp, sum_boxEquiv]

/-- The value of the generating polynomial at an element `q` of a ring is the sum of `q ^ |π|` over
the plane partitions `π` in the box. -/
@[simp]
theorem aeval_boxPoly {A : Type*} [Ring A] (a b c : ℕ) (q : A) :
    aeval q (boxPoly a b c) =
      ∑ π : {π : PlanePartition // π.IsInBox a b c}, q ^ π.val.size := by
  simp [boxPoly_def]

/-- The value of the generating polynomial at an integer `q` is the sum of `q ^ |π|` over the plane
partitions `π` in the box. -/
@[simp]
theorem eval_boxPoly (a b c : ℕ) (q : ℤ) :
    (boxPoly a b c).eval q = ∑ π : {π : PlanePartition // π.IsInBox a b c}, q ^ π.val.size := by
  rw [← aeval_boxPoly, coe_aeval_eq_eval]

/-- The coefficient of `q ^ n` in the generating polynomial is the number of plane partitions of
size `n` in the box. -/
theorem coeff_boxPoly (a b c n : ℕ) :
    (boxPoly a b c).coeff n =
      Nat.card {π : PlanePartition // π.IsInBox a b c ∧ π.size = n} := by
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (IsInBox a b c) (size · = n)),
    Nat.card_eq_fintype_card, Fintype.card_subtype, boxPoly_def]
  simp [coeff_X_pow, eq_comm]

/-- The generating polynomial is symmetric in the first two sides of the box, by transposition. -/
theorem boxPoly_comm (a b c : ℕ) : boxPoly a b c = boxPoly b a c := by
  rw [boxPoly_def, boxPoly_def]
  refine sum_nbij' (fun π => ⟨π.val.transpose, isInBox_transpose.2 π.property⟩)
    (fun π => ⟨π.val.transpose, isInBox_transpose.2 π.property⟩) ?_ ?_ ?_ ?_ ?_ <;> simp

/-- If a side of the box is zero, the generating polynomial is `1`, the contribution of the empty
plane partition. -/
theorem boxPoly_eq_one {a b c : ℕ} (h : a = 0 ∨ b = 0 ∨ c = 0) : boxPoly a b c = 1 := by
  rw [boxPoly_def, Fintype.sum_eq_single ⟨0, isInBox_zero a b c⟩ fun π hπ =>
    absurd (Subtype.ext ((isInBox_iff_eq_zero h).1 π.property)) hπ]
  simp

end PlanePartition

end TauCeti
