/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Basic
public import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic.NoncommRing

/-!
# Conjugacy of nilHecke dots

The element `1 + (x (r + 1) - x r) * d r` is an involutive unit which exchanges the
adjacent dot generators. Consequently all dots in the presented nilHecke algebra are
conjugate by units. These identities hold over any commutative coefficient ring, including
rings with zero divisors, and use only the defining relations.

Conjugacy transports polynomial relations between strands. In particular a cyclotomic
relation on the first dot forces the same power relation on every dot.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the nilHecke relations and the polynomial divided-difference convention.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The adjacent permutation inside the nilHecke algebra, expressed using dots and a crossing.
In the polynomial representation this acts by interchanging the two variables. -/
def reflection (r : Fin (n - 1)) : NilHeckeAlgebra R n :=
  1 + (x ⟨r + 1, by omega⟩ - x ⟨r, by omega⟩) * d r

/-- The formula expressing an adjacent permutation using the nilHecke generators. -/
theorem reflection_def (r : Fin (n - 1)) :
    reflection (R := R) r = 1 + (x ⟨r + 1, by omega⟩ - x ⟨r, by omega⟩) * d r := (rfl)

/-- The adjacent permutation exchanges the left dot with the right dot. -/
theorem reflection_mul_x_left (r : Fin (n - 1)) :
    reflection (R := R) r * x ⟨r, by omega⟩ =
      x ⟨r + 1, by omega⟩ * reflection r := by
  rw [reflection_def]
  noncomm_ring [d_mul_x,
    (commute_x (R := R) (⟨r + 1, by omega⟩ : Fin n) ⟨r, by omega⟩).left_comm]

/-- Each adjacent permutation is an involution, also in characteristic two. -/
@[simp]
theorem reflection_mul_self (r : Fin (n - 1)) :
    reflection (R := R) r * reflection r = 1 := by
  have hleft : d (R := R) r * (x ⟨r, by omega⟩ * d r) = d r := by
    rw [← mul_assoc, d_mul_x]
    simp [add_mul, mul_assoc]
  have hright : d (R := R) r * (x ⟨r + 1, by omega⟩ * d r) = -d r := by
    have h := x_mul_d (R := R) r
    have heq : d (R := R) r * x ⟨r + 1, by omega⟩ = x ⟨r, by omega⟩ * d r - 1 := by
      exact eq_sub_iff_add_eq.mpr h.symm
    rw [← mul_assoc, heq]
    simp [sub_mul, mul_assoc]
  rw [reflection_def]
  noncomm_ring [hleft, hright]

/-- The unit which exchanges two adjacent dot generators. Its inverse is itself. -/
def reflectionUnit (r : Fin (n - 1)) : (NilHeckeAlgebra R n)ˣ where
  val := reflection r
  inv := reflection r
  val_inv := reflection_mul_self r
  inv_val := reflection_mul_self r

@[simp]
theorem coe_reflectionUnit (r : Fin (n - 1)) :
    (reflectionUnit (R := R) r : NilHeckeAlgebra R n) = reflection r := (rfl)

@[simp]
theorem reflectionUnit_inv (r : Fin (n - 1)) :
    (reflectionUnit (R := R) r)⁻¹ = reflectionUnit r := by
  ext
  rfl

/-- Adjacent dot generators are conjugate by an involutive unit. -/
theorem isConj_x_adjacent (r : Fin (n - 1)) :
    IsConj (x (R := R) (⟨r, by omega⟩ : Fin n)) (x ⟨r + 1, by omega⟩) :=
  ⟨reflectionUnit r, reflection_mul_x_left r⟩

/-- All dot generators of the nilHecke algebra are conjugate by units. -/
theorem isConj_x (i j : Fin n) : IsConj (x (R := R) i) (x j) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have h (k : ℕ) (hk : k < n) :
      IsConj (x (R := R) (⟨0, hn⟩ : Fin n)) (x ⟨k, hk⟩) := by
    induction k with
    | zero => exact IsConj.refl _
    | succ k ih =>
      exact (ih (by omega)).trans (isConj_x_adjacent (R := R) ⟨k, by omega⟩)
  exact (h i i.isLt).symm.trans (h j j.isLt)

end TauCeti.NilHeckeAlgebra
