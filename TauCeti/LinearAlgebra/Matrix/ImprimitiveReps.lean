/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.FixedDetMatrices

import TauCeti.Algebra.Module.Primitive.Matrix

/-!
# The imprimitive representatives of squarefree and prime-square determinant

`FixedDetMatrices.primitiveReps n` collects the primitive matrices among the upper-triangular
representatives `FixedDetMatrices.reps n` of the integral matrices of determinant `n` modulo
`SL(2, ℤ)`. This file describes the imprimitive representatives in two cases.

* At a squarefree determinant there are none: a common factor of the entries would contribute its
  square to the determinant (`FixedDetMatrices.isPrimitive_of_squarefree`).
* At the square `p²` of a prime there is exactly one, the scalar matrix `p`. A representative
  `(a b; 0 d)` has diagonal `(1, p²)`, `(p, p)` or `(p², 1)`, and only `(p, p)` leaves room for a
  common factor; then `p ∣ b` with `0 ≤ b < p` forces `b = 0`.

## Main definitions

* `FixedDetMatrices.scalarRep p`: the scalar matrix `p`, of determinant `p²`.

## Main results

* `FixedDetMatrices.primitiveReps_eq_toFinset_reps_of_squarefree`: at a squarefree determinant
  every representative is primitive.
* `FixedDetMatrices.scalarRep_mem_reps` and `FixedDetMatrices.not_isPrimitive_scalarRep`: for
  `p > 1` the scalar matrix `p` is an imprimitive representative of determinant `p²`.
* `FixedDetMatrices.eq_scalarRep_of_not_isPrimitive`: for prime `p` it is the only one, so
  (`FixedDetMatrices.toFinset_reps_eq_insert_scalarRep_primitiveReps`) the representatives of
  determinant `p²` are the primitive ones and the scalar matrix `p`.
-/

public section

open Matrix

namespace FixedDetMatrices

/-- **At a squarefree determinant every representative is primitive**, so `primitiveReps n` is all
of `reps n`. -/
theorem primitiveReps_eq_toFinset_reps_of_squarefree {n : ℤ} (hn : Squarefree n) :
    primitiveReps n = (reps n).toFinset :=
  Finset.ext fun A ↦ by simpa [mem_primitiveReps] using fun _ ↦ isPrimitive_of_squarefree hn A

/-- The scalar matrix `p`, of determinant `p²`. -/
def scalarRep (p : ℕ) : FixedDetMatrix (Fin 2) ℤ ((p ^ 2 : ℕ) : ℤ) :=
  FixedDetMatrix.diagonal p p (by push_cast; ring)

/-- The underlying matrix of `scalarRep p` is `diag(p, p)`. -/
@[simp]
theorem val_scalarRep (p : ℕ) : (scalarRep p).val = !![(p : ℤ), 0; 0, (p : ℤ)] :=
  FixedDetMatrix.val_diagonal _ _ _

variable {p : ℕ}

/-- For `p > 0` the scalar matrix `p` is an upper-triangular representative. -/
theorem scalarRep_mem_reps (hp : 0 < p) : scalarRep p ∈ reps ((p ^ 2 : ℕ) : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hp]

/-- For `p ≠ 1` the scalar matrix `p` is not primitive: `p` divides each of its entries. -/
theorem not_isPrimitive_scalarRep (hp : p ≠ 1) : ¬TauCeti.IsPrimitive (scalarRep p).val :=
  fun h ↦ hp <| h.eq_one_of_natCast_dvd_entries fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp

/-- **For prime `p`, the scalar matrix `p` is the only imprimitive representative of determinant
`p²`.** For `(a b; 0 d) ∈ reps (p²)` the diagonal is `(1, p²)`, `(p, p)` or `(p², 1)`; only
`(p, p)` leaves room for a common factor, and then `p ∣ b` with `0 ≤ b < p` forces `b = 0`. -/
theorem eq_scalarRep_of_not_isPrimitive (hp : p.Prime)
    {A : FixedDetMatrix (Fin 2) ℤ ((p ^ 2 : ℕ) : ℤ)} (hA : A ∈ reps ((p ^ 2 : ℕ) : ℤ))
    (hprim : ¬TauCeti.IsPrimitive A.val) : A = scalarRep p := by
  rw [isPrimitive_iff_coprime_entries ⟨A, hA⟩] at hprim
  obtain ⟨h10, h00, h01, h11⟩ := hA
  have had : A.val 0 0 * A.val 1 1 = p ^ 2 := by
    exact_mod_cast apply_zero_zero_mul_apply_one_one h10
  have hd : 0 < A.val 1 1 :=
    pos_of_mul_pos_right (by rw [had]; exact pow_pos (by exact_mod_cast hp.pos) 2) h00.le
  rw [abs_of_nonneg h01, abs_of_pos hd] at h11
  lift A.val 0 0 to ℕ using h00.le with a ha
  lift A.val 1 1 to ℕ using hd.le with d hd'
  lift A.val 0 1 to ℕ using h01 with b hb
  simp only [Int.natAbs_natCast] at hprim
  have had' : a * d = p ^ 2 := by exact_mod_cast had
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro _ had')
  interval_cases i
  · simp at hprim
  · have hdp : d = p := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← sq, ← had', pow_one])
    subst d
    rw [pow_one, Nat.gcd_self, Nat.Prime.coprime_iff_not_dvd hp, not_not] at hprim
    have hb0 : b = 0 := Nat.eq_zero_of_dvd_of_lt hprim (by exact_mod_cast h11)
    subst b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← ha, ← hd', ← hb, h10]
  · have hd1 : d = 1 :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (had'.trans (mul_one _).symm)
    subst d
    simp at hprim

/-- **The representatives of determinant `p²`, for prime `p`,** are the primitive ones and the
scalar matrix `p`. -/
theorem toFinset_reps_eq_insert_scalarRep_primitiveReps
    [DecidableEq (FixedDetMatrix (Fin 2) ℤ ((p ^ 2 : ℕ) : ℤ))] (hp : p.Prime) :
    (reps ((p ^ 2 : ℕ) : ℤ)).toFinset =
      insert (scalarRep p) (primitiveReps ((p ^ 2 : ℕ) : ℤ)) := by
  ext A
  rw [Set.mem_toFinset, Finset.mem_insert, mem_primitiveReps]
  refine ⟨fun hA ↦ ?_, ?_⟩
  · by_cases h : TauCeti.IsPrimitive A.val
    · exact Or.inr ⟨hA, h⟩
    · exact Or.inl (eq_scalarRep_of_not_isPrimitive hp hA h)
  · rintro (rfl | ⟨hA, -⟩)
    exacts [scalarRep_mem_reps hp.pos, hA]

end FixedDetMatrices
