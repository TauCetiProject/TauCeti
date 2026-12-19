/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Algebra.Ring.GeomSum

/-!
# Finite geometric inversion in a ranked incidence algebra

On a locally finite partial order with a strictly increasing natural-valued rank, an incidence
function with zero diagonal is locally nilpotent: its `n`th power vanishes on an interval whose
rank difference is less than `n`. This does not assert global nilpotence, nor require the order
to be finite.

`IncidenceAlgebra.geometricInverse` sums the geometric series separately on each interval.
For a zero-diagonal function `f`, it is a two-sided inverse of `1 - f`. The cutoff may be
increased without changing an entry; this permits the usual finite telescoping identity to
prove both convolution laws with a common cutoff on all subintervals.
-/

public section

open Finset

namespace IncidenceAlgebra

variable {R α : Type*}

section Sum

variable [LE α]

/-- Evaluation of a finite sum of incidence functions is the sum of their evaluations. -/
@[simp]
theorem sum_apply [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → IncidenceAlgebra R α) (a b : α) :
    (∑ i ∈ s, f i) a b = ∑ i ∈ s, f i a b := by
  induction s using Finset.cons_induction with
  | empty => simp [zero_apply]
  | cons i s hi ih => simp [Finset.sum_cons, add_apply, ih]

end Sum

variable [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

section Semiring

variable [Semiring R] (f : IncidenceAlgebra R α) (ρ : α → ℕ)

/-- A zero-diagonal incidence function cannot have a nonzero `n`th power on an interval
with rank difference less than `n`. -/
theorem pow_apply_eq_zero_of_rank_lt (hf : ∀ a, f a a = 0) (hρ : StrictMono ρ)
    {n : ℕ} {a b : α} (h : ρ b < ρ a + n) : (f ^ n) a b = 0 := by
  induction n generalizing a b with
  | zero =>
    have hab : a ≠ b := by rintro rfl; omega
    simp [hab]
  | succ n ih =>
    rw [pow_succ', mul_apply]
    refine sum_eq_zero fun x hx => ?_
    obtain ⟨hax, hxb⟩ := mem_Icc.mp hx
    by_cases hxa : x = a
    · subst x
      simp [hf]
    · have hr := hρ (lt_of_le_of_ne hax (Ne.symm hxa))
      rw [ih (by omega), mul_zero]

/-- The entrywise finite geometric series. For a zero-diagonal `f` and a strictly increasing
rank `ρ`, this is the inverse of `1 - f`. -/
def geometricInverse : IncidenceAlgebra R α where
  toFun a b := ∑ n ∈ range (ρ b - ρ a + 1), (f ^ n) a b
  eq_zero_of_not_le' _ _ hab := sum_eq_zero fun _ _ => apply_eq_zero_of_not_le hab _

/-- The defining finite geometric series on an interval. -/
theorem geometricInverse_apply (a b : α) :
    f.geometricInverse ρ a b = ∑ n ∈ range (ρ b - ρ a + 1), (f ^ n) a b := (rfl)

/-- Any cutoff at least the rank difference gives the same geometric inverse entry. -/
theorem geometricInverse_apply_eq_sum (hf : ∀ a, f a a = 0) (hρ : StrictMono ρ)
    {a b : α} {N : ℕ} (hN : ρ b - ρ a ≤ N) :
    f.geometricInverse ρ a b = (∑ n ∈ range (N + 1), f ^ n) a b := by
  rw [geometricInverse_apply, sum_apply]
  exact sum_subset (range_mono (by omega)) fun n hn hn' => by
    apply f.pow_apply_eq_zero_of_rank_lt ρ hf hρ
    simp only [mem_range] at hn hn'
    omega

/-- The entrywise geometric series has diagonal one. -/
@[simp]
theorem geometricInverse_self (a : α) :
    f.geometricInverse ρ a a = 1 := by
  simp [geometricInverse_apply]

end Semiring

variable [Ring R] (f : IncidenceAlgebra R α) (ρ : α → ℕ)

/-- The finite geometric inverse is a right inverse of `1 - f`. -/
theorem one_sub_mul_geometricInverse (hf : ∀ a, f a a = 0) (hρ : StrictMono ρ) :
    (1 - f) * f.geometricInverse ρ = 1 := by
  ext a b _hab
  let N := ρ b - ρ a
  have hcut (x : α) (hx : x ∈ Icc a b) :
      f.geometricInverse ρ x b = (∑ n ∈ range (N + 1), f ^ n) x b :=
    f.geometricInverse_apply_eq_sum ρ hf hρ (by
      have := hρ.monotone (mem_Icc.mp hx).1
      omega)
  calc
    _ = ((1 - f) * ∑ n ∈ range (N + 1), f ^ n) a b := by
      simp only [mul_apply]
      exact sum_congr rfl fun x hx => congrArg ((1 - f) a x * ·) (hcut x hx)
    _ = (1 - f ^ (N + 1)) a b := by rw [mul_neg_geom_sum]
    _ = _ := by
      rw [sub_apply, f.pow_apply_eq_zero_of_rank_lt ρ hf hρ (by dsimp [N]; omega), sub_zero]

/-- The finite geometric inverse is also a left inverse of `1 - f`. -/
theorem geometricInverse_mul_one_sub (hf : ∀ a, f a a = 0) (hρ : StrictMono ρ) :
    f.geometricInverse ρ * (1 - f) = 1 := by
  ext a b _hab
  let N := ρ b - ρ a
  have hcut (x : α) (hx : x ∈ Icc a b) :
      f.geometricInverse ρ a x = (∑ n ∈ range (N + 1), f ^ n) a x :=
    f.geometricInverse_apply_eq_sum ρ hf hρ (by
      have := hρ.monotone (mem_Icc.mp hx).2
      omega)
  calc
    _ = ((∑ n ∈ range (N + 1), f ^ n) * (1 - f)) a b := by
      simp only [mul_apply]
      exact sum_congr rfl fun x hx => congrArg (· * (1 - f) x b) (hcut x hx)
    _ = (1 - f ^ (N + 1)) a b := by rw [geom_sum_mul_neg]
    _ = _ := by
      rw [sub_apply, f.pow_apply_eq_zero_of_rank_lt ρ hf hρ (by dsimp [N]; omega), sub_zero]

end IncidenceAlgebra
