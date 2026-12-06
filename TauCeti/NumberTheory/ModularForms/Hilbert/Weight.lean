/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Weights for Hilbert modular forms

A weight is an integer at each infinite place, with all entries of the same parity.
Its maximum and the nonnegative half-differences from that maximum determine the
determinant exponents in the arithmetic slash action. Parallel weights have all
half-differences zero.
-/

public section

open NumberField

namespace TauCeti.HilbertModularForm

variable (F : Type*) [Field F]

/-- An integer weight vector whose entries have a common parity. -/
@[ext]
structure Weight where
  /-- The weight at each infinite place. -/
  k : InfinitePlace F → ℤ
  /-- Differences of weights are even. -/
  parity : ∀ v w, Even (k v - k w)

namespace Weight

variable {F}

/-- The weight with constant value `a`. -/
def parallel (a : ℤ) : Weight F where
  k := fun _ ↦ a
  parity := by simp

/-- The value of a parallel weight at every place. -/
@[simp]
theorem parallel_k (a : ℤ) (w : InfinitePlace F) : (parallel a : Weight F).k w = a := (rfl)

/-- A weight is parallel when all its entries coincide. -/
def IsParallel (k : Weight F) : Prop := ∃ a, k = parallel a

/-- Parallelism is constancy of the weight vector. -/
theorem isParallel_iff (k : Weight F) : k.IsParallel ↔ ∃ a, ∀ w, k.k w = a := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, fun _ ↦ rfl⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, Weight.ext (funext ha)⟩

/-- A constant weight vector is parallel. -/
@[simp]
theorem isParallel_parallel (a : ℤ) : (parallel a : Weight F).IsParallel := ⟨a, rfl⟩

variable [Fintype (InfinitePlace F)] [Nonempty (InfinitePlace F)]

/-- The largest entry of a weight. -/
def top (k : Weight F) : ℤ := Finset.univ.sup' Finset.univ_nonempty k.k

/-- Every weight entry is at most the top weight. -/
theorem le_top (k : Weight F) (w : InfinitePlace F) : k.k w ≤ k.top :=
  Finset.le_sup' k.k (Finset.mem_univ w)

/-- The top weight is attained at an infinite place. -/
theorem exists_eq_top (k : Weight F) : ∃ w, k.k w = k.top := by
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty k.k
  exact ⟨w, hw.symm⟩

/-- The difference from the largest weight is even. -/
theorem even_top_sub (k : Weight F) (w : InfinitePlace F) : Even (k.top - k.k w) := by
  obtain ⟨v, hv⟩ := k.exists_eq_top
  rw [← hv]
  exact k.parity v w

/-- The nonnegative half-difference between the top weight and an entry. -/
def m (k : Weight F) (w : InfinitePlace F) : ℕ := ((k.top - k.k w) / 2).toNat

/-- Casting the half-difference back to the integers recovers the exact quotient. -/
theorem m_cast (k : Weight F) (w : InfinitePlace F) :
    (k.m w : ℤ) = (k.top - k.k w) / 2 := by
  rw [m, Int.toNat_of_nonneg (Int.ediv_nonneg (sub_nonneg.mpr (k.le_top w)) (by decide))]

/-- The weight and twice its half-difference recover the top weight. -/
theorem k_add_two_mul_m (k : Weight F) (w : InfinitePlace F) :
    k.k w + 2 * (k.m w : ℤ) = k.top := by
  obtain ⟨a, ha⟩ := k.even_top_sub w
  rw [k.m_cast]
  omega

/-- The largest entry of a parallel weight is its constant value. -/
@[simp]
theorem top_parallel (a : ℤ) : (parallel a : Weight F).top = a := by
  simp [top, parallel, Finset.sup'_const]

/-- A parallel weight has zero half-differences. -/
@[simp]
theorem m_parallel (a : ℤ) (w : InfinitePlace F) : (parallel a : Weight F).m w = 0 := by
  simp [m]

/-- A weight is parallel exactly when all the half-differences vanish. -/
theorem isParallel_iff_m_eq_zero (k : Weight F) : k.IsParallel ↔ ∀ w, k.m w = 0 := by
  constructor
  · rintro ⟨a, rfl⟩ w
    exact m_parallel a w
  · intro h
    refine (isParallel_iff k).mpr ⟨k.top, fun w ↦ ?_⟩
    simpa [h w] using k.k_add_two_mul_m w

end Weight

end TauCeti.HilbertModularForm
