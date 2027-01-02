/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Order
import Mathlib.Basic.Finite.Prod

/-!
# Uniform bounds on finite families of integers

A single natural number bounds the difference of any two values of a finite family.
`sub_le_induction` gives induction on an upper bound for the difference `μ j - μ i`.
`forall_eq_zero_or_one_or_forall_eq_zero_or_neg_one` describes the families with values between `-1`
and `1` whose differences are at most `1`: the values are all `0` or `1`, or all `0` or `-1`.
-/

/-- A finite family of distinct integers can be written as distinct natural number
distances below a common upper bound. -/
public theorem Function.Injective.exists_injective_eq_sub_natCast {ι : Sort*} [Finite ι]
    {j : ι → ℤ} (hj : Function.Injective j) :
    ∃ (T : ℤ) (ℓ : ι → ℕ), Function.Injective ℓ ∧ ∀ i, j i = T - ℓ i := by
  obtain ⟨T, hT⟩ := Finite.exists_le j
  let ℓ (i : ι) := (T - j i).toNat
  have he (i) : j i = T - ℓ i := by
    have := hT i
    unfold ℓ
    omega
  exact ⟨T, ℓ, fun i k h ↦ hj (by rw [he i, he k, h]), he⟩

namespace TauCeti

/-- A natural number bounds all differences on a finite index type. -/
public theorem exists_forall_sub_le {ι : Type*} [Finite ι] (μ : ι → ℤ) :
    ∃ N : ℕ, ∀ i j, μ j - μ i ≤ N := by
  obtain ⟨N, hbound⟩ := Finite.exists_le fun p : ι × ι ↦ (μ p.2 - μ p.1).toNat
  exact ⟨N, fun i j ↦ (Int.self_le_toNat _).trans (Int.ofNat_le.mpr (hbound (i, j)))⟩

/-- Induction on an upper bound for the difference between two integer values. -/
public theorem sub_le_induction {ι : Type*} (μ : ι → ℤ) (motive : ι → ι → Prop)
    (base : ∀ i j, μ j - μ i ≤ 0 → motive i j)
    (step : ∀ n : ℕ, (∀ i j, μ j - μ i ≤ n → motive i j) →
      ∀ i j, μ j - μ i = (n + 1 : ℤ) → motive i j) :
    ∀ n : ℕ, ∀ i j, μ j - μ i ≤ n → motive i j := by
  intro n
  induction n with
  | zero => simpa using base
  | succ n ih =>
    intro i j hij
    rcases (by omega : μ j - μ i ≤ n ∨ μ j - μ i = (n : ℤ) + 1) with h | h
    · exact ih i j h
    · exact step n ih i j h

/-- If the values of a family of integers lie between `-1` and `1` and differ by at most `1`, then
they are all `0` or `1`, or all `0` or `-1`. -/
public theorem forall_eq_zero_or_one_or_forall_eq_zero_or_neg_one {ι : Sort*} {z : ι → ℤ}
    (h₁ : ∀ j, -1 ≤ z j ∧ z j ≤ 1) (h₂ : ∀ i j, z i - z j ≤ 1) :
    (∀ j, z j = 0 ∨ z j = 1) ∨ ∀ j, z j = 0 ∨ z j = -1 := by
  refine or_iff_not_imp_left.2 fun h j ↦ ?_
  push Not at h
  obtain ⟨i, hi⟩ := h
  have := h₁ i
  have := h₁ j
  have := h₂ j i
  omega

end TauCeti
