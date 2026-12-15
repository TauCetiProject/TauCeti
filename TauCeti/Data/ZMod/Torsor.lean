/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Data.ZMod.Basic

import TauCeti.Data.ZMod.FinEquiv

/-!
# Torsors under `ZMod n`

A torsor under `ZMod n` is finite exactly when `n ≠ 0`. Every point is reachable by unit shifts
in either direction, so a function invariant under shifting by `1` is constant. Products and sums
over a finite `ZMod n`-torsor can be reindexed along `i ↦ i +ᵥ i₀` to `Finset.range n`
(`TauCeti.prod_eq_prod_range_zmod_vadd`, `TauCeti.sum_eq_sum_range_zmod_vadd`), and on a finite
torsor, a family with sum zero admits a cyclic antiderivative.
-/

public section

namespace TauCeti

/-- A torsor under `ZMod n` is finite when `n ≠ 0`. -/
theorem finite_zmod_torsor (ι : Type*) {n : ℕ} [NeZero n] [AddTorsor (ZMod n) ι] :
    Finite ι := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  exact Finite.of_equiv (ZMod n) (Equiv.vaddConst i₀)

/-- A finite torsor under `ZMod n` has nonzero modulus. -/
theorem neZero_of_finite_zmod_torsor {n : ℕ} {ι : Type*} [AddTorsor (ZMod n) ι] [Finite ι]
    (i₀ : ι) : NeZero n := ⟨by
  rintro rfl
  have := Finite.of_equiv ι (Equiv.vaddConst i₀).symm
  exact not_finite (ZMod 0)⟩

/-- A function on a `ZMod n`-torsor that is invariant under shifting by `1` is constant. -/
theorem eq_of_forall_vadd_one_eq {n : ℕ} {ι α : Type*} [AddTorsor (ZMod n) ι]
    {f : ι → α} (hf : ∀ j : ι, f ((1 : ZMod n) +ᵥ j) = f j) (i₀ i₁ : ι) :
    f i₁ = f i₀ := by
  have hnat (k : ℕ) : f ((k : ZMod n) +ᵥ i₀) = f i₀ := by
    induction k with
    | zero => rw [Nat.cast_zero, zero_vadd]
    | succ k ih => rw [Nat.cast_succ, add_comm (k : ZMod n) 1, ← vadd_vadd, hf, ih]
  cases n with
  | zero =>
    have hneg : ∀ k : ℕ, f (-(k : ZMod 0) +ᵥ i₀) = f i₀ := fun k ↦ by
      induction k with
      | zero => rw [Nat.cast_zero, neg_zero, zero_vadd]
      | succ k ih =>
        rw [Nat.cast_succ, neg_add, add_comm (-(k : ZMod 0)) (-1), ← vadd_vadd,
          ← hf ((-1 : ZMod 0) +ᵥ (-(k : ZMod 0) +ᵥ i₀)), vadd_neg_vadd, ih]
    rw [← vsub_vadd i₁ i₀]
    obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (i₁ -ᵥ i₀)
    · rw [show (i₁ -ᵥ i₀ : ZMod 0) = (k : ZMod 0) from hk, hnat]
    · rw [show (i₁ -ᵥ i₀ : ZMod 0) = -(k : ZMod 0) from hk, hneg]
  | succ m =>
    rw [← vsub_vadd i₁ i₀, ← ZMod.natCast_zmod_val (i₁ -ᵥ i₀)]
    exact hnat _

/-- **Multiplying around a cycle from a base point.** For `n > 0`, the product of `f` over a
torsor `ι` under `ZMod n` is its product along `i ↦ i +ᵥ i₀` over `range n`, for any base point
`i₀`. For `ι = ZMod n` this reads `∏ j, f j = ∏ i ∈ range n, f (i + i₀)`. -/
@[to_additive /-- **Summing around a cycle from a base point.** For `n > 0`, the sum of `f` over
a torsor `ι` under `ZMod n` is its sum along `i ↦ i +ᵥ i₀` over `range n`, for any base point
`i₀`. For `ι = ZMod n` this reads `∑ j, f j = ∑ i ∈ range n, f (i + i₀)`. -/]
theorem prod_eq_prod_range_zmod_vadd {n : ℕ} {ι M : Type*} [CommMonoid M] [NeZero n]
    [AddTorsor (ZMod n) ι] [Fintype ι] (f : ι → M) (i₀ : ι) :
    ∏ j : ι, f j = ∏ i ∈ Finset.range n, f ((i : ZMod n) +ᵥ i₀) := by
  rw [← (Equiv.vaddConst i₀).prod_comp, ← ZMod.prod_val_eq_prod_range]
  simp only [Equiv.coe_vaddConst, ZMod.natCast_zmod_val]

/-- Given a family `g : ι → M` on a finite `ZMod n`-torsor with `∑ j, g j = 0`, there is a
cyclic antiderivative `z : ι → M` satisfying `z ((1 : ZMod n) +ᵥ j) = z j + g j` for every `j`. -/
theorem exists_forall_vadd_one_eq_add {n : ℕ} {ι M : Type*} [AddCommMonoid M]
    [AddTorsor (ZMod n) ι] [Fintype ι] {g : ι → M} (hg : ∑ j : ι, g j = 0) :
    ∃ z : ι → M, ∀ j : ι, z ((1 : ZMod n) +ᵥ j) = z j + g j := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have := neZero_of_finite_zmod_torsor i₀
  by_cases hn : n = 1
  · subst hn
    refine ⟨fun _ ↦ 0, fun j ↦ ?_⟩
    have hj : g j = 0 := by
      have hsum := sum_eq_sum_range_zmod_vadd g j
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_vadd] at hsum
      rw [← hsum, hg]
    simp [hj]
  · have : Fact (1 < n) := ⟨by have := NeZero.pos n; omega⟩
    let z : ι → M := fun j ↦ ∑ k ∈ Finset.range (j -ᵥ i₀).val, g ((k : ZMod n) +ᵥ i₀)
    refine ⟨z, fun j ↦ ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x : ZMod n, x +ᵥ i₀ = j := ⟨j -ᵥ i₀, vsub_vadd j i₀⟩
    simp only [z, vadd_vadd, vadd_vsub]
    by_cases hlt : x.val + 1 < n
    · rw [add_comm, ZMod.val_add, ZMod.val_one n, Nat.mod_eq_of_lt hlt, Finset.sum_range_succ,
        ZMod.natCast_zmod_val]
    · have heq : x.val + 1 = n := by have := x.val_lt; omega
      rw [add_comm, ZMod.val_add, ZMod.val_one n, heq, Nat.mod_self, Finset.range_zero,
        Finset.sum_empty]
      have hfull : (∑ k ∈ Finset.range x.val, g ((k : ZMod n) +ᵥ i₀)) + g (x +ᵥ i₀) = 0 := by
        calc
          (∑ k ∈ Finset.range x.val, g ((k : ZMod n) +ᵥ i₀)) + g (x +ᵥ i₀)
              = ∑ k ∈ Finset.range (x.val + 1), g ((k : ZMod n) +ᵥ i₀) := by
            rw [Finset.sum_range_succ, ZMod.natCast_zmod_val]
          _ = ∑ k ∈ Finset.range n, g ((k : ZMod n) +ᵥ i₀) := by rw [heq]
          _ = 0 := by rw [← sum_eq_sum_range_zmod_vadd g i₀, hg]
      exact hfull.symm

end TauCeti
