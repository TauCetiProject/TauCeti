/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.FinEquiv

/-!
# Torsors under `ZMod n`

A torsor under `ZMod n` is finite exactly when `n ≠ 0`. Every point is reachable by unit shifts
in either direction, so a function invariant under shifting by `1` is constant. Products and sums
over a finite `ZMod n`-torsor can be reindexed along `i ↦ i +ᵥ i₀` to `Finset.range n`
(`TauCeti.prod_eq_prod_range_zmod_vadd`, `TauCeti.sum_eq_sum_range_zmod_vadd`), and on a finite
torsor, a family with sum zero admits a cyclic antiderivative. For integer sequences on `ZMod n`, a
vanishing first moment modulo `n` lets one choose this antiderivative with zero sum as well.
Cutting the cycle at `i₀` clockwise yields `TauCeti.zmodTorsorClockwiseEquiv i₀ : Fin n ≃ ι`.
-/

public section

namespace TauCeti

/-- A torsor under `ZMod n` is finite when `n ≠ 0`. -/
theorem finite_zmod_torsor (ι : Type*) {n : ℕ} [NeZero n] [AddTorsor (ZMod n) ι] :
    Finite ι := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  exact Finite.of_equiv (ZMod n) (Equiv.vaddConst i₀)

/-- A finite torsor under `ZMod n` has nonzero modulus. -/
theorem neZero_of_finite_zmod_torsor (n : ℕ) (ι : Type*) [AddTorsor (ZMod n) ι] [Finite ι] :
    NeZero n := ⟨by
  rintro rfl
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have := Finite.of_equiv ι (Equiv.vaddConst i₀).symm
  exact not_finite (ZMod 0)⟩

/-- A function on a `ZMod n`-torsor that is invariant under shifting by `1` is constant. -/
theorem eq_of_forall_vadd_one_eq {n : ℕ} {ι α : Type*} [AddTorsor (ZMod n) ι]
    {f : ι → α} (hf : ∀ j : ι, f ((1 : ZMod n) +ᵥ j) = f j) (i₀ i₁ : ι) :
    f i₁ = f i₀ := by
  have hint (k : ℤ) : f ((k : ZMod n) +ᵥ i₀) = f i₀ := by
    induction k using Int.induction_on with
    | zero => rw [Int.cast_zero, zero_vadd]
    | succ k ih => rw [Int.cast_add, Int.cast_one, add_comm, ← vadd_vadd, hf, ih]
    | pred k ih => rw [← ih, ← hf, vadd_vadd, Int.cast_sub, Int.cast_one, add_sub_cancel]
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (i₁ -ᵥ i₀)
  rw [← vsub_vadd i₁ i₀, ← hk, hint]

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
  have := neZero_of_finite_zmod_torsor n ι
  let z : ι → M := fun j ↦ ∑ k ∈ Finset.range (j -ᵥ i₀).val, g ((k : ZMod n) +ᵥ i₀)
  refine ⟨z, fun j ↦ ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x : ZMod n, x +ᵥ i₀ = j := ⟨j -ᵥ i₀, vsub_vadd j i₀⟩
  have hval : ((1 : ZMod n) + x).val = (x.val + 1) % n := by
    rw [← ZMod.val_natCast, Nat.cast_succ, ZMod.natCast_zmod_val, add_comm]
  have hstep : ∑ k ∈ Finset.range (x.val + 1), g ((k : ZMod n) +ᵥ i₀) =
      (∑ k ∈ Finset.range x.val, g ((k : ZMod n) +ᵥ i₀)) + g (x +ᵥ i₀) := by
    rw [Finset.sum_range_succ, ZMod.natCast_zmod_val]
  simp only [z, vadd_vadd, vadd_vsub, hval]
  rcases Nat.lt_or_ge (x.val + 1) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt, hstep]
  · have heq : x.val + 1 = n := le_antisymm x.val_lt hge
    rw [← hstep, heq, Nat.mod_self, Finset.range_zero, Finset.sum_empty,
      ← sum_eq_sum_range_zmod_vadd g i₀, hg]

/-- Shifting a sequence by `k` increases its first moment modulo `n` by `k` times its sum. -/
theorem sum_mul_sub_shift {n : ℕ} [NeZero n] (f : ZMod n → ℤ) (k : ZMod n) :
    ∑ i : ZMod n, i * ((f (i - k) - f i : ℤ) : ZMod n) = k * ((∑ i, f i : ℤ) : ZMod n) := by
  simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  rw [← Equiv.sum_comp (Equiv.addRight k) (fun i ↦ i * (f (i - k) : ZMod n))]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Int.cast_sum, add_sub_cancel_left]

/-- A zero-sum integer sequence with vanishing first moment modulo `n` admits a zero-sum
cyclic antiderivative. -/
theorem exists_sum_eq_zero_and_sub_sub_one_eq {n : ℕ} [NeZero n] (v : ZMod n → ℤ)
    (hsum : ∑ j : ZMod n, v j = 0)
    (hw : ∑ j : ZMod n, j * (v j : ZMod n) = 0) :
    ∃ b : ZMod n → ℤ, (∑ j : ZMod n, b j = 0) ∧ ∀ j : ZMod n, b j - b (j - 1) = v j := by
  have hsum_shift : ∑ j : ZMod n, v (j + 1) = 0 :=
    (Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ v fun _ ↦ rfl).trans hsum
  obtain ⟨b0, hb0'⟩ := exists_forall_vadd_one_eq_add hsum_shift
  have hb0 (j : ZMod n) : b0 j - b0 (j - 1) = v j := by
    have h := hb0' (j - 1)
    rw [vadd_eq_add, add_comm, sub_add_cancel] at h
    exact sub_eq_iff_eq_add'.mpr h
  have hdvd : (n : ℤ) ∣ ∑ j : ZMod n, b0 j := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp ?_
    have hparts : -∑ j : ZMod n, (b0 j : ZMod n) = ∑ j : ZMod n, j * (v j : ZMod n) := by
      simp_rw [← hb0, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
      have hreindex : ∑ j : ZMod n, j * (b0 (j - 1) : ZMod n) =
          ∑ j : ZMod n, (j + 1) * (b0 j : ZMod n) :=
        Fintype.sum_equiv (Equiv.subRight (1 : ZMod n)) _ _ fun j ↦ by simp
      rw [hreindex, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    push_cast
    exact neg_eq_zero.mp (hparts.trans hw)
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨fun j ↦ b0 j - q, ?_, fun j ↦ by simpa using hb0 j⟩
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, hq]
  ring

/-- The clockwise enumeration `p ↦ -(p : ZMod n) +ᵥ i₀` of a `ZMod n`-torsor cut at `i₀`. -/
def zmodTorsorClockwiseEquiv {n : ℕ} [NeZero n] {ι : Type*} [AddTorsor (ZMod n) ι] (i₀ : ι) :
    Fin n ≃ ι :=
  ((ZMod.finEquiv n).toEquiv.trans (Equiv.neg (ZMod n))).trans (Equiv.vaddConst i₀)

/-- Evaluating `zmodTorsorClockwiseEquiv i₀` at `p : Fin n` gives `-(p : ZMod n) +ᵥ i₀`. -/
@[simp]
theorem zmodTorsorClockwiseEquiv_apply {n : ℕ} [NeZero n] {ι : Type*} [AddTorsor (ZMod n) ι]
    (i₀ : ι) (p : Fin n) :
    zmodTorsorClockwiseEquiv i₀ p = -((p : ℕ) : ZMod n) +ᵥ i₀ := by
  simp [zmodTorsorClockwiseEquiv]

/-- The inverse of `zmodTorsorClockwiseEquiv i₀` sends `j : ι` to the canonical `Fin n`
representative of `-(j -ᵥ i₀)`. -/
@[simp]
theorem zmodTorsorClockwiseEquiv_symm_apply {n : ℕ} [NeZero n] {ι : Type*} [AddTorsor (ZMod n) ι]
    (i₀ j : ι) :
    (zmodTorsorClockwiseEquiv i₀).symm j = (ZMod.finEquiv n).symm (-(j -ᵥ i₀)) := by
  simp [zmodTorsorClockwiseEquiv]

end TauCeti
