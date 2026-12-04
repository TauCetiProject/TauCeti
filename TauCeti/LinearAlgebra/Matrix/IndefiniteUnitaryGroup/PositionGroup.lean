/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The flag-lowering subgroup of a unitary position

Proves closure of `TauCeti.LowersFlag` under `0`, negation, addition, multiplication (sum `0`),
multiplicative shift `g * h - 1`, and inversion `g⁻¹ - 1` (`g : GL n K`), and defines the
**position group** `TauCeti.positionGroup J v : Subgroup (Matrix.unitaryGroupOf J)`.
-/

public section

open Finset Matrix

namespace TauCeti

variable {K : Type*} [Field K] {n : Type*} [Fintype n] {d : ℕ} {v : Matrix n (Fin (d + 1)) K}

/-- The zero matrix lowers any flag with sum `0`. -/
theorem LowersFlag.zero : LowersFlag v 0 0 :=
  lowersFlag_iff.mpr ⟨0, fun _ _ _ ↦ rfl, by simp, by simp⟩

/-- Negating a flag-lowering matrix negates its sum. -/
theorem LowersFlag.neg {Y : Matrix n n K} {σ : K} (h : LowersFlag v Y σ) :
    LowersFlag v (-Y) (-σ) := by
  obtain ⟨N, hN, hYv, rfl⟩ := lowersFlag_iff.mp h
  exact lowersFlag_iff.mpr ⟨-N, fun a b hab ↦ by simp [hN a b hab], by simp [hYv], by simp⟩

/-- The sum of two flag-lowering matrices lowers the flag with the sum of their sums. -/
theorem LowersFlag.add {Y₁ Y₂ : Matrix n n K} {σ₁ σ₂ : K} (h₁ : LowersFlag v Y₁ σ₁)
    (h₂ : LowersFlag v Y₂ σ₂) : LowersFlag v (Y₁ + Y₂) (σ₁ + σ₂) := by
  obtain ⟨N₁, hN₁, hY₁, rfl⟩ := lowersFlag_iff.mp h₁
  obtain ⟨N₂, hN₂, hY₂, rfl⟩ := lowersFlag_iff.mp h₂
  exact lowersFlag_iff.mpr ⟨N₁ + N₂, fun a b hab ↦ by simp [hN₁ a b hab, hN₂ a b hab],
    by rw [Matrix.add_mul, hY₁, hY₂, Matrix.mul_add], by simp [Finset.sum_add_distrib]⟩

/-- The product of two flag-lowering matrices lowers the flag with sum `0`. -/
theorem LowersFlag.mul {Y₁ Y₂ : Matrix n n K} {σ₁ σ₂ : K} (h₁ : LowersFlag v Y₁ σ₁)
    (h₂ : LowersFlag v Y₂ σ₂) : LowersFlag v (Y₁ * Y₂) 0 := by
  obtain ⟨N₁, hN₁, hY₁, -⟩ := lowersFlag_iff.mp h₁
  obtain ⟨N₂, hN₂, hY₂, -⟩ := lowersFlag_iff.mp h₂
  have hM (a : Fin d) (b : Fin (d + 1)) (hab : b.val ≤ a.val + 1) :
      (N₁.submatrix id Fin.castSucc * N₂) a b = 0 := by
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦
      if h : k.val ≤ a.val then by simp [hN₁ a k.castSucc h] else by simp [hN₂ k b (by omega)]
  have hY₁' : Y₁ * v.submatrix id Fin.castSucc =
      v.submatrix id Fin.castSucc * N₁.submatrix id Fin.castSucc := by
    ext i j; simpa [Matrix.mul_apply] using congrFun (congrFun hY₁ i) j.castSucc
  exact lowersFlag_iff.mpr ⟨N₁.submatrix id Fin.castSucc * N₂,
    fun a b hab ↦ hM a b (by omega),
    by rw [Matrix.mul_assoc, hY₂, ← Matrix.mul_assoc, hY₁', Matrix.mul_assoc],
    Finset.sum_eq_zero fun a _ ↦ hM a a.succ le_rfl⟩

variable [DecidableEq n]

/-- If `g - 1` and `h - 1` lower the flag with sums `σ₁, σ₂`, then `g * h - 1` has sum `σ₁ + σ₂`. -/
theorem LowersFlag.mul_sub_one {g h : Matrix n n K} {σ₁ σ₂ : K}
    (hg : LowersFlag v (g - 1) σ₁) (hh : LowersFlag v (h - 1) σ₂) :
    LowersFlag v (g * h - 1) (σ₁ + σ₂) := by
  simpa [show g * h - 1 = (g - 1) * (h - 1) + ((g - 1) + (h - 1)) by noncomm_ring] using
    (hg.mul hh).add (hg.add hh)

private lemma pow_mul_eq_zero_of_lowersFlag {Y : Matrix n n K} {σ : K} (h : LowersFlag v Y σ) :
    Y ^ (d + 1) * v = 0 := by
  obtain ⟨N, hN, hYv, -⟩ := lowersFlag_iff.mp h
  suffices ∀ k : ℕ, ∀ i (j : Fin (d + 1)), j.val < k → (Y ^ k * v) i j = 0 from
    Matrix.ext fun i j ↦ this (d + 1) i j j.isLt
  intro k; induction k with | zero => intro _ _ hj; omega | succ k ih =>
    intro i j hj; rw [pow_succ, Matrix.mul_assoc, hYv, ← Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun a _ ↦ if haj : j.val ≤ a.val then by simp [hN a j haj] else by
      have h0 := ih i a.castSucc (by simp only [Fin.val_castSucc]; omega)
      simp only [Matrix.mul_apply] at h0 ⊢; simp [h0]

/-- For `g : GL n K`, if `g - 1` lowers the flag with sum `σ`, then `g⁻¹ - 1` has sum `-σ`. -/
theorem LowersFlag.inv_sub_one {g : GL n K} {σ : K}
    (hg : LowersFlag v ((g : Matrix n n K) - 1) σ) :
    LowersFlag v ((g⁻¹ : GL n K) - 1) (-σ) := by
  set Y : Matrix n n K := (g : Matrix n n K) - 1
  set S : Matrix n n K := ∑ k ∈ range (d + 1), (-Y) ^ k
  have hgeom : (g : Matrix n n K) * S * v = v := by
    rw [show (g : Matrix n n K) * S = 1 - (-Y) ^ (d + 1) by
        simpa [Y, S, sub_neg_eq_add] using mul_neg_geom_sum (-Y) (d + 1),
      Matrix.sub_mul, Matrix.one_mul, pow_mul_eq_zero_of_lowersFlag hg.neg, sub_zero]
  have hS : ((g⁻¹ : GL n K) : Matrix n n K) * v = S * v := by
    conv_lhs => rw [← hgeom, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp
  have hpow : ∀ k : ℕ, LowersFlag v ((-Y) ^ (k + 2)) 0 := Nat.rec
    (by simpa [pow_two] using hg.neg.mul hg.neg) fun _ ih ↦ by rw [pow_succ]; exact ih.mul hg.neg
  obtain ⟨N, hN, hSv, hσ⟩ := lowersFlag_iff.mp (show LowersFlag v (S - 1) (-σ) by
    rcases d with _ | d'
    · obtain ⟨_, _, _, rfl⟩ := lowersFlag_iff.mp hg; simpa [S] using LowersFlag.zero (v := v)
    · suffices ∀ m, LowersFlag v (∑ k ∈ range (m + 2), (-Y) ^ k - 1) (-σ) from this d'
      exact Nat.rec (by simpa [sum_range_succ] using hg.neg) fun m ih ↦ by
        rw [sum_range_succ, add_sub_right_comm]; simpa using ih.add (hpow m))
  exact lowersFlag_iff.mpr ⟨N, hN, by rw [Matrix.sub_mul, hS, ← Matrix.sub_mul, hSv], hσ⟩

/-- The **position group** of `v` in `unitaryGroupOf J`: the subgroup of `J`-unitary matrices `g`
such that `g - 1` lowers the flag of `v`. -/
def positionGroup [StarRing K] (J : Matrix n n K) (v : Matrix n (Fin (d + 1)) K) :
    Subgroup (unitaryGroupOf J) where
  carrier := {g | ∃ σ, LowersFlag v (((g : GL n K) : Matrix n n K) - 1) σ}
  one_mem' := ⟨0, by simpa using LowersFlag.zero⟩
  mul_mem' := fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ ↦ ⟨σ₁ + σ₂, h₁.mul_sub_one h₂⟩
  inv_mem' := fun ⟨σ, h⟩ ↦ ⟨-σ, h.inv_sub_one⟩

/-- Membership in `positionGroup J v`. -/
@[simp] theorem mem_positionGroup_iff [StarRing K] {J : Matrix n n K} {g : unitaryGroupOf J} :
    g ∈ positionGroup J v ↔ ∃ σ, LowersFlag v (((g : GL n K) : Matrix n n K) - 1) σ :=
  Iff.rfl
end TauCeti
