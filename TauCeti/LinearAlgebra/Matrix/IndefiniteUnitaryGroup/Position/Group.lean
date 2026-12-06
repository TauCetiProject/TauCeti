/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.OrthogonalSum

/-!
# The flag-lowering subgroup of a unitary position

Given a matrix `v : Matrix n (Fin (d + 1)) K`, `TauCeti.LowersFlag v Y σ` expresses that `Y` maps
the flag of columns of `v` strictly downwards with superdiagonal sum `σ`. This file proves closure
of `TauCeti.LowersFlag` under `0`, negation, addition, multiplication (with sum `0`), higher
powers (`k ≥ 2`, sum `0`), partial geometric sums, multiplicative shifts `g * h - 1`, and
inversion `g⁻¹ - 1` (`g : GL n K`). It defines the **flag-lowering subgroup**
`TauCeti.flagLoweringSubgroup v : Subgroup (GL n K)` and its restriction, the **position group**
`TauCeti.positionGroup J v : Subgroup (Matrix.unitaryGroupOf J)`.

For a position `(v, i₀)` of `U(J')` in `U(J)`, `TauCeti.positionGroup J v` is the group of the
position over which periods of discrete-series matrix coefficients are integrated: for every `g`
in this subgroup, `g - 1` lowers the flag of `v` (and when `J` is invertible, its form adjoint is
`g⁻¹ - 1`, which also lowers the flag by `TauCeti.LowersFlag.inv_sub_one`), supplying the
flag-lowering hypotheses of `TauCeti.IsUnitaryPosition.trace_eq` and
`TauCeti.IsStationaryPosition.trace_mul_sub_trace_mul_eq` once an induced matrix `Y'` satisfying
`TauCeti.InducesModFlag v i₀ (g - 1) Y'` is provided.

## Main definitions and results

* `TauCeti.LowersFlag.zero`, `TauCeti.LowersFlag.neg`, `TauCeti.LowersFlag.add`: additive closure.
* `TauCeti.LowersFlag.mul`, `TauCeti.LowersFlag.pow`: products and powers `k ≥ 2` have sum `0`.
* `TauCeti.LowersFlag.pow_mul_eq_zero`: `Y ^ (d + 1) * v = 0` when `Y` lowers the flag of `v`.
* `TauCeti.LowersFlag.geom_sum_sub_one`: partial geometric sums `∑ k ∈ range (m + 2), Y ^ k - 1`
  lower the flag with sum `σ`.
* `TauCeti.LowersFlag.mul_sub_one`, `TauCeti.LowersFlag.inv_sub_one`: closure under `g * h - 1`
  and `g⁻¹ - 1` (`g : GL n K`).
* `TauCeti.flagLoweringSubgroup`, `TauCeti.mem_flagLoweringSubgroup_iff`: the subgroup of
  `GL n K` of matrices `g` with `g - 1` flag-lowering.
* `TauCeti.positionGroup`, `TauCeti.mem_positionGroup_iff`: its restriction to
  `Matrix.unitaryGroupOf J`, the position group.
* `TauCeti.lowersFlag_conj_fromBlocksInl_sub_one`,
  `TauCeti.inducesModFlag_conj_fromBlocksInl_sub_one`: `w * fromBlocksInl J D g * w⁻¹ - 1` lowers
  the flag of `w.toCols₂` with sum `0` and induces `g - 1` on `w.toCols₁`.

## References

* H. He, *On the Gan–Gross–Prasad conjecture for `U(p, q)`*, Invent. Math. 209 (2017),
  837–884.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): the `LowersFlag` closure lemmas, the
  Neumann-series inverse proof `TauCeti.LowersFlag.inv_sub_one`, and `TauCeti.positionGroup` are
  adapted from `New.DiscreteSeries.LowersFlag.inv` and `New.DiscreteSeries.positionGroup`,
  and `TauCeti.lowersFlag_conj_fromBlocksInl_sub_one` and
  `TauCeti.inducesModFlag_conj_fromBlocksInl_sub_one` are adapted from
  `lowersFlag_conj_inl_sub_one` and `inducesOn_conj_inl_sub_one`, all in
  `src/New/Appendix/DiscreteSeries/PositionGroup.lean`.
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

/-- If `g - 1` and `h - 1` lower the flag with sums `σ₁` and `σ₂`, then `g * h - 1` lowers the
flag with sum `σ₁ + σ₂`. -/
theorem LowersFlag.mul_sub_one {g h : Matrix n n K} {σ₁ σ₂ : K}
    (hg : LowersFlag v (g - 1) σ₁) (hh : LowersFlag v (h - 1) σ₂) :
    LowersFlag v (g * h - 1) (σ₁ + σ₂) := by
  have hmul : g * h - 1 = (g - 1) * (h - 1) + ((g - 1) + (h - 1)) := by noncomm_ring
  rw [hmul]
  simpa using (hg.mul hh).add (hg.add hh)

/-- Any power `Y ^ k` (`k ≥ 2`) of a flag-lowering matrix lowers the flag with sum `0`. -/
theorem LowersFlag.pow {Y : Matrix n n K} {σ : K} (h : LowersFlag v Y σ) {k : ℕ}
    (hk : 2 ≤ k) : LowersFlag v (Y ^ k) 0 := by
  induction k, hk using Nat.le_induction with
  | base => simpa [pow_two] using h.mul h
  | succ k _ ih => rw [pow_succ]; exact ih.mul h

/-- If `Y` lowers the flag of `v : Matrix n (Fin (d + 1)) K`, then `Y ^ (d + 1) * v = 0`. -/
theorem LowersFlag.pow_mul_eq_zero {Y : Matrix n n K} {σ : K} (h : LowersFlag v Y σ) :
    Y ^ (d + 1) * v = 0 := by
  obtain ⟨N, hN, hYv, -⟩ := lowersFlag_iff.mp h
  suffices ∀ k : ℕ, ∀ i (j : Fin (d + 1)), j.val < k → (Y ^ k * v) i j = 0 from
    Matrix.ext fun i j ↦ this (d + 1) i j j.isLt
  intro k; induction k with
  | zero => intro _ _ hj; omega
  | succ k ih =>
    intro i j hj; rw [pow_succ, Matrix.mul_assoc, hYv, ← Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun a _ ↦ if haj : j.val ≤ a.val then by simp [hN a j haj] else by
      have h0 := ih i a.castSucc (by simp only [Fin.val_castSucc]; omega)
      simp only [Matrix.mul_apply] at h0 ⊢; simp [h0]

/-- If `Y` lowers the flag with sum `σ`, then the shifted partial geometric sum
`∑ k ∈ range (m + 2), Y ^ k - 1` also lowers the flag with sum `σ`. -/
theorem LowersFlag.geom_sum_sub_one {Y : Matrix n n K} {σ : K} (h : LowersFlag v Y σ) (m : ℕ) :
    LowersFlag v (∑ k ∈ range (m + 2), Y ^ k - 1) σ := by
  induction m with
  | zero => simpa [sum_range_succ] using h
  | succ m ih =>
    rw [sum_range_succ, add_sub_right_comm]
    simpa using ih.add (h.pow (by omega))

/-- For `g : GL n K`, if `g - 1` lowers the flag with sum `σ`, then `g⁻¹ - 1` has sum `-σ`. -/
theorem LowersFlag.inv_sub_one {g : GL n K} {σ : K}
    (hg : LowersFlag v ((g : Matrix n n K) - 1) σ) :
    LowersFlag v ((g⁻¹ : GL n K) - 1) (-σ) := by
  set Y : Matrix n n K := (g : Matrix n n K) - 1
  set S : Matrix n n K := ∑ k ∈ range (d + 1), (-Y) ^ k
  have hgeom : (g : Matrix n n K) * S * v = v := by
    have hmul : (g : Matrix n n K) * S = 1 - (-Y) ^ (d + 1) := by
      simpa [Y, S, sub_neg_eq_add] using mul_neg_geom_sum (-Y) (d + 1)
    rw [hmul, Matrix.sub_mul, Matrix.one_mul, hg.neg.pow_mul_eq_zero, sub_zero]
  have hS : ((g⁻¹ : GL n K) : Matrix n n K) * v = S * v := by
    conv_lhs => rw [← hgeom, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp
  have hT : LowersFlag v (S - 1) (-σ) := by
    rcases d with _ | d'
    · obtain ⟨_, _, _, rfl⟩ := lowersFlag_iff.mp hg; simpa [S] using LowersFlag.zero (v := v)
    · exact hg.neg.geom_sum_sub_one d'
  obtain ⟨N, hN, hSv, hσ⟩ := lowersFlag_iff.mp hT
  exact lowersFlag_iff.mpr ⟨N, hN, by rw [Matrix.sub_mul, hS, ← Matrix.sub_mul, hSv], hσ⟩

/-- The **flag-lowering subgroup** of `v` in `GL n K`: the invertible matrices `g` such that
`g - 1` lowers the flag of `v`. -/
def flagLoweringSubgroup (v : Matrix n (Fin (d + 1)) K) : Subgroup (GL n K) where
  carrier := {g | ∃ σ, LowersFlag v ((g : Matrix n n K) - 1) σ}
  one_mem' := ⟨0, by simpa using LowersFlag.zero⟩
  mul_mem' := fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ ↦ ⟨σ₁ + σ₂, h₁.mul_sub_one h₂⟩
  inv_mem' := fun ⟨σ, h⟩ ↦ ⟨-σ, h.inv_sub_one⟩

/-- Membership in `flagLoweringSubgroup v`. -/
@[simp] theorem mem_flagLoweringSubgroup_iff {g : GL n K} :
    g ∈ flagLoweringSubgroup v ↔ ∃ σ, LowersFlag v ((g : Matrix n n K) - 1) σ :=
  Iff.rfl

/-- The **position group** of `v` in `unitaryGroupOf J`: the subgroup of `J`-unitary matrices `g`
such that `g - 1` lowers the flag of `v`, i.e. `flagLoweringSubgroup v` restricted to
`unitaryGroupOf J`. -/
def positionGroup [StarRing K] (J : Matrix n n K) (v : Matrix n (Fin (d + 1)) K) :
    Subgroup (unitaryGroupOf J) :=
  (flagLoweringSubgroup v).subgroupOf (unitaryGroupOf J)

/-- Membership in `positionGroup J v`. -/
@[simp] theorem mem_positionGroup_iff [StarRing K] {J : Matrix n n K} {g : unitaryGroupOf J} :
    g ∈ positionGroup J v ↔ ∃ σ, LowersFlag v (((g : GL n K) : Matrix n n K) - 1) σ := by
  rw [positionGroup, Subgroup.mem_subgroupOf, mem_flagLoweringSubgroup_iff]

/-- When `w ∈ U(fromBlocks J 0 0 D)` has second column block `v`, the difference
`w * fromBlocksInl J D g * w⁻¹ - 1` lowers the flag `v` with sum `0`. -/
theorem lowersFlag_conj_fromBlocksInl_sub_one [StarRing K] {J : Matrix n n K}
    {D : Matrix (Fin (d + 1)) (Fin (d + 1)) K} {v : Matrix (n ⊕ Fin (d + 1)) (Fin (d + 1)) K}
    {w : unitaryGroupOf (fromBlocks J 0 0 D)}
    (hw : ((w : GL (n ⊕ Fin (d + 1)) K) :
      Matrix (n ⊕ Fin (d + 1)) (n ⊕ Fin (d + 1)) K).toCols₂ = v)
    (g : unitaryGroupOf J) :
    LowersFlag v
      ((((w * unitaryGroupOf.fromBlocksInl J D g * w⁻¹ :
          unitaryGroupOf (fromBlocks J 0 0 D)) :
            GL (n ⊕ Fin (d + 1)) K) : Matrix (n ⊕ Fin (d + 1)) (n ⊕ Fin (d + 1)) K) - 1) 0 :=
  lowersFlag_iff.mpr ⟨0, fun _ _ _ ↦ rfl, by
    rw [Matrix.mul_zero, ← hw]; exact unitaryGroupOf.conj_fromBlocksInl_sub_one_mul_toCols₂ w g,
    by simp⟩

/-- When `w ∈ U(fromBlocks J 0 0 D)` has first column block `i₀`, the difference
`w * fromBlocksInl J D g * w⁻¹ - 1` induces `g - 1` on the image of `i₀`. -/
theorem inducesModFlag_conj_fromBlocksInl_sub_one [StarRing K] {J : Matrix n n K}
    {D : Matrix (Fin (d + 1)) (Fin (d + 1)) K} {v : Matrix (n ⊕ Fin (d + 1)) (Fin (d + 1)) K}
    {i₀ : Matrix (n ⊕ Fin (d + 1)) n K} {w : unitaryGroupOf (fromBlocks J 0 0 D)}
    (hw : ((w : GL (n ⊕ Fin (d + 1)) K) :
      Matrix (n ⊕ Fin (d + 1)) (n ⊕ Fin (d + 1)) K).toCols₁ = i₀)
    (g : unitaryGroupOf J) :
    InducesModFlag v i₀
      ((((w * unitaryGroupOf.fromBlocksInl J D g * w⁻¹ :
          unitaryGroupOf (fromBlocks J 0 0 D)) :
            GL (n ⊕ Fin (d + 1)) K) : Matrix (n ⊕ Fin (d + 1)) (n ⊕ Fin (d + 1)) K) - 1)
      (((g : GL n K) : Matrix n n K) - 1) :=
  inducesModFlag_iff.mpr ⟨0, by
    rw [Matrix.mul_zero, add_zero, ← hw]
    exact unitaryGroupOf.conj_fromBlocksInl_sub_one_mul_toCols₁ w g⟩

end TauCeti
