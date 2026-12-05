/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Algebra.Field.GeomSum
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Empirical interpolation

Empirical interpolation approximates a continuous function `g` on a compact space `X` from its
values at points `t₀, …, t_(M−1)` by an element of the span `X_M` of functions
`ρ₀, …, ρ_(M−1)`. The data are normalized as produced by the greedy algorithm: `ρᵢ(tᵢ) = 1`,
`‖ρᵢ‖ ≤ 1` and `ρⱼ(tᵢ) = 0` for `i < j`, so the interpolation matrix `B_M = (ρⱼ(tᵢ))` is lower
triangular with unit diagonal. The cardinal functions are `ℓᵢ = ∑ⱼ (B_M⁻¹)ⱼᵢ ρⱼ`, the
interpolant is `I_M g = ∑ᵢ g(tᵢ) ℓᵢ`, and the Lebesgue constant `Λ_M` is the sup norm of
`∑ᵢ |ℓᵢ|`.

## Main definitions

* `TauCeti.IsEIMData ρ t M`: the normalization of the interpolation data.
* `TauCeti.eimMatrix`, `TauCeti.eimCardinal`, `TauCeti.eimInterp`, `TauCeti.eimSpace`,
  `TauCeti.lebesgueConst`: the interpolation matrix, the cardinal functions, the interpolant,
  the space `X_M` and the Lebesgue constant.

## Main results

* `TauCeti.eimMatrix_spec`: `B_M` is unit lower triangular with entries of modulus at most `1`.
* `TauCeti.eimCardinal_apply`: `ℓᵢ(t_k) = δᵢₖ`.
* `TauCeti.eimInterp_spec`: the interpolant matches `g` at the points, lies in `X_M` and
  reproduces `X_M`.
* `TauCeti.lebesgueConst_le`: `Λ_M ≤ 2^M − 1` and `‖I_M g‖ ≤ Λ_M ‖g‖`.
* `TauCeti.norm_sub_eimInterp_le`: the Lebesgue inequality
  `‖g − I_M g‖ ≤ (1 + Λ_M) dist(g, X_M)`.
* `Matrix.sum_abs_inv_apply_le_two_pow`: the columns of the inverse of a unit lower triangular
  matrix with entries of modulus at most `1` have `ℓ¹` norm at most `2^(M−1−i)`, from the
  forward substitution bound `Matrix.abs_inv_apply_le_add_sum` and the doubling bound
  `Fin.sum_abs_le_two_pow_of_abs_le`.

The cardinal property and the interpolation statements hold whenever `B_M` is invertible
(`eimCardinal_apply_of_isUnit`, `eimInterp_spec_of_isUnit`).

## References

* A. Quarteroni, A. Manzoni and F. Negri, *Reduced Basis Methods for Partial Differential
  Equations*, Springer, 2016, Section 10.2: (10.9), Theorem 10.1, Proposition 10.1, and
  Exercises 3–4 of Chapter 10.
-/

public section

noncomputable section

open Finset Metric

/-- **Doubling bound for partial sums.** If `|c n| ≤ δₙᵢ + ∑_{k < n} |c k|` for every `n`, then
`∑ₖ |c k| ≤ 2^(M−1−i)`. -/
theorem Fin.sum_abs_le_two_pow_of_abs_le {M : ℕ} {c : Fin M → ℝ} (i : Fin M)
    (hc : ∀ n : Fin M, |c n| ≤ (if n = i then 1 else 0) +
      ∑ k ∈ univ.filter (fun k : Fin M ↦ (k : ℕ) < n), |c k|) :
    ∑ k, |c k| ≤ 2 ^ (M - 1 - (i : ℕ)) := by
  let T (m : ℕ) : ℝ := ∑ k ∈ univ.filter (fun k : Fin M ↦ (k : ℕ) < m), |c k|
  have hT : ∀ m ≤ M, T m ≤ if m ≤ (i : ℕ) then 0 else 2 ^ (m - 1 - (i : ℕ)) := by
    intro m
    induction m with
    | zero => intro _; simp [T]
    | succ m ih =>
      intro hm
      let n : Fin M := ⟨m, hm⟩
      have hsplit : T (m + 1) = T m + |c n| := by
        have hs : univ.filter (fun k : Fin M ↦ (k : ℕ) < m + 1) =
            insert n (univ.filter fun k : Fin M ↦ (k : ℕ) < m) := by
          ext k
          simp only [mem_filter, mem_univ, true_and, mem_insert, n, Fin.ext_iff]
          omega
        simp only [T]
        rw [hs, sum_insert (by simp [n]), add_comm]
      have hn : |c n| ≤ (if n = i then 1 else 0) + T m := hc n
      have ih' := ih (by omega)
      rw [hsplit]
      rcases lt_trichotomy m i with hmi | hmi | hmi
      · have hni : n ≠ i := fun h ↦ (ne_of_lt hmi) (congrArg Fin.val h)
        have hn' : |c n| ≤ T m := by simpa [hni] using hn
        have ih'' : T m ≤ 0 := by simpa [hmi.le] using ih'
        simp only [show m + 1 ≤ (i : ℕ) from hmi, ↓reduceIte]
        linarith
      · have hni : n = i := Fin.ext hmi
        have hn' : |c n| ≤ 1 + T m := by simpa [hni] using hn
        have ih'' : T m ≤ 0 := by simpa [hmi.le] using ih'
        simp only [show ¬m + 1 ≤ (i : ℕ) by omega, ↓reduceIte,
          show m + 1 - 1 - (i : ℕ) = 0 by omega, pow_zero]
        linarith
      · have hni : n ≠ i := fun h ↦ (ne_of_gt hmi) (congrArg Fin.val h)
        have hn' : |c n| ≤ T m := by simpa [hni] using hn
        have ih'' : T m ≤ 2 ^ (m - 1 - (i : ℕ)) := by
          simpa [show ¬m ≤ (i : ℕ) by omega] using ih'
        simp only [show ¬m + 1 ≤ (i : ℕ) by omega, ↓reduceIte,
          show m + 1 - 1 - (i : ℕ) = (m - 1 - (i : ℕ)) + 1 by omega, pow_succ]
        linarith
  have hM := hT M le_rfl
  have hMi : ¬M ≤ (i : ℕ) := by omega
  simp only [hMi, ↓reduceIte] at hM
  calc ∑ k, |c k| = T M := by
        simp only [T]
        rw [filter_true_of_mem fun k _ ↦ k.isLt]
    _ ≤ _ := hM

namespace Matrix

/-- **Forward substitution bound.** If `B` is lower triangular with unit diagonal and entries of
modulus at most `1`, then `|(B⁻¹)ₙᵢ| ≤ δₙᵢ + ∑_{k < n} |(B⁻¹)ₖᵢ|`. -/
theorem abs_inv_apply_le_add_sum {M : ℕ} {B : Matrix (Fin M) (Fin M) ℝ}
    (hlow : ∀ i j, i < j → B i j = 0) (hdiag : ∀ i, B i i = 1) (hle : ∀ i j, |B i j| ≤ 1)
    (n i : Fin M) : |B⁻¹ n i| ≤ (if n = i then 1 else 0) +
      ∑ k ∈ univ.filter (fun k : Fin M ↦ (k : ℕ) < n), |B⁻¹ k i| := by
  have hB : IsUnit B.det := by
    rw [det_of_isLowerTriangular B fun j k hjk ↦ hlow j k hjk]
    simp [hdiag]
  have hzero : ∀ k ∈ univ.filter (fun k : Fin M ↦ ¬(k : ℕ) < n), k ≠ n →
      B n k * B⁻¹ k i = 0 := fun k hk hkn ↦ by
    have hlt : n < k := lt_of_le_of_ne (not_lt.1 (mem_filter.1 hk).2) (Ne.symm hkn)
    rw [hlow n k hlt, zero_mul]
  have h := congrFun (congrFun (mul_nonsing_inv B hB) n) i
  rw [Matrix.mul_apply, Matrix.one_apply,
    ← sum_filter_add_sum_filter_not univ (fun k : Fin M ↦ (k : ℕ) < n),
    sum_eq_single_of_mem n (by simp) hzero, hdiag, one_mul] at h
  have hc : B⁻¹ n i = (if n = i then 1 else 0) -
      ∑ k ∈ univ.filter (fun k : Fin M ↦ (k : ℕ) < n), B n k * B⁻¹ k i := by linarith
  calc |B⁻¹ n i| ≤ |(if n = i then (1 : ℝ) else 0)| +
        |∑ k ∈ univ.filter (fun k : Fin M ↦ (k : ℕ) < n), B n k * B⁻¹ k i| := by
        rw [hc]
        exact abs_sub _ _
    _ ≤ _ := by
        refine add_le_add (by split_ifs <;> simp) ((abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun k _ ↦ ?_))
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hle n k)

/-- **Columns of the inverse of a unit lower triangular matrix.** If `B` is lower triangular
with unit diagonal and entries of modulus at most `1`, then the `i`-th column of `B⁻¹` has
`ℓ¹` norm at most `2^(M−1−i)`. -/
theorem sum_abs_inv_apply_le_two_pow {M : ℕ} {B : Matrix (Fin M) (Fin M) ℝ}
    (hlow : ∀ i j, i < j → B i j = 0) (hdiag : ∀ i, B i i = 1) (hle : ∀ i j, |B i j| ≤ 1)
    (i : Fin M) : ∑ j, |B⁻¹ j i| ≤ 2 ^ (M - 1 - (i : ℕ)) :=
  Fin.sum_abs_le_two_pow_of_abs_le i fun n ↦ abs_inv_apply_le_add_sum hlow hdiag hle n i

end Matrix

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

section Definitions

variable [CompactSpace X]

/-- The data of empirical interpolation with `M` terms: `ρᵢ(tᵢ) = 1`, `‖ρᵢ‖ ≤ 1`, and
`ρⱼ(tᵢ) = 0` for `i < j < M`. -/
def IsEIMData (ρ : ℕ → C(X, ℝ)) (t : ℕ → X) (M : ℕ) : Prop :=
  ∀ i < M, ρ i (t i) = 1 ∧ ‖ρ i‖ ≤ 1 ∧ ∀ j, i < j → j < M → ρ j (t i) = 0

/-- Unfolding lemma for `IsEIMData`. -/
theorem isEIMData_iff {ρ : ℕ → C(X, ℝ)} {t : ℕ → X} {M : ℕ} :
    IsEIMData ρ t M ↔
      ∀ i < M, ρ i (t i) = 1 ∧ ‖ρ i‖ ≤ 1 ∧ ∀ j, i < j → j < M → ρ j (t i) = 0 :=
  Iff.rfl

end Definitions

/-- The interpolation matrix `B_M = (ρⱼ(tᵢ))`. -/
def eimMatrix (ρ : ℕ → C(X, ℝ)) (t : ℕ → X) (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ ρ j (t i)

/-- The entries of the interpolation matrix. -/
@[simp]
theorem eimMatrix_apply (ρ : ℕ → C(X, ℝ)) (t : ℕ → X) (M : ℕ) (i j : Fin M) :
    eimMatrix ρ t M i j = ρ j (t i) :=
  (rfl)

/-- The cardinal functions `ℓᵢ = ∑ⱼ (B_M⁻¹)ⱼᵢ ρⱼ`. -/
def eimCardinal (ρ : ℕ → C(X, ℝ)) (t : ℕ → X) (M : ℕ) (i : Fin M) : C(X, ℝ) :=
  ∑ j : Fin M, (eimMatrix ρ t M)⁻¹ j i • ρ j

/-- Unfolding lemma for `eimCardinal`. -/
theorem eimCardinal_def (ρ : ℕ → C(X, ℝ)) (t : ℕ → X) (M : ℕ) (i : Fin M) :
    eimCardinal ρ t M i = ∑ j : Fin M, (eimMatrix ρ t M)⁻¹ j i • ρ j :=
  (rfl)

/-- The empirical interpolant `I_M g = ∑ᵢ g(tᵢ) ℓᵢ`. -/
def eimInterp (ρ : ℕ → C(X, ℝ)) (t : ℕ → X) (M : ℕ) (g : C(X, ℝ)) : C(X, ℝ) :=
  ∑ i : Fin M, g (t i) • eimCardinal ρ t M i

/-- Unfolding lemma for `eimInterp`. -/
theorem eimInterp_def (ρ : ℕ → C(X, ℝ)) (t : ℕ → X) (M : ℕ) (g : C(X, ℝ)) :
    eimInterp ρ t M g = ∑ i : Fin M, g (t i) • eimCardinal ρ t M i :=
  (rfl)

/-- The space `X_M = span {ρ₀, …, ρ_(M−1)}`. -/
def eimSpace (ρ : ℕ → C(X, ℝ)) (M : ℕ) : Submodule ℝ C(X, ℝ) :=
  Submodule.span ℝ (ρ '' Set.Iio M)

/-- Unfolding lemma for `eimSpace`. -/
theorem eimSpace_def (ρ : ℕ → C(X, ℝ)) (M : ℕ) :
    eimSpace ρ M = Submodule.span ℝ (ρ '' Set.Iio M) :=
  (rfl)

/-- The Lebesgue constant `Λ_M = sup_x ∑ᵢ |ℓᵢ(x)|`, the sup norm of the Lebesgue
function. -/
def lebesgueConst [CompactSpace X] (ρ : ℕ → C(X, ℝ)) (t : ℕ → X) (M : ℕ) : ℝ :=
  ‖∑ i : Fin M, |eimCardinal ρ t M i|‖

/-- Unfolding lemma for `lebesgueConst`. -/
theorem lebesgueConst_def [CompactSpace X] (ρ : ℕ → C(X, ℝ)) (t : ℕ → X) (M : ℕ) :
    lebesgueConst ρ t M = ‖∑ i : Fin M, |eimCardinal ρ t M i|‖ :=
  (rfl)

variable {ρ : ℕ → C(X, ℝ)} {t : ℕ → X} {M : ℕ}

/-- The interpolant is additive in the interpolated function. -/
@[simp]
theorem eimInterp_add (g h : C(X, ℝ)) :
    eimInterp ρ t M (g + h) = eimInterp ρ t M g + eimInterp ρ t M h := by
  simp [eimInterp_def, add_smul, sum_add_distrib]

/-- The interpolant is homogeneous in the interpolated function. -/
@[simp]
theorem eimInterp_smul (c : ℝ) (g : C(X, ℝ)) :
    eimInterp ρ t M (c • g) = c • eimInterp ρ t M g := by
  simp [eimInterp_def, smul_sum, smul_smul]

/-- The interpolant of `0` is `0`. -/
@[simp]
theorem eimInterp_zero : eimInterp ρ t M 0 = 0 := by
  simp [eimInterp_def]

/-- The interpolant commutes with differences. -/
@[simp]
theorem eimInterp_sub (g h : C(X, ℝ)) :
    eimInterp ρ t M (g - h) = eimInterp ρ t M g - eimInterp ρ t M h := by
  simp [eimInterp_def, sub_smul, sum_sub_distrib]

/-- The cardinal functions lie in `X_M`. -/
theorem eimCardinal_mem_eimSpace (i : Fin M) : eimCardinal ρ t M i ∈ eimSpace ρ M :=
  Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Set.mem_Iio.2 j.isLt, rfl⟩)

/-- The interpolant lies in `X_M`. -/
theorem eimInterp_mem_eimSpace (g : C(X, ℝ)) : eimInterp ρ t M g ∈ eimSpace ρ M :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (eimCardinal_mem_eimSpace i)

/-- **Cardinal functions for an invertible interpolation matrix**: `ℓᵢ(t_k) = δᵢₖ`. -/
theorem eimCardinal_apply_of_isUnit (hB : IsUnit (eimMatrix ρ t M).det) (i k : Fin M) :
    eimCardinal ρ t M i (t k) = if k = i then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv _ hB) k) i
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h, eimCardinal_def]
  simp [mul_comm]

/-- For an invertible interpolation matrix, the interpolant reproduces each `ρⱼ`, `j < M`. -/
theorem eimInterp_apply_self_of_isUnit (hB : IsUnit (eimMatrix ρ t M).det) (j : Fin M) :
    eimInterp ρ t M (ρ j) = ρ j := by
  have h (l : Fin M) : ∑ i : Fin M, ρ j (t i) * (eimMatrix ρ t M)⁻¹ l i =
      if l = j then 1 else 0 := by
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ hB) l) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    simp [mul_comm]
  simp only [eimInterp_def, eimCardinal_def, smul_sum, smul_smul]
  rw [sum_comm]
  simp_rw [← sum_smul, h, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]

/-- **Interpolation for an invertible interpolation matrix.** The interpolant matches `g` at the
points, lies in `X_M`, and reproduces `X_M`. -/
theorem eimInterp_spec_of_isUnit (hB : IsUnit (eimMatrix ρ t M).det) (g : C(X, ℝ)) :
    (∀ k : Fin M, eimInterp ρ t M g (t k) = g (t k)) ∧ eimInterp ρ t M g ∈ eimSpace ρ M ∧
      (g ∈ eimSpace ρ M → eimInterp ρ t M g = g) := by
  refine ⟨fun k ↦ ?_, eimInterp_mem_eimSpace g, fun hg ↦ ?_⟩
  · simp [eimInterp_def, eimCardinal_apply_of_isUnit hB]
  · induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact eimInterp_apply_self_of_isUnit hB ⟨j, hj⟩
    | zero => exact eimInterp_zero
    | add x y _ _ hx hy => rw [eimInterp_add, hx, hy]
    | smul c x _ hx => rw [eimInterp_smul, hx]

variable [CompactSpace X]

/-- The interpolation matrix is unit lower triangular with entries of modulus at most `1`,
so its determinant is `1`. -/
theorem eimMatrix_spec (h : IsEIMData ρ t M) :
    (∀ i j : Fin M, i < j → eimMatrix ρ t M i j = 0) ∧ (∀ i : Fin M, eimMatrix ρ t M i i = 1) ∧
      (∀ i j : Fin M, |eimMatrix ρ t M i j| ≤ 1) ∧ (eimMatrix ρ t M).det = 1 := by
  have hlow : ∀ i j : Fin M, i < j → eimMatrix ρ t M i j = 0 := fun i j hij ↦
    (h i i.isLt).2.2 j hij j.isLt
  have hdiag : ∀ i : Fin M, eimMatrix ρ t M i i = 1 := fun i ↦ (h i i.isLt).1
  refine ⟨hlow, hdiag, fun i j ↦ ?_, ?_⟩
  · calc |eimMatrix ρ t M i j| = ‖ρ j (t i)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ρ j‖ := (ρ j).norm_coe_le_norm (t i)
      _ ≤ 1 := (h j j.isLt).2.1
  · rw [Matrix.det_of_isLowerTriangular _ fun i j hij ↦ hlow i j hij]
    exact prod_eq_one fun i _ ↦ hdiag i

/-- The interpolation matrix of empirical interpolation data is invertible. -/
theorem IsEIMData.isUnit_det (h : IsEIMData ρ t M) : IsUnit (eimMatrix ρ t M).det := by
  rw [(eimMatrix_spec h).2.2.2]
  exact isUnit_one

/-- The cardinal functions are dual to the points: `ℓᵢ(t_k) = δᵢₖ`. -/
theorem eimCardinal_apply (h : IsEIMData ρ t M) (i k : Fin M) :
    eimCardinal ρ t M i (t k) = if k = i then 1 else 0 :=
  eimCardinal_apply_of_isUnit h.isUnit_det i k

/-- The interpolant matches `g` at the points, lies in `X_M`, and reproduces `X_M`. -/
theorem eimInterp_spec (h : IsEIMData ρ t M) (g : C(X, ℝ)) :
    (∀ k : Fin M, eimInterp ρ t M g (t k) = g (t k)) ∧ eimInterp ρ t M g ∈ eimSpace ρ M ∧
      (g ∈ eimSpace ρ M → eimInterp ρ t M g = g) :=
  eimInterp_spec_of_isUnit h.isUnit_det g

/-- The Lebesgue constant is nonnegative. -/
theorem lebesgueConst_nonneg : 0 ≤ lebesgueConst ρ t M :=
  norm_nonneg _

/-- The interpolation operator is bounded by the Lebesgue constant: `‖I_M g‖ ≤ Λ_M ‖g‖`. -/
theorem norm_eimInterp_le (g : C(X, ℝ)) :
    ‖eimInterp ρ t M g‖ ≤ lebesgueConst ρ t M * ‖g‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg lebesgueConst_nonneg (norm_nonneg g))).2
    fun x ↦ ?_
  have hx : (∑ i : Fin M, |eimCardinal ρ t M i|) x ≤ lebesgueConst ρ t M :=
    (Real.le_norm_self _).trans (ContinuousMap.norm_coe_le_norm _ x)
  calc ‖eimInterp ρ t M g x‖ = |∑ i : Fin M, g (t i) * eimCardinal ρ t M i x| := by
        simp [eimInterp_def]
    _ ≤ ∑ i : Fin M, |g (t i)| * |eimCardinal ρ t M i x| := by
        simpa only [abs_mul] using
          abs_sum_le_sum_abs (fun i : Fin M ↦ g (t i) * eimCardinal ρ t M i x) univ
    _ ≤ ∑ i : Fin M, ‖g‖ * |eimCardinal ρ t M i x| := by
        gcongr with i
        exact (Real.norm_eq_abs _).symm.le.trans (g.norm_coe_le_norm (t i))
    _ = ‖g‖ * (∑ i : Fin M, |eimCardinal ρ t M i|) x := by
        simp [mul_sum]
    _ ≤ ‖g‖ * lebesgueConst ρ t M := by gcongr
    _ = lebesgueConst ρ t M * ‖g‖ := mul_comm _ _

/-- **The Lebesgue constant.** For empirical interpolation data, `Λ_M ≤ 2^M − 1`, and
`‖I_M g‖ ≤ Λ_M ‖g‖`. -/
theorem lebesgueConst_le (h : IsEIMData ρ t M) :
    lebesgueConst ρ t M ≤ 2 ^ M - 1 ∧
      ∀ g : C(X, ℝ), ‖eimInterp ρ t M g‖ ≤ lebesgueConst ρ t M * ‖g‖ := by
  refine ⟨?_, norm_eimInterp_le⟩
  obtain ⟨hlow, hdiag, hle, -⟩ := eimMatrix_spec h
  have hcol := Matrix.sum_abs_inv_apply_le_two_pow hlow hdiag hle
  have hgeom : ∑ i : Fin M, (2 : ℝ) ^ (M - 1 - (i : ℕ)) = 2 ^ M - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (2 : ℝ) ^ (M - 1 - i)) M,
      sum_range_reflect (fun i ↦ (2 : ℝ) ^ i) M, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    norm_num
  have h0 : (0 : ℝ) ≤ 2 ^ M - 1 := sub_nonneg.2 (one_le_pow₀ (by norm_num))
  refine (ContinuousMap.norm_le _ h0).2 fun x ↦ ?_
  have hi (i : Fin M) : |eimCardinal ρ t M i x| ≤ 2 ^ (M - 1 - (i : ℕ)) := by
    calc |eimCardinal ρ t M i x|
        = |∑ j : Fin M, (eimMatrix ρ t M)⁻¹ j i * ρ j x| := by simp [eimCardinal_def]
      _ ≤ ∑ j : Fin M, |(eimMatrix ρ t M)⁻¹ j i| * |ρ j x| := by
          simpa only [abs_mul] using
            abs_sum_le_sum_abs (fun j : Fin M ↦ (eimMatrix ρ t M)⁻¹ j i * ρ j x) univ
      _ ≤ ∑ j : Fin M, |(eimMatrix ρ t M)⁻¹ j i| := by
          gcongr with j
          refine mul_le_of_le_one_right (abs_nonneg _) ?_
          exact (Real.norm_eq_abs _).symm.le.trans
            (((ρ j).norm_coe_le_norm x).trans (h j j.isLt).2.1)
      _ ≤ _ := hcol i
  calc ‖(∑ i : Fin M, |eimCardinal ρ t M i|) x‖ = ∑ i : Fin M, |eimCardinal ρ t M i x| := by
        simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.abs_apply]
        exact abs_of_nonneg (sum_nonneg fun i _ ↦ abs_nonneg _)
    _ ≤ ∑ i : Fin M, (2 : ℝ) ^ (M - 1 - (i : ℕ)) := sum_le_sum fun i _ ↦ hi i
    _ = 2 ^ M - 1 := hgeom

/-- **The Lebesgue inequality** `‖g − I_M g‖ ≤ (1 + Λ_M) dist(g, X_M)`, for an invertible
interpolation matrix. -/
theorem norm_sub_eimInterp_le_of_isUnit (hB : IsUnit (eimMatrix ρ t M).det) (g : C(X, ℝ)) :
    ‖g - eimInterp ρ t M g‖ ≤
      (1 + lebesgueConst ρ t M) * infDist g (eimSpace ρ M : Set C(X, ℝ)) := by
  have h0 := lebesgueConst_nonneg (ρ := ρ) (t := t) (M := M)
  have hpos : 0 < 1 + lebesgueConst ρ t M := by linarith
  have key (f : C(X, ℝ)) (hf : f ∈ eimSpace ρ M) :
      ‖g - eimInterp ρ t M g‖ ≤ (1 + lebesgueConst ρ t M) * dist g f := by
    have hfix := (eimInterp_spec_of_isUnit hB f).2.2 hf
    rw [dist_eq_norm]
    calc ‖g - eimInterp ρ t M g‖ = ‖(g - f) - eimInterp ρ t M (g - f)‖ := by
          rw [eimInterp_sub, hfix, sub_sub_sub_cancel_right]
      _ ≤ ‖g - f‖ + lebesgueConst ρ t M * ‖g - f‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_eimInterp_le _
      _ = (1 + lebesgueConst ρ t M) * ‖g - f‖ := by ring
  have hne : (eimSpace ρ M : Set C(X, ℝ)).Nonempty := ⟨0, (eimSpace ρ M).zero_mem⟩
  have hdiv : ‖g - eimInterp ρ t M g‖ / (1 + lebesgueConst ρ t M) ≤
      infDist g (eimSpace ρ M : Set C(X, ℝ)) :=
    (le_infDist hne).2 fun f hf ↦ (div_le_iff₀' hpos).2 (key f hf)
  rwa [div_le_iff₀' hpos] at hdiv

/-- The Lebesgue inequality `‖g − I_M g‖ ≤ (1 + Λ_M) dist(g, X_M)`. -/
theorem norm_sub_eimInterp_le (h : IsEIMData ρ t M) (g : C(X, ℝ)) :
    ‖g - eimInterp ρ t M g‖ ≤
      (1 + lebesgueConst ρ t M) * infDist g (eimSpace ρ M : Set C(X, ℝ)) :=
  norm_sub_eimInterp_le_of_isUnit h.isUnit_det g

end TauCeti
