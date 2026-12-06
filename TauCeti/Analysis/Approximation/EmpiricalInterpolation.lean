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

import Mathlib.Algebra.Ring.GeomSum
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Topology.MetricSpace.HausdorffDistance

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

* `TauCeti.apply_mem_eimSpace`: `ρⱼ ∈ X_M` for `j < M`.
* `TauCeti.eimMatrix_spec`: `B_M` is unit lower triangular with entries of modulus at most `1`.
* `TauCeti.eimCardinal_apply`: `ℓᵢ(t_k) = δᵢₖ`.
* `TauCeti.IsEIMData.eimInterp_apply`, `TauCeti.IsEIMData.eimInterp_eq_self`: the interpolant
  matches `g` at the points and reproduces `X_M`.
* `TauCeti.eimInterp_spec`: the interpolant matches `g` at the points, lies in `X_M` and
  reproduces `X_M`.
* `TauCeti.lebesgueConst_le`: `Λ_M ≤ 2^M − 1` and `‖I_M g‖ ≤ Λ_M ‖g‖`.
* `TauCeti.norm_sub_eimInterp_le`: the Lebesgue inequality
  `‖g − I_M g‖ ≤ (1 + Λ_M) dist(g, X_M)`.

The cardinal property and the interpolation statements hold whenever `B_M` is invertible
(`eimCardinal_apply_of_isUnit`, `eimInterp_apply_of_isUnit`, `eimInterp_eq_self_of_isUnit`,
`eimInterp_spec_of_isUnit`).

## References

* A. Quarteroni, A. Manzoni and F. Negri, *Reduced Basis Methods for Partial Differential
  Equations*, Springer, 2016, Section 10.2: (10.9), Theorem 10.1, Proposition 10.1, and
  Exercises 3–4 of Chapter 10.

Interpolation, reproduction and the bound `2^M − 1` are also proved, by a recursive interpolant,
in `NASC.exists_empiricalInterpolator` (`NASC/ModelReduction.lean`) of
https://github.com/bjbraams/lean-NASC; the proofs here are independent.
-/

public section

noncomputable section

open Finset Metric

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

/-- A function lies in `X_M` exactly when it is a linear combination of the first `M`
functions `ρⱼ`. -/
theorem mem_eimSpace_iff {g : C(X, ℝ)} :
    g ∈ eimSpace ρ M ↔ ∃ c : Fin M → ℝ, ∑ j, c j • ρ j = g := by
  rw [eimSpace_def, ← Fin.range_val, ← Set.range_comp',
    Submodule.mem_span_range_iff_exists_fun]

/-- The functions `ρⱼ`, `j < M`, lie in `X_M`. -/
theorem apply_mem_eimSpace {j : ℕ} (hj : j < M) : ρ j ∈ eimSpace ρ M :=
  Submodule.subset_span ⟨j, Set.mem_Iio.2 hj, rfl⟩

/-- The cardinal functions lie in `X_M`. -/
theorem eimCardinal_mem_eimSpace (i : Fin M) : eimCardinal ρ t M i ∈ eimSpace ρ M :=
  Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (apply_mem_eimSpace j.isLt)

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
  simp [← sum_smul, h]

/-- For an invertible interpolation matrix, the interpolant matches `g` at the points. -/
theorem eimInterp_apply_of_isUnit (hB : IsUnit (eimMatrix ρ t M).det) (g : C(X, ℝ))
    (k : Fin M) : eimInterp ρ t M g (t k) = g (t k) := by
  simp [eimInterp_def, eimCardinal_apply_of_isUnit hB]

/-- For an invertible interpolation matrix, the interpolant reproduces `X_M`. -/
theorem eimInterp_eq_self_of_isUnit (hB : IsUnit (eimMatrix ρ t M).det) {g : C(X, ℝ)}
    (hg : g ∈ eimSpace ρ M) : eimInterp ρ t M g = g := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact eimInterp_apply_self_of_isUnit hB ⟨j, hj⟩
  | zero => exact eimInterp_zero
  | add x y _ _ hx hy => rw [eimInterp_add, hx, hy]
  | smul c x _ hx => rw [eimInterp_smul, hx]

/-- **Interpolation for an invertible interpolation matrix.** The interpolant matches `g` at the
points, lies in `X_M`, and reproduces `X_M`. -/
theorem eimInterp_spec_of_isUnit (hB : IsUnit (eimMatrix ρ t M).det) (g : C(X, ℝ)) :
    (∀ k : Fin M, eimInterp ρ t M g (t k) = g (t k)) ∧ eimInterp ρ t M g ∈ eimSpace ρ M ∧
      (g ∈ eimSpace ρ M → eimInterp ρ t M g = g) :=
  ⟨eimInterp_apply_of_isUnit hB g, eimInterp_mem_eimSpace g,
    fun hg ↦ eimInterp_eq_self_of_isUnit hB hg⟩

variable [CompactSpace X]

/-- The functions of empirical interpolation data are bounded by `1` in absolute value. -/
theorem IsEIMData.abs_apply_le_one (h : IsEIMData ρ t M) {j : ℕ} (hj : j < M) (x : X) :
    |ρ j x| ≤ 1 :=
  (Real.norm_eq_abs _).symm.le.trans (((ρ j).norm_coe_le_norm x).trans (h j hj).2.1)

/-- The interpolation matrix is unit lower triangular with entries of modulus at most `1`,
so its determinant is `1`. -/
theorem eimMatrix_spec (h : IsEIMData ρ t M) :
    (∀ i j : Fin M, i < j → eimMatrix ρ t M i j = 0) ∧ (∀ i : Fin M, eimMatrix ρ t M i i = 1) ∧
      (∀ i j : Fin M, |eimMatrix ρ t M i j| ≤ 1) ∧ (eimMatrix ρ t M).det = 1 := by
  have hlow : ∀ i j : Fin M, i < j → eimMatrix ρ t M i j = 0 := fun i j hij ↦
    (h i i.isLt).2.2 j hij j.isLt
  have hdiag : ∀ i : Fin M, eimMatrix ρ t M i i = 1 := fun i ↦ (h i i.isLt).1
  refine ⟨hlow, hdiag, fun i j ↦ ?_, ?_⟩
  · rw [eimMatrix_apply]
    exact h.abs_apply_le_one j.isLt (t i)
  · exact (Matrix.isLowerTriangular_iff.2 hlow).det_eq_one hdiag

/-- The interpolation matrix of empirical interpolation data is invertible. -/
theorem IsEIMData.isUnit_det (h : IsEIMData ρ t M) : IsUnit (eimMatrix ρ t M).det := by
  rw [(eimMatrix_spec h).2.2.2]
  exact isUnit_one

/-- The cardinal functions are dual to the points: `ℓᵢ(t_k) = δᵢₖ`. -/
theorem eimCardinal_apply (h : IsEIMData ρ t M) (i k : Fin M) :
    eimCardinal ρ t M i (t k) = if k = i then 1 else 0 :=
  eimCardinal_apply_of_isUnit h.isUnit_det i k

/-- For empirical interpolation data, the interpolant matches `g` at the points. -/
theorem IsEIMData.eimInterp_apply (h : IsEIMData ρ t M) (g : C(X, ℝ)) (k : Fin M) :
    eimInterp ρ t M g (t k) = g (t k) :=
  eimInterp_apply_of_isUnit h.isUnit_det g k

/-- For empirical interpolation data, the interpolant reproduces `X_M`. -/
theorem IsEIMData.eimInterp_eq_self (h : IsEIMData ρ t M) {g : C(X, ℝ)}
    (hg : g ∈ eimSpace ρ M) : eimInterp ρ t M g = g :=
  eimInterp_eq_self_of_isUnit h.isUnit_det hg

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
    ContinuousMap.apply_le_norm _ x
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

/-- Each cardinal function of empirical interpolation data is bounded pointwise by the
corresponding column bound for the inverse interpolation matrix. -/
theorem IsEIMData.abs_eimCardinal_apply_le (h : IsEIMData ρ t M) (i : Fin M) (x : X) :
    |eimCardinal ρ t M i x| ≤ 2 ^ (M - 1 - (i : ℕ)) := by
  obtain ⟨hlow, hdiag, hle, -⟩ := eimMatrix_spec h
  have hcol := Matrix.sum_abs_inv_apply_le_two_pow_of_isLowerTriangular
    (Matrix.isLowerTriangular_iff.2 hlow) hdiag fun i j _ ↦ hle i j
  calc |eimCardinal ρ t M i x|
      = |∑ j : Fin M, (eimMatrix ρ t M)⁻¹ j i * ρ j x| := by simp [eimCardinal_def]
    _ ≤ ∑ j : Fin M, |(eimMatrix ρ t M)⁻¹ j i| * |ρ j x| := by
        simpa only [abs_mul] using
          abs_sum_le_sum_abs (fun j : Fin M ↦ (eimMatrix ρ t M)⁻¹ j i * ρ j x) univ
    _ ≤ ∑ j : Fin M, |(eimMatrix ρ t M)⁻¹ j i| := by
        gcongr with j
        exact mul_le_of_le_one_right (abs_nonneg _) (h.abs_apply_le_one j.isLt x)
    _ ≤ _ := hcol i

/-- **The Lebesgue constant.** For empirical interpolation data, `Λ_M ≤ 2^M − 1`, and
`‖I_M g‖ ≤ Λ_M ‖g‖`. -/
theorem lebesgueConst_le (h : IsEIMData ρ t M) :
    lebesgueConst ρ t M ≤ 2 ^ M - 1 ∧
      ∀ g : C(X, ℝ), ‖eimInterp ρ t M g‖ ≤ lebesgueConst ρ t M * ‖g‖ := by
  refine ⟨?_, norm_eimInterp_le⟩
  have h0 : (0 : ℝ) ≤ 2 ^ M - 1 := sub_nonneg.2 (one_le_pow₀ (by norm_num))
  refine (ContinuousMap.norm_le _ h0).2 fun x ↦ ?_
  calc ‖(∑ i : Fin M, |eimCardinal ρ t M i|) x‖ = ∑ i : Fin M, |eimCardinal ρ t M i x| := by
        simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.abs_apply]
        exact abs_of_nonneg (sum_nonneg fun i _ ↦ abs_nonneg _)
    _ ≤ ∑ i : Fin M, (2 : ℝ) ^ (M - 1 - (i : ℕ)) :=
        sum_le_sum fun i _ ↦ h.abs_eimCardinal_apply_le i x
    _ = ∑ i ∈ range M, (2 : ℝ) ^ i := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ (2 : ℝ) ^ (M - 1 - i)), sum_range_reflect]
    _ = 2 ^ M - 1 := by
        convert geom_sum_mul (2 : ℝ) M using 1
        ring

/-- **The Lebesgue inequality** `‖g − I_M g‖ ≤ (1 + Λ_M) dist(g, X_M)`, for an invertible
interpolation matrix. -/
theorem norm_sub_eimInterp_le_of_isUnit (hB : IsUnit (eimMatrix ρ t M).det) (g : C(X, ℝ)) :
    ‖g - eimInterp ρ t M g‖ ≤
      (1 + lebesgueConst ρ t M) * infDist g (eimSpace ρ M : Set C(X, ℝ)) := by
  have key (f : C(X, ℝ)) (hf : f ∈ eimSpace ρ M) :
      ‖g - eimInterp ρ t M g‖ ≤ (1 + lebesgueConst ρ t M) * dist g f := by
    rw [dist_eq_norm]
    calc ‖g - eimInterp ρ t M g‖ = ‖(g - f) - eimInterp ρ t M (g - f)‖ := by
          rw [eimInterp_sub, eimInterp_eq_self_of_isUnit hB hf, sub_sub_sub_cancel_right]
      _ ≤ ‖g - f‖ + lebesgueConst ρ t M * ‖g - f‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_eimInterp_le _
      _ = (1 + lebesgueConst ρ t M) * ‖g - f‖ := by ring
  exact le_mul_infDist ⟨0, (eimSpace ρ M).zero_mem⟩ key

/-- The Lebesgue inequality `‖g − I_M g‖ ≤ (1 + Λ_M) dist(g, X_M)`. -/
theorem norm_sub_eimInterp_le (h : IsEIMData ρ t M) (g : C(X, ℝ)) :
    ‖g - eimInterp ρ t M g‖ ≤
      (1 + lebesgueConst ρ t M) * infDist g (eimSpace ρ M : Set C(X, ℝ)) :=
  norm_sub_eimInterp_le_of_isUnit h.isUnit_det g

end TauCeti
