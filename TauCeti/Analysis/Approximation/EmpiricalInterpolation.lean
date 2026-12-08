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
import TauCeti.LinearAlgebra.Span.NatIndexed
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

The greedy algorithm builds such data from a compact set `G` of snapshots: at step `m` it picks
the snapshot `ξₘ` worst approximated by the interpolant with `m` terms, a point `tₘ` where its
residual `ξₘ - I_m ξₘ` has largest modulus, and the residual normalized at `tₘ` as `ρₘ`. The
data with `M` terms depend only on the first `M` functions and points, which is what lets the
construction proceed one index at a time.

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
* `TauCeti.exists_eim_greedy`: the greedy construction produces interpolation data with `M`
  terms from a compact set whose span has dimension at least `M`, and the spans of the first
  snapshots and of the first functions `ρⱼ` agree.

The cardinal property and the interpolation statements hold whenever `B_M` is invertible
(`eimCardinal_apply_of_isUnit`, `eimInterp_apply_of_isUnit`, `eimInterp_eq_self_of_isUnit`).

## References

* A. Quarteroni, A. Manzoni and F. Negri, *Reduced Basis Methods for Partial Differential
  Equations*, Springer, 2016, Section 10.2: (10.5)–(10.9), Theorem 10.1, Proposition 10.1,
  and Exercises 3–4 of Chapter 10.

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

/-- The interpolant is continuous in the interpolated function. -/
@[fun_prop]
theorem continuous_eimInterp : Continuous (eimInterp ρ t M) := by
  rw [funext (eimInterp_def ρ t M)]
  fun_prop

/-- A function lies in `X_M` exactly when it is a linear combination of the first `M`
functions `ρⱼ`. -/
theorem mem_eimSpace_iff {g : C(X, ℝ)} :
    g ∈ eimSpace ρ M ↔ ∃ c : Fin M → ℝ, ∑ j, c j • ρ j = g := by
  rw [eimSpace_def, ← Fin.range_val, ← Set.range_comp',
    Submodule.mem_span_range_iff_exists_fun]

/-- The functions `ρⱼ`, `j < M`, lie in `X_M`. -/
theorem apply_mem_eimSpace {j : ℕ} (hj : j < M) : ρ j ∈ eimSpace ρ M :=
  Submodule.subset_span ⟨j, Set.mem_Iio.2 hj, rfl⟩

/-- `X_0` is the zero subspace. -/
@[simp]
theorem eimSpace_zero (ρ : ℕ → C(X, ℝ)) : eimSpace ρ 0 = ⊥ := by
  simp [eimSpace_def]

/-- `X_(M+1)` is spanned by `X_M` and `ρ_M`. -/
theorem eimSpace_succ (ρ : ℕ → C(X, ℝ)) (M : ℕ) :
    eimSpace ρ (M + 1) = eimSpace ρ M ⊔ ℝ ∙ ρ M := by
  rw [eimSpace_def, eimSpace_def, Submodule.span_image_Iio_succ]

/-- `X_M` has rank at most `M`. -/
theorem rank_eimSpace_le (ρ : ℕ → C(X, ℝ)) (M : ℕ) : Module.rank ℝ (eimSpace ρ M) ≤ M := by
  rw [eimSpace_def]
  exact Submodule.rank_span_image_Iio_le ρ M

/-- The interpolation matrix with `M` terms depends only on the first `M` functions and
points. -/
theorem eimMatrix_congr {ρ' : ℕ → C(X, ℝ)} {t' : ℕ → X} (hρ : ∀ j < M, ρ j = ρ' j)
    (ht : ∀ i < M, t i = t' i) : eimMatrix ρ t M = eimMatrix ρ' t' M := by
  ext i j
  simp [hρ j j.isLt, ht i i.isLt]

/-- The cardinal functions with `M` terms depend only on the first `M` functions and points. -/
theorem eimCardinal_congr {ρ' : ℕ → C(X, ℝ)} {t' : ℕ → X} (hρ : ∀ j < M, ρ j = ρ' j)
    (ht : ∀ i < M, t i = t' i) : eimCardinal ρ t M = eimCardinal ρ' t' M := by
  ext1 i
  simp [eimCardinal_def, eimMatrix_congr hρ ht, hρ]

/-- The interpolant with `M` terms depends only on the first `M` functions and points. -/
theorem eimInterp_congr {ρ' : ℕ → C(X, ℝ)} {t' : ℕ → X} (hρ : ∀ j < M, ρ j = ρ' j)
    (ht : ∀ i < M, t i = t' i) : eimInterp ρ t M = eimInterp ρ' t' M := by
  ext1 g
  simp [eimInterp_def, eimCardinal_congr hρ ht, ht]

/-- `X_M` depends only on the first `M` functions. -/
theorem eimSpace_congr {ρ' : ℕ → C(X, ℝ)} (hρ : ∀ j < M, ρ j = ρ' j) :
    eimSpace ρ M = eimSpace ρ' M := by
  rw [eimSpace_def, eimSpace_def, Set.image_congr fun j hj ↦ hρ j hj]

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
private theorem eimInterp_apply_self_of_isUnit (hB : IsUnit (eimMatrix ρ t M).det) (j : Fin M) :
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

/-- Adjoining a nonzero multiple of the residual `g - I_M g` to `X_M` gives the same space as
adjoining `g`. -/
private theorem eimSpace_sup_smul_residual {c : ℝ} (hc : c ≠ 0) (g : C(X, ℝ)) :
    eimSpace ρ M ⊔ ℝ ∙ (c • (g - eimInterp ρ t M g)) = eimSpace ρ M ⊔ ℝ ∙ g := by
  rw [Submodule.span_singleton_smul_eq hc.isUnit]
  have hI : eimInterp ρ t M g ∈ eimSpace ρ M := eimInterp_mem_eimSpace g
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    rw [Submodule.span_singleton_le_iff_mem]
  · exact sub_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self g))
      (Submodule.mem_sup_left hI)
  · simpa using add_mem
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (g - eimInterp ρ t M g)))
      (Submodule.mem_sup_left hI)

variable [CompactSpace X]

/-- Interpolation data with `M` terms depend only on the first `M` functions and points. -/
theorem isEIMData_congr {ρ' : ℕ → C(X, ℝ)} {t' : ℕ → X} (hρ : ∀ j < M, ρ j = ρ' j)
    (ht : ∀ i < M, t i = t' i) : IsEIMData ρ t M ↔ IsEIMData ρ' t' M := by
  simp only [isEIMData_iff]
  refine forall₂_congr fun i hi ↦ ?_
  rw [hρ i hi, ht i hi]
  refine and_congr_right' (and_congr_right' (forall₂_congr fun j _ ↦ ?_))
  exact imp_congr_right fun hj ↦ by rw [hρ j hj]

/-- Every pair of families is interpolation data with no terms. -/
@[simp]
theorem isEIMData_zero : IsEIMData ρ t 0 :=
  isEIMData_iff.2 fun i hi ↦ absurd hi i.not_lt_zero

/-- Interpolation data with `M + 1` terms are interpolation data with `M` terms together with a
function `ρ_M` normalized at `t_M`, of norm at most `1`, and vanishing at `t₀, …, t_(M−1)`. -/
theorem isEIMData_succ_iff :
    IsEIMData ρ t (M + 1) ↔
      IsEIMData ρ t M ∧ ρ M (t M) = 1 ∧ ‖ρ M‖ ≤ 1 ∧ ∀ i < M, ρ M (t i) = 0 := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, (h M M.lt_succ_self).1, (h M M.lt_succ_self).2.1,
    fun i hi ↦ (h i (by omega)).2.2 M hi M.lt_succ_self⟩, fun ⟨h, h₁, h₂, h₃⟩ i hi ↦ ?_⟩
  · obtain ⟨hi₁, hi₂, hi₃⟩ := h i (by omega)
    exact ⟨hi₁, hi₂, fun j hij hj ↦ hi₃ j hij (by omega)⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · obtain ⟨hi₁, hi₂, hi₃⟩ := h i hi
      refine ⟨hi₁, hi₂, fun j hij hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hi₃ j hij hj
      · exact h₃ i hi
    · exact ⟨h₁, h₂, fun j hij hj ↦ absurd hj (by omega)⟩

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
  ⟨h.eimInterp_apply g, eimInterp_mem_eimSpace g, fun hg ↦ h.eimInterp_eq_self hg⟩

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

section Greedy

open Function

/-- Interpolation data with `M` terms extend to `M + 1` terms by a point `x` where the residual
`r = ξ - I_M ξ` of a function `ξ` attains its sup norm, if `r x ≠ 0`, and by `r` normalized at
`x`. -/
private theorem IsEIMData.update_residual (h : IsEIMData ρ t M) {ξ : C(X, ℝ)} {x : X}
    (hx : ‖ξ - eimInterp ρ t M ξ‖ ≤ |(ξ - eimInterp ρ t M ξ) x|)
    (hne : (ξ - eimInterp ρ t M ξ) x ≠ 0) :
    IsEIMData (update ρ M (((ξ - eimInterp ρ t M ξ) x)⁻¹ • (ξ - eimInterp ρ t M ξ)))
      (update t M x) (M + 1) := by
  rw [isEIMData_succ_iff, isEIMData_congr (fun j hj ↦ update_of_ne hj.ne _ _)
    (fun j hj ↦ update_of_ne hj.ne _ _)]
  simp only [update_self]
  refine ⟨h, by simpa using inv_mul_cancel₀ hne, ?_, fun i hi ↦ ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_eq_abs]
    exact inv_mul_le_one_of_le₀ hx (abs_nonneg _)
  · rw [update_of_ne hi.ne]
    simp [h.eimInterp_apply ξ ⟨i, hi⟩]

/-- A step of the greedy construction: if the compact set `G` is not contained in `X_M`, some
`ξ ∈ G` has a residual `ξ - I_M ξ` of largest norm on `G`, and this residual is nonzero at a
point `x` where its modulus is largest. -/
private theorem exists_eim_greedy_step [Nonempty X] {G : Set C(X, ℝ)} (hG : IsCompact G)
    (hGM : ¬G ⊆ eimSpace ρ M) :
    ∃ ξ ∈ G, ∃ x : X, (∀ g ∈ G, ‖g - eimInterp ρ t M g‖ ≤ ‖ξ - eimInterp ρ t M ξ‖) ∧
      (∀ y, |(ξ - eimInterp ρ t M ξ) y| ≤ |(ξ - eimInterp ρ t M ξ) x|) ∧
      (ξ - eimInterp ρ t M ξ) x ≠ 0 := by
  obtain ⟨g₀, hg₀, hg₀M⟩ := Set.not_subset.1 hGM
  obtain ⟨ξ, hξ, hmax⟩ := hG.exists_isMaxOn ⟨g₀, hg₀⟩
    (continuous_id.sub continuous_eimInterp).norm.continuousOn
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (ξ - eimInterp ρ t M ξ).continuous.abs.continuousOn
  refine ⟨ξ, hξ, x, fun g hg ↦ hmax hg, fun y ↦ hx (Set.mem_univ y), fun hrx ↦ hg₀M ?_⟩
  -- The residual of `ξ` vanishes, hence so does that of `g₀`, which then lies in `X_M`.
  have hr : ‖ξ - eimInterp ρ t M ξ‖ ≤ 0 := (ContinuousMap.norm_le _ le_rfl).2 fun y ↦ by
    simpa [hrx] using hx (Set.mem_univ y)
  have hg₀' : g₀ - eimInterp ρ t M g₀ = 0 := norm_le_zero_iff.1 ((hmax hg₀).trans hr)
  have hI := eimInterp_mem_eimSpace (ρ := ρ) (t := t) (M := M) g₀
  rwa [← sub_eq_zero.1 hg₀'] at hI

/-- **Greedy empirical interpolation.** On a nonempty compact space, for a compact set `G` of
continuous functions whose span has dimension at least `M`, there are snapshots `ξₘ ∈ G`,
points `tₘ` and functions `ρₘ`, `m < M`, forming interpolation data, such that `ξₘ` has the
largest residual `ξₘ - I_m ξₘ` on `G` for the interpolant with `m` terms, `tₘ` is a point where
this residual has the largest modulus, `ρₘ` is the residual normalized at `tₘ`, and the spans of
`ξ₀, …, ξₘ` and of `ρ₀, …, ρₘ` agree. -/
theorem exists_eim_greedy [Nonempty X] {G : Set C(X, ℝ)} (hG : IsCompact G) {M : ℕ}
    (hM : (M : Cardinal) ≤ Module.rank ℝ (Submodule.span ℝ G)) :
    ∃ (ξ ρ : ℕ → C(X, ℝ)) (t : ℕ → X), IsEIMData ρ t M ∧
      ∀ m < M, ξ m ∈ G ∧
        (∀ g ∈ G, ‖g - eimInterp ρ t m g‖ ≤ ‖ξ m - eimInterp ρ t m (ξ m)‖) ∧
        (∀ x, |(ξ m - eimInterp ρ t m (ξ m)) x| ≤ |(ξ m - eimInterp ρ t m (ξ m)) (t m)|) ∧
        (ξ m - eimInterp ρ t m (ξ m)) (t m) ≠ 0 ∧
        ρ m = ((ξ m - eimInterp ρ t m (ξ m)) (t m))⁻¹ • (ξ m - eimInterp ρ t m (ξ m)) ∧
        eimSpace ρ (m + 1) = Submodule.span ℝ (ξ '' Set.Iio (m + 1)) := by
  induction M with
  | zero =>
    exact ⟨0, 0, fun _ ↦ Classical.arbitrary X, isEIMData_zero, fun m hm ↦ absurd hm m.not_lt_zero⟩
  | succ M ih =>
    obtain ⟨ξ, ρ, t, hd, hξ⟩ := ih ((Nat.cast_le.2 M.le_succ).trans hM)
    -- The first `M` snapshots span `X_M`, of rank at most `M`, so `G` is not contained in it.
    have hspan : eimSpace ρ M = eimSpace ξ M := by
      cases M with
      | zero => rw [eimSpace_zero, eimSpace_zero]
      | succ M => exact (hξ M M.lt_succ_self).2.2.2.2.2
    have hGM : ¬G ⊆ eimSpace ρ M := fun hsub ↦ by
      have := hM.trans ((Submodule.rank_mono (Submodule.span_le.2 hsub)).trans
        (rank_eimSpace_le ρ M))
      norm_cast at this
      omega
    obtain ⟨ξM, hξM, x, hmax, hx, hne⟩ := exists_eim_greedy_step (t := t) hG hGM
    -- Extend the data at index `M` by `ξ_M`, `x` and the normalized residual of `ξ_M`.
    set r := ξM - eimInterp ρ t M ξM
    have hξ' : ∀ j < M, update ξ M ξM j = ξ j := fun j hj ↦ update_of_ne hj.ne _ _
    have hρ' : ∀ j < M, update ρ M ((r x)⁻¹ • r) j = ρ j := fun j hj ↦ update_of_ne hj.ne _ _
    have ht' : ∀ j < M, update t M x j = t j := fun j hj ↦ update_of_ne hj.ne _ _
    refine ⟨update ξ M ξM, update ρ M ((r x)⁻¹ • r), update t M x,
      hd.update_residual ((ContinuousMap.norm_le _ (abs_nonneg _)).2 hx) hne, fun m hm ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · -- Below `M` nothing changes.
      rw [hξ' m hm, hρ' m hm, ht' m hm, eimInterp_congr (fun j hj ↦ hρ' j (by omega))
        (fun j hj ↦ ht' j (by omega)), ← eimSpace_def, eimSpace_congr fun j hj ↦ hρ' j (by omega),
        eimSpace_congr fun j hj ↦ hξ' j (by omega)]
      exact hξ m hm
    · rw [eimInterp_congr hρ' ht']
      simp only [update_self]
      refine ⟨hξM, hmax, hx, hne, rfl, ?_⟩
      rw [← eimSpace_def, eimSpace_succ, eimSpace_succ, eimSpace_congr hρ', eimSpace_congr hξ',
        update_self, update_self, eimSpace_sup_smul_residual (inv_ne_zero hne), hspan]

end Greedy

end TauCeti
