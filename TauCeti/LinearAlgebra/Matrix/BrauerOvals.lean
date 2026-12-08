/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Ring.Real
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Brauer's ovals of Cassini

For a square matrix `A` indexed by a finite type `n` over a seminormed additive commutative group,
the *Brauer set* `A.brauerSet` is the union, over all pairs of distinct indices `i ≠ j`, of the
ovals of Cassini
`{z | ‖z - A i i‖ * ‖z - A j j‖ ≤ r i * r j}`,
where `r i = ∑ k ∈ Finset.univ.erase i, ‖A i k‖` is the deleted row sum of row `i`.

Each oval of Cassini is contained in the union of the corresponding two Geršgorin closed discs, so
`A.brauerSet` refines the Geršgorin union. Brauer's theorem states that when `n` has at least two
elements, every eigenvalue of a square matrix over a normed field lies in `A.brauerSet`.

## Main definitions

* `Matrix.brauerSet`: the union of Brauer's ovals of Cassini of a square matrix `A`.

## Main results

* `Matrix.brauerSet_mono`: monotonicity of `A.brauerSet` in the deleted row sums at fixed diagonal.
* `Matrix.brauerSet_subset_iUnion_closedBall`: `A.brauerSet` is contained in the union of the
  Geršgorin closed discs of `A`.
* `Matrix.isClosed_brauerSet`: `A.brauerSet` is closed.
* `Matrix.norm_sub_diag_mul_le_of_mulVec_eq_smul`: Geršgorin-type row-norm estimate for an
  eigenvector `A *ᵥ x = μ • x`.
* `Matrix.norm_sub_diag_mul_le_mul_of_mulVec_eq_smul`: the same estimate with the entries of `x`
  at the nonzero off-diagonal entries of the row bounded by `M`.
* `Matrix.spectrum_subset_brauerSet`: **Brauer's theorem** — for `[Nontrivial n]` over a normed
  field `K`, `spectrum K A ⊆ A.brauerSet`.

## References

* A. Brauer, *Limits for the characteristic roots of a matrix. II*, Duke Math. J. 14 (1947),
  21–26.
* R. S. Varga, *Geršgorin-type eigenvalue inclusion theorems and their sharpness*,
  Electron. Trans. Numer. Anal. 12 (2001), 113–133, (1.3)–(1.4).
-/

public section

open Finset

namespace Matrix

section SeminormedAddCommGroup

variable {n K : Type*} [Fintype n] [DecidableEq n] [SeminormedAddCommGroup K]

/-- The union of Brauer's ovals of Cassini of a square matrix `A`: the points `z` satisfying
`‖z - A i i‖ * ‖z - A j j‖ ≤ r i * r j` for some pair of distinct indices `i ≠ j`, where
`r i = ∑ k ∈ univ.erase i, ‖A i k‖` is the deleted row sum of row `i`. -/
def brauerSet (A : Matrix n n K) : Set K :=
  {z | ∃ i j, i ≠ j ∧ ‖z - A i i‖ * ‖z - A j j‖ ≤
    (∑ k ∈ univ.erase i, ‖A i k‖) * ∑ k ∈ univ.erase j, ‖A j k‖}

/-- A scalar belongs to `A.brauerSet` iff it lies in some oval of Cassini of `A`. -/
theorem mem_brauerSet {A : Matrix n n K} {z : K} :
    z ∈ A.brauerSet ↔ ∃ i j, i ≠ j ∧ ‖z - A i i‖ * ‖z - A j j‖ ≤
      (∑ k ∈ univ.erase i, ‖A i k‖) * ∑ k ∈ univ.erase j, ‖A j k‖ :=
  Iff.rfl

/-- Over a subsingleton index type there are no distinct index pairs, so `A.brauerSet` is empty. -/
@[simp]
theorem brauerSet_eq_empty_of_subsingleton [Subsingleton n] (A : Matrix n n K) :
    A.brauerSet = ∅ := by
  ext z
  simp [mem_brauerSet]

/-- When `n` has at least two elements, every diagonal entry of `A` lies in `A.brauerSet`. -/
theorem diag_mem_brauerSet [Nontrivial n] (A : Matrix n n K) (i : n) :
    A i i ∈ A.brauerSet := by
  obtain ⟨j, hj⟩ := exists_ne i
  refine ⟨i, j, hj.symm, ?_⟩
  simp only [sub_self, norm_zero, zero_mul]
  positivity

/-- `A.brauerSet` is monotone in the deleted row sums when the diagonal entries agree. -/
theorem brauerSet_mono {A B : Matrix n n K} (hdiag : ∀ i, B i i = A i i)
    (hrow : ∀ i, ∑ k ∈ univ.erase i, ‖B i k‖ ≤ ∑ k ∈ univ.erase i, ‖A i k‖) :
    B.brauerSet ⊆ A.brauerSet := by
  intro z ⟨i, j, hij, hle⟩
  refine ⟨i, j, hij, ?_⟩
  rw [← hdiag i, ← hdiag j]
  exact hle.trans (mul_le_mul (hrow i) (hrow j) (by positivity) (by positivity))

/-- Every point of Brauer's ovals of Cassini lies in the union of the Geršgorin closed discs. -/
theorem brauerSet_subset_iUnion_closedBall (A : Matrix n n K) :
    A.brauerSet ⊆ ⋃ i, Metric.closedBall (A i i) (∑ k ∈ univ.erase i, ‖A i k‖) := by
  intro z ⟨i, j, _, hij⟩
  simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_eq_norm]
  by_contra! h
  exact not_lt_of_ge hij (mul_lt_mul'' (h i) (h j) (by positivity) (by positivity))

/-- The union of Brauer's ovals of Cassini of `A` is closed. -/
theorem isClosed_brauerSet (A : Matrix n n K) : IsClosed A.brauerSet := by
  have h : A.brauerSet = ⋃ i : n, ⋃ j : n, ⋃ (_ : i ≠ j),
      {z : K | ‖z - A i i‖ * ‖z - A j j‖ ≤
        (∑ k ∈ univ.erase i, ‖A i k‖) * ∑ k ∈ univ.erase j, ‖A j k‖} := by
    ext z
    simp [mem_brauerSet]
  rw [h]
  refine isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun j ↦
    isClosed_iUnion_of_finite fun _ ↦ ?_
  simp_rw [← dist_eq_norm]
  exact isClosed_le ((continuous_id.dist continuous_const).mul
    (continuous_id.dist continuous_const)) continuous_const

end SeminormedAddCommGroup

section SeminormedRing

variable {n K : Type*} [Fintype n] [DecidableEq n] [SeminormedRing K] [NormMulClass K]

/-- Row-norm estimate for an eigenvector `A *ᵥ x = μ • x`: in every row `p`,
`‖μ - A p p‖ * ‖x p‖ ≤ ∑ k ∈ univ.erase p, ‖A p k‖ * ‖x k‖`. -/
theorem norm_sub_diag_mul_le_of_mulVec_eq_smul {A : Matrix n n K} {μ : K} {x : n → K}
    (hx : A *ᵥ x = μ • x) (p : n) :
    ‖μ - A p p‖ * ‖x p‖ ≤ ∑ k ∈ univ.erase p, ‖A p k‖ * ‖x k‖ := by
  have hrow : (μ - A p p) * x p = ∑ k ∈ univ.erase p, A p k * x k := by
    rw [sum_erase_eq_sub (mem_univ p), sub_mul]
    have hp : ∑ k, A p k * x k = μ * x p := by simpa [mulVec, dotProduct] using congrFun hx p
    rw [hp]
  calc
    ‖μ - A p p‖ * ‖x p‖ = ‖∑ k ∈ univ.erase p, A p k * x k‖ := by rw [← norm_mul, hrow]
    _ ≤ ∑ k ∈ univ.erase p, ‖A p k‖ * ‖x k‖ := by
      simpa only [norm_mul] using norm_sum_le (univ.erase p) fun k ↦ A p k * x k

/-- Row-norm estimate for an eigenvector `A *ᵥ x = μ • x`: if `‖x k‖ ≤ M` for every `k ≠ p`
with `A p k ≠ 0`, then `‖μ - A p p‖ * ‖x p‖ ≤ r p * M`, where
`r p = ∑ k ∈ univ.erase p, ‖A p k‖` is the deleted row sum of row `p`. -/
theorem norm_sub_diag_mul_le_mul_of_mulVec_eq_smul {A : Matrix n n K} {μ : K} {x : n → K}
    (hx : A *ᵥ x = μ • x) (p : n) {M : ℝ} (hM : ∀ k ≠ p, A p k ≠ 0 → ‖x k‖ ≤ M) :
    ‖μ - A p p‖ * ‖x p‖ ≤ (∑ k ∈ univ.erase p, ‖A p k‖) * M := by
  rw [sum_mul]
  refine (norm_sub_diag_mul_le_of_mulVec_eq_smul hx p).trans (sum_le_sum fun k hk ↦ ?_)
  by_cases hA : A p k = 0
  · simp [hA]
  · exact mul_le_mul_of_nonneg_left (hM k (ne_of_mem_erase hk) hA) (norm_nonneg _)

end SeminormedRing

section NormedField

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]

/-- **Brauer's theorem (ovals of Cassini)**: if `n` has at least two elements, every eigenvalue of
a square matrix `A` over a normed field lies in `A.brauerSet`. -/
theorem spectrum_subset_brauerSet [Nontrivial n] (A : Matrix n n K) :
    spectrum K A ⊆ A.brauerSet := by
  intro μ hμ
  obtain ⟨x, hx0, hx⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun k ↦ ‖x k‖)
  have hmax : ∀ k, ‖x k‖ ≤ ‖x i‖ := fun k ↦ hi ▸ le_sup' (fun k ↦ ‖x k‖) (mem_univ k)
  have hxi : 0 < ‖x i‖ := by
    by_contra! h
    exact hx0 (funext fun k ↦ norm_eq_zero.mp (le_antisymm ((hmax k).trans h) (norm_nonneg _)))
  have hne : (univ.erase i).Nonempty := by
    obtain ⟨k, hk⟩ := exists_ne i
    exact ⟨k, mem_erase.mpr ⟨hk, mem_univ k⟩⟩
  obtain ⟨j, hjmem, hj⟩ := exists_mem_eq_sup' hne (fun k ↦ ‖x k‖)
  have hi_bound := norm_sub_diag_mul_le_mul_of_mulVec_eq_smul hx i fun k hk _ ↦
    hj ▸ le_sup' (fun k ↦ ‖x k‖) (mem_erase.mpr ⟨hk, mem_univ k⟩)
  refine ⟨i, j, (ne_of_mem_erase hjmem).symm, ?_⟩
  by_cases hxj : x j = 0
  · have hdi : ‖μ - A i i‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left (by simpa [hxj] using hi_bound) hxi) (norm_nonneg _)
    rw [hdi, zero_mul]
    positivity
  · have hj_bound := norm_sub_diag_mul_le_mul_of_mulVec_eq_smul hx j fun k _ _ ↦ hmax k
    have hmul := mul_le_mul hi_bound hj_bound (by positivity) (by positivity)
    have hprod : (‖μ - A i i‖ * ‖μ - A j j‖) * (‖x i‖ * ‖x j‖) ≤
        ((∑ k ∈ univ.erase i, ‖A i k‖) * ∑ k ∈ univ.erase j, ‖A j k‖) * (‖x i‖ * ‖x j‖) := by
      linarith
    exact le_of_mul_le_mul_right hprod (mul_pos hxi (norm_pos_iff.mpr hxj))

end NormedField

end Matrix
