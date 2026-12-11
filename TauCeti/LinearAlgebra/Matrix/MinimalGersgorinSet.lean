/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.NeumannSeries

/-!
# Varga's minimal Geršgorin set

For a square matrix `A` indexed by a finite type `n` over a seminormed additive commutative group
and a weight vector `x : n → ℝ` with positive entries, the weighted Geršgorin set of `A` is the
union of the closed discs about `A i i` of radius `(∑ j ∈ univ.erase i, ‖A i j‖ * x j) / x i`.
When `K` is `ℝ` or `ℂ` it is the Geršgorin set of the diagonal similarity transform `X⁻¹ A X`
with `X = diag x`, so by Geršgorin's theorem it contains every eigenvalue of `A`. The *minimal
Geršgorin set* `A.minimalGersgorinSet` is the intersection of these sets over all positive weights
`x`: the sharpest eigenvalue inclusion obtainable from Geršgorin's theorem by positive diagonal
scaling.

The main result is Varga's criterion, which tests membership of a point `z` with a single
Perron root. If `‖z - A i i‖ ≤ c` for every `i`, let `P` be the entrywise nonnegative real matrix
with diagonal entries `c - ‖z - A i i‖` and off-diagonal entries `‖A i j‖`. Then, for nonempty
`n`, `z` lies in the minimal Geršgorin set if and only if `c` is at most the spectral radius of
`P`. One direction uses a nonnegative Perron eigenvector of `P`; the other builds, from the
nonnegative inverse of `1 - c⁻¹ P` (the Neumann series criterion), a positive weight vector `x`
whose weighted Geršgorin set misses `z`. Unlike Varga's original statement, no irreducibility
of `A` is assumed.

## Main definitions

* `Matrix.minimalGersgorinSet`: the intersection, over all weights `x` with positive entries, of
  the weighted Geršgorin sets of `A`.

## Main results

* `Matrix.mem_minimalGersgorinSet`: `z` lies in the minimal Geršgorin set iff for every positive
  weight `x` some row `i` has `‖z - A i i‖ * x i ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * x j`.
* `Matrix.minimalGersgorinSet_subset_iUnion_closedBall`: the minimal Geršgorin set lies in the
  union of the Geršgorin discs of `A`.
* `Matrix.isClosed_minimalGersgorinSet`: the minimal Geršgorin set is closed.
* `Matrix.mem_minimalGersgorinSet_of_norm_sub_diag_mul_le`: a nonzero nonnegative vector `v`
  with `‖z - A i i‖ * v i ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * v j` for every `i` places `z` in the
  minimal Geršgorin set.
* `Matrix.mem_minimalGersgorinSet_iff_exists_nonneg`: `z` lies in the minimal Geršgorin set iff
  some such nonzero nonnegative vector `v` exists.
* `Matrix.mulVec_of_norm_sub_diag_apply`: row `i` of `P *ᵥ v` for the matrix `P` of Varga's
  criterion.
* `Matrix.mem_minimalGersgorinSet_iff`: **Varga's criterion** — for nonempty `n` and
  `‖z - A i i‖ ≤ c` for every `i`, `z` lies in the minimal Geršgorin set iff `c` is at most the
  spectral radius of the matrix `P` above.

## References

* R. S. Varga, *Minimal Gerschgorin sets*, Pacific J. Math. 15 (1965), 719–729, (4) and
  Theorem 1.
-/

public section

open Finset

namespace Matrix

section SeminormedAddCommGroup

variable {n K : Type*} [Fintype n] [DecidableEq n] [SeminormedAddCommGroup K]

/-- The minimal Geršgorin set of a square matrix `A`: the intersection, over all weights
`x : n → ℝ` with positive entries, of the union of the closed discs about `A i i` of radius
`(∑ j ∈ univ.erase i, ‖A i j‖ * x j) / x i`. When `K` is `ℝ` or `ℂ`, the union for the weight
`x` is the Geršgorin set of `X⁻¹ A X` with `X = diag x`. -/
noncomputable def minimalGersgorinSet (A : Matrix n n K) : Set K :=
  ⋂ (x : n → ℝ) (_ : ∀ i, 0 < x i),
    ⋃ i, Metric.closedBall (A i i) ((∑ j ∈ univ.erase i, ‖A i j‖ * x j) / x i)

/-- A scalar `z` lies in the minimal Geršgorin set of `A` iff for every weight `x` with positive
entries some row `i` has `‖z - A i i‖ * x i ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * x j`. -/
theorem mem_minimalGersgorinSet {A : Matrix n n K} {z : K} :
    z ∈ A.minimalGersgorinSet ↔ ∀ x : n → ℝ, (∀ i, 0 < x i) →
      ∃ i, ‖z - A i i‖ * x i ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * x j := by
  simp only [minimalGersgorinSet, Set.mem_iInter, Set.mem_iUnion, Metric.mem_closedBall,
    dist_eq_norm]
  refine forall₂_congr fun x hx ↦ exists_congr fun i ↦ ?_
  rw [le_div_iff₀ (hx i)]

/-- Over an empty index type the minimal Geršgorin set is empty. -/
@[simp]
theorem minimalGersgorinSet_eq_empty_of_isEmpty [IsEmpty n] (A : Matrix n n K) :
    A.minimalGersgorinSet = ∅ := by
  ext z
  simp [mem_minimalGersgorinSet]

/-- Every diagonal entry of `A` lies in the minimal Geršgorin set of `A`. -/
theorem diag_mem_minimalGersgorinSet (A : Matrix n n K) (i : n) :
    A i i ∈ A.minimalGersgorinSet :=
  mem_minimalGersgorinSet.2 fun x hx ↦
    ⟨i, by
      rw [sub_self, norm_zero, zero_mul]
      exact sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg (A i j)) (hx j).le⟩

/-- The minimal Geršgorin set of `A` lies in the union of the Geršgorin discs of `A`, the
weighted Geršgorin set for the weight with all entries `1`. -/
theorem minimalGersgorinSet_subset_iUnion_closedBall (A : Matrix n n K) :
    A.minimalGersgorinSet ⊆ ⋃ i, Metric.closedBall (A i i) (∑ j ∈ univ.erase i, ‖A i j‖) := by
  intro z hz
  obtain ⟨i, hi⟩ := mem_minimalGersgorinSet.1 hz (fun _ ↦ 1) fun _ ↦ one_pos
  simp only [mul_one] at hi
  exact Set.mem_iUnion.2 ⟨i, by rwa [Metric.mem_closedBall, dist_eq_norm]⟩

/-- The minimal Geršgorin set is closed. -/
theorem isClosed_minimalGersgorinSet (A : Matrix n n K) : IsClosed A.minimalGersgorinSet :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iUnion_of_finite fun _ ↦ Metric.isClosed_closedBall

/-- If a nonzero vector `v` with nonnegative entries satisfies
`‖z - A i i‖ * v i ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * v j` for every `i`, then `z` lies in the
minimal Geršgorin set of `A`. -/
theorem mem_minimalGersgorinSet_of_norm_sub_diag_mul_le {A : Matrix n n K} {z : K} {v : n → ℝ}
    (hv : 0 ≤ v) (hv0 : v ≠ 0)
    (h : ∀ i, ‖z - A i i‖ * v i ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * v j) :
    z ∈ A.minimalGersgorinSet := by
  refine mem_minimalGersgorinSet.2 fun x hx ↦ ?_
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv0
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i ↦ v i / x i) ⟨k, mem_univ k⟩
  refine ⟨i, ?_⟩
  set t := v i / x i
  have hvt (j : n) : v j ≤ t * x j := (div_le_iff₀ (hx j)).1 (hi j (mem_univ j))
  have ht : 0 < t :=
    pos_of_mul_pos_left ((lt_of_le_of_ne (hv k) (Ne.symm hk)).trans_le (hvt k)) (hx k).le
  refine le_of_mul_le_mul_right ?_ ht
  calc ‖z - A i i‖ * x i * t = ‖z - A i i‖ * v i := by
        rw [mul_assoc, mul_comm (x i), div_mul_cancel₀ _ (hx i).ne']
    _ ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * v j := h i
    _ ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * x j * t := sum_le_sum fun j _ ↦ by
        rw [mul_assoc, mul_comm (x j)]
        exact mul_le_mul_of_nonneg_left (hvt j) (norm_nonneg _)
    _ = (∑ j ∈ univ.erase i, ‖A i j‖ * x j) * t := (sum_mul _ _ _).symm

/-- Row `i` of `P *ᵥ v`, where `P` is the real matrix of Varga's criterion
`Matrix.mem_minimalGersgorinSet_iff`, with diagonal entries `c - ‖z - A i i‖` and off-diagonal
entries `‖A i j‖`. -/
theorem mulVec_of_norm_sub_diag_apply (A : Matrix n n K) (z : K) (c : ℝ) (v : n → ℝ) (i : n) :
    ((of fun i j ↦ if i = j then c - ‖z - A i i‖ else ‖A i j‖) *ᵥ v) i =
      (c - ‖z - A i i‖) * v i + ∑ j ∈ univ.erase i, ‖A i j‖ * v j := by
  rw [mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ i)]
  congr 1
  · simp
  · exact sum_congr rfl fun j hj ↦ by simp [(ne_of_mem_erase hj).symm]

omit [Fintype n] in
/-- The matrix `P` of Varga's criterion is entrywise nonnegative when `‖z - A i i‖ ≤ c` for
every `i`. -/
private theorem of_norm_sub_diag_nonneg {A : Matrix n n K} {z : K} {c : ℝ}
    (hc : ∀ i, ‖z - A i i‖ ≤ c) (i j : n) :
    0 ≤ (of fun i j ↦ if i = j then c - ‖z - A i i‖ else ‖A i j‖ : Matrix n n ℝ) i j := by
  rw [of_apply]
  split_ifs
  · exact sub_nonneg.2 (hc i)
  · exact norm_nonneg _

/-- If `n` is nonempty, `‖z - A i i‖ ≤ c` for every `i` and `c` is at most the spectral radius
of the matrix `P` of Varga's criterion, then some nonzero nonnegative vector `v` satisfies
`‖z - A i i‖ * v i ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * v j` for every `i`. -/
private theorem exists_nonneg_norm_sub_diag_mul_le_of_le_spectralRadius [Nonempty n]
    {A : Matrix n n K} {z : K} {c : ℝ} (hc : ∀ i, ‖z - A i i‖ ≤ c)
    (hle : ENNReal.ofReal c ≤ spectralRadius ℂ
      ((of fun i j ↦ if i = j then c - ‖z - A i i‖ else ‖A i j‖).map ((↑) : ℝ → ℂ))) :
    ∃ v : n → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ ∀ i, ‖z - A i i‖ * v i ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * v j := by
  obtain ⟨r, hr, hρ, v, hv, hv0, hPv⟩ :=
    exists_mulVec_eq_smul_of_nonneg (of_norm_sub_diag_nonneg hc)
  rw [hρ, ENNReal.ofReal_le_ofReal_iff hr] at hle
  refine ⟨v, hv, hv0, fun i ↦ ?_⟩
  have h := congrFun hPv i
  rw [mulVec_of_norm_sub_diag_apply, Pi.smul_apply, smul_eq_mul] at h
  linarith [mul_le_mul_of_nonneg_right hle (hv i)]

/-- **Varga's criterion for the minimal Geršgorin set.** Let `n` be nonempty and
`‖z - A i i‖ ≤ c` for every `i`, and let `P` be the entrywise nonnegative real matrix with
diagonal entries `c - ‖z - A i i‖` and off-diagonal entries `‖A i j‖`. Then `z` lies in the
minimal Geršgorin set of `A` iff `c` is at most the spectral radius of `P` (viewed as a complex
matrix). -/
theorem mem_minimalGersgorinSet_iff [Nonempty n] {A : Matrix n n K} {z : K} {c : ℝ}
    (hc : ∀ i, ‖z - A i i‖ ≤ c) :
    z ∈ A.minimalGersgorinSet ↔ ENNReal.ofReal c ≤ spectralRadius ℂ
      ((of fun i j ↦ if i = j then c - ‖z - A i i‖ else ‖A i j‖).map ((↑) : ℝ → ℂ)) := by
  constructor
  · -- If `ρ(P) < c`, a positive weight `x` with `P x < c x` has a weighted Geršgorin set
    -- missing `z`.
    contrapose!
    intro hlt
    obtain ⟨x, hx, hPx⟩ :=
      exists_pos_mulVec_lt_of_spectralRadius_lt (of_norm_sub_diag_nonneg hc) hlt
    refine fun hz ↦ ?_
    obtain ⟨i, hi⟩ := mem_minimalGersgorinSet.1 hz x hx
    have h := hPx i
    rw [mulVec_of_norm_sub_diag_apply] at h
    linarith
  · intro hle
    obtain ⟨v, hv, hv0, h⟩ := exists_nonneg_norm_sub_diag_mul_le_of_le_spectralRadius hc hle
    exact mem_minimalGersgorinSet_of_norm_sub_diag_mul_le hv hv0 h

/-- A scalar `z` lies in the minimal Geršgorin set of `A` iff some nonzero vector `v` with
nonnegative entries satisfies `‖z - A i i‖ * v i ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * v j` for
every `i`. -/
theorem mem_minimalGersgorinSet_iff_exists_nonneg {A : Matrix n n K} {z : K} :
    z ∈ A.minimalGersgorinSet ↔ ∃ v : n → ℝ, 0 ≤ v ∧ v ≠ 0 ∧
      ∀ i, ‖z - A i i‖ * v i ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * v j := by
  refine ⟨fun hz ↦ ?_, fun ⟨v, hv, hv0, h⟩ ↦
    mem_minimalGersgorinSet_of_norm_sub_diag_mul_le hv hv0 h⟩
  cases isEmpty_or_nonempty n
  · simp at hz
  have hc (i : n) : ‖z - A i i‖ ≤ ∑ k, ‖z - A k k‖ :=
    single_le_sum (fun k _ ↦ norm_nonneg (z - A k k)) (mem_univ i)
  exact exists_nonneg_norm_sub_diag_mul_le_of_le_spectralRadius hc
    ((mem_minimalGersgorinSet_iff hc).1 hz)

end SeminormedAddCommGroup

end Matrix
