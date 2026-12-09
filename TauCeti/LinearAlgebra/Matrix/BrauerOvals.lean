/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Normed.Module.Basic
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

Brauer's theorem is sharp. Over a normed field that is a normed `ℝ`-algebra (such as `ℝ` or `ℂ`),
`A.brauerSet` is exactly the set of eigenvalues of the matrices `B` with the diagonal of `A` and
deleted row sums at most those of `A`, and when `n` has at least three elements the deleted row
sums of `B` can even be taken equal to those of `A`. Each point of an oval is realised by an
explicit matrix with few nonzero off-diagonal entries and an eigenvector supported on the two
indices `i`, `j` of the oval.

## Main definitions

* `Matrix.brauerSet`: the union of Brauer's ovals of Cassini of a square matrix `A`.

## Main results

* `Matrix.brauerSet_mono`: monotonicity of `A.brauerSet` in the deleted row sums at fixed diagonal.
* `Matrix.brauerSet_subset_iUnion_closedBall`: `A.brauerSet` is contained in the union of the
  Geršgorin closed discs of `A`.
* `Matrix.isClosed_brauerSet`: `A.brauerSet` is closed.
* `Matrix.norm_sub_diag_mul_le_of_mulVec_eq_smul`: Geršgorin-type row-norm estimate for an
  eigenvector `A *ᵥ x = μ • x`.
* `Matrix.spectrum_subset_brauerSet`: **Brauer's theorem** — for `[Nontrivial n]` over a normed
  field `K`, `spectrum K A ⊆ A.brauerSet`.
* `Matrix.setOf_mem_spectrum_rowRadius_le_eq_brauerSet`: for `[Nontrivial n]`, `A.brauerSet` is
  the set of eigenvalues of the matrices with the diagonal of `A` and deleted row sums at most
  those of `A`.
* `Matrix.setOf_mem_spectrum_rowRadius_eq_eq_brauerSet`: if `n` has at least three elements,
  `A.brauerSet` is the set of eigenvalues of the matrices with the diagonal and the deleted row
  sums of `A`.

## References

* A. Brauer, *Limits for the characteristic roots of a matrix. II*, Duke Math. J. 14 (1947),
  21–26.
* R. S. Varga, *Geršgorin-type eigenvalue inclusion theorems and their sharpness*,
  Electron. Trans. Numer. Anal. 12 (2001), 113–133, (1.3)–(1.4) and Theorem B.
* R. S. Varga and A. Krautstengl, *On Geršgorin-type problems and ovals of Cassini*,
  Electron. Trans. Numer. Anal. 8 (1999), 15–20, Theorem 2.1.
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

section NormedField

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]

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

/-- **Brauer's theorem (ovals of Cassini)**: if `n` has at least two elements, every eigenvalue of
a square matrix `A` over a normed field lies in `A.brauerSet`. -/
theorem spectrum_subset_brauerSet [Nontrivial n] (A : Matrix n n K) :
    spectrum K A ⊆ A.brauerSet := by
  intro μ hμ
  obtain ⟨x, hx0, hx⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hbound (p : n) {M : ℝ} (hM : ∀ k ∈ univ.erase p, ‖x k‖ ≤ M) :
      ‖μ - A p p‖ * ‖x p‖ ≤ (∑ k ∈ univ.erase p, ‖A p k‖) * M := calc
    ‖μ - A p p‖ * ‖x p‖ ≤ ∑ k ∈ univ.erase p, ‖A p k‖ * ‖x k‖ :=
      norm_sub_diag_mul_le_of_mulVec_eq_smul hx p
    _ ≤ ∑ k ∈ univ.erase p, ‖A p k‖ * M :=
      sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hM k hk) (norm_nonneg _)
    _ = (∑ k ∈ univ.erase p, ‖A p k‖) * M := (sum_mul ..).symm
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun k ↦ ‖x k‖)
  have hmax : ∀ k, ‖x k‖ ≤ ‖x i‖ := fun k ↦ hi ▸ le_sup' (fun k ↦ ‖x k‖) (mem_univ k)
  have hxi : 0 < ‖x i‖ := by
    by_contra! h
    exact hx0 (funext fun k ↦ norm_eq_zero.mp (le_antisymm ((hmax k).trans h) (norm_nonneg _)))
  have hne : (univ.erase i).Nonempty := by
    obtain ⟨k, hk⟩ := exists_ne i
    exact ⟨k, mem_erase.mpr ⟨hk, mem_univ k⟩⟩
  obtain ⟨j, hjmem, hj⟩ := exists_mem_eq_sup' hne (fun k ↦ ‖x k‖)
  have hi_bound := hbound i fun k hk ↦ hj ▸ le_sup' (fun k ↦ ‖x k‖) hk
  refine ⟨i, j, (ne_of_mem_erase hjmem).symm, ?_⟩
  by_cases hxj : x j = 0
  · have hdi : ‖μ - A i i‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left (by simpa [hxj] using hi_bound) hxi) (norm_nonneg _)
    rw [hdi, zero_mul]
    positivity
  · have hj_bound := hbound j fun k _ ↦ hmax k
    have hmul := mul_le_mul hi_bound hj_bound (by positivity) (by positivity)
    have hprod : (‖μ - A i i‖ * ‖μ - A j j‖) * (‖x i‖ * ‖x j‖) ≤
        ((∑ k ∈ univ.erase i, ‖A i k‖) * ∑ k ∈ univ.erase j, ‖A j k‖) * (‖x i‖ * ‖x j‖) := by
      linarith
    exact le_of_mul_le_mul_right hprod (mul_pos hxi (norm_pos_iff.mpr hxj))

/-- The `p`-th entry of `B *ᵥ (Pi.single i a + Pi.single j b)` is `B p i * a + B p j * b`. -/
private theorem mulVec_single_add_single_apply (B : Matrix n n K) (i j p : n) (a b : K) :
    (B *ᵥ (Pi.single i a + Pi.single j b)) p = B p i * a + B p j * b := by
  rw [mulVec_add, Pi.add_apply, mulVec_single, mulVec_single]
  simp

/-- The matrix with the diagonal of `A`, the entry `s` at `(i, j)`, the entry `t` at `(j, i)` and
no other nonzero off-diagonal entry. -/
private def pairMatrix (A : Matrix n n K) (i j : n) (s t : K) : Matrix n n K :=
  of fun p q ↦ if p = q then A p p else if p = i ∧ q = j then s else if p = j ∧ q = i then t else 0

/-- The deleted row sums of `pairMatrix A i j s t` are at most `R` when `‖s‖ ≤ R i` and
`‖t‖ ≤ R j`. -/
private theorem pairMatrix_rowSum_le {A : Matrix n n K} {i j : n} (hij : i ≠ j) {s t : K}
    {R : n → ℝ} (hR : ∀ p, 0 ≤ R p) (hs : ‖s‖ ≤ R i) (ht : ‖t‖ ≤ R j) (p : n) :
    ∑ k ∈ univ.erase p, ‖pairMatrix A i j s t p k‖ ≤ R p := by
  by_cases hpi : p = i
  · subst hpi
    rw [sum_eq_single_of_mem j (mem_erase.mpr ⟨hij.symm, mem_univ j⟩) fun k hk hkj ↦ by
      simp [pairMatrix, (ne_of_mem_erase hk).symm, hkj, hij]]
    simpa [pairMatrix, hij] using hs
  by_cases hpj : p = j
  · subst hpj
    rw [sum_eq_single_of_mem i (mem_erase.mpr ⟨hij, mem_univ i⟩) fun k hk hki ↦ by
      simp [pairMatrix, (ne_of_mem_erase hk).symm, hki, hpi]]
    simpa [pairMatrix, hpi, Ne.symm hpi] using ht
  · rw [sum_eq_zero fun k hk ↦ by simp [pairMatrix, (ne_of_mem_erase hk).symm, hpi, hpj]]
    exact hR p

/-- If `s * t = (z - A i i) * (z - A j j)`, then `z` is an eigenvalue of `pairMatrix A i j s t`;
for `z = A i i` this needs `t = 0`. -/
private theorem mem_spectrum_pairMatrix {A : Matrix n n K} {i j : n} (hij : i ≠ j) {s t z : K}
    (hst : s * t = (z - A i i) * (z - A j j)) (ht : z = A i i → t = 0) :
    z ∈ spectrum K (pairMatrix A i j s t) := by
  by_cases hzi : z = A i i
  · -- column `i` vanishes off the diagonal
    have hBi : pairMatrix A i j s t i i = z := by simp [pairMatrix, hzi]
    rw [← hBi]
    refine diag_mem_spectrum_of_forall_ne_eq_zero fun p hp ↦ ?_
    by_cases hpj : p = j
    · subst hpj
      simp [pairMatrix, hp, ht hzi]
    · simp [pairMatrix, hp, hpj]
  · -- otherwise `s • e i + (z - A i i) • e j` is an eigenvector
    refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr
      ⟨Pi.single i s + Pi.single j (z - A i i), fun h ↦ hzi ?_, ?_⟩
    · simpa [hij.symm, sub_eq_zero] using congrFun h j
    ext p
    rw [mulVec_single_add_single_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    by_cases hpi : p = i
    · subst hpi
      -- row `i`: `A i i * s + s * (z - A i i) = z * s`
      have hBii : pairMatrix A p j s t p p = A p p := by simp [pairMatrix]
      have hBij : pairMatrix A p j s t p j = s := by simp [pairMatrix, hij]
      rw [hBii, hBij, Pi.single_eq_same, Pi.single_eq_of_ne hij]
      ring
    by_cases hpj : p = j
    · subst hpj
      -- row `j`: `t * s + A j j * (z - A i i) = z * (z - A i i)`
      have hBji : pairMatrix A i p s t p i = t := by simp [pairMatrix, hpi]
      have hBjj : pairMatrix A i p s t p p = A p p := by simp [pairMatrix]
      rw [hBji, hBjj, Pi.single_eq_of_ne hpi, Pi.single_eq_same, mul_comm t s, hst]
      ring
    · -- every other row vanishes
      have hBpi : pairMatrix A i j s t p i = 0 := by simp [pairMatrix, hpi, hpj]
      have hBpj : pairMatrix A i j s t p j = 0 := by simp [pairMatrix, hpi, hpj]
      rw [hBpi, hBpj, Pi.single_eq_of_ne hpi, Pi.single_eq_of_ne hpj]
      ring

end NormedField

section NormedAlgebra

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K] [NormedAlgebra ℝ K]

/-- A nonnegative real radius keeps its value when embedded in `K`. -/
private theorem norm_algebraMap_of_nonneg {x : ℝ} (hx : 0 ≤ x) : ‖algebraMap ℝ K x‖ = x := by
  rw [norm_algebraMap', Real.norm_of_nonneg hx]

omit [DecidableEq n] in
/-- With at least three indices, any two indices leave a third one distinct from both. -/
private theorem exists_ne_ne_of_three_le_card (hn : 3 ≤ Fintype.card n) (a b : n) :
    ∃ m, m ≠ a ∧ m ≠ b :=
  ENat.exists_ne_ne_of_three_le (by simpa [ENat.card_eq_coe_fintype_card] using hn) a b

/-- Every point `z` of an oval of Cassini of `A` is an eigenvalue of a matrix with the diagonal of
`A` and deleted row sums at most those of `A`: for `z` in the oval of `i ≠ j`, the matrix with the
off-diagonal entries `r i` at `(i, j)` and `(z - A i i) * (z - A j j) / r i` at `(j, i)`. -/
private theorem exists_mem_spectrum_rowRadius_le_of_mem_brauerSet {A : Matrix n n K} {z : K}
    (hz : z ∈ A.brauerSet) :
    ∃ B : Matrix n n K, (∀ i, B i i = A i i) ∧
      (∀ i, ∑ k ∈ univ.erase i, ‖B i k‖ ≤ ∑ k ∈ univ.erase i, ‖A i k‖) ∧ z ∈ spectrum K B := by
  obtain ⟨i, j, hij, hz⟩ := hz
  set r : n → ℝ := fun p ↦ ∑ k ∈ univ.erase p, ‖A p k‖
  have hr0 (p : n) : 0 ≤ r p := by positivity
  set w := (z - A i i) * (z - A j j) with hw
  set s : K := algebraMap ℝ K (r i) with hs
  have hns : ‖s‖ = r i := by rw [hs, norm_algebraMap_of_nonneg (hr0 i)]
  have hwle : ‖w‖ ≤ r i * r j := by rw [hw, norm_mul]; exact hz
  have hst : s * (w / s) = w := by
    by_cases hs0 : s = 0
    · have hri : r i = 0 := by rw [← hns, hs0, norm_zero]
      rw [hs0, zero_mul, eq_comm, ← norm_le_zero_iff]
      simpa [hri] using hwle
    · rw [mul_div_cancel₀ _ hs0]
  have hnt : ‖w / s‖ ≤ r j := by
    rw [norm_div, hns]
    exact div_le_of_le_mul₀ (hr0 i) (hr0 j) (by linarith [mul_comm (r i) (r j)])
  refine ⟨pairMatrix A i j s (w / s), fun p ↦ by simp [pairMatrix],
    pairMatrix_rowSum_le hij hr0 hns.le hnt, mem_spectrum_pairMatrix hij hst fun hzi ↦ ?_⟩
  rw [hw, hzi, sub_self, zero_mul, zero_div]

/-- **Sharpness of Brauer's theorem** (Varga, Theorem B): if `n` has at least two elements,
`A.brauerSet` is exactly the set of eigenvalues of the matrices `B` with the diagonal of `A` and
deleted row sums at most those of `A`. -/
theorem setOf_mem_spectrum_rowRadius_le_eq_brauerSet [Nontrivial n] (A : Matrix n n K) :
    {z | ∃ B : Matrix n n K, (∀ i, B i i = A i i) ∧
      (∀ i, ∑ k ∈ univ.erase i, ‖B i k‖ ≤ ∑ k ∈ univ.erase i, ‖A i k‖) ∧
      z ∈ spectrum K B} = A.brauerSet := by
  ext z
  exact ⟨fun ⟨B, hdiag, hrow, hz⟩ ↦ brauerSet_mono hdiag hrow (spectrum_subset_brauerSet B hz),
    exists_mem_spectrum_rowRadius_le_of_mem_brauerSet⟩

/-- With at least three indices, every diagonal entry `A i i` is an eigenvalue of a matrix with the
diagonal and the deleted row sums of `A`: each row `p` puts its whole deleted row sum in a column
other than `p` and `i`. -/
private theorem exists_mem_spectrum_rowRadius_eq_diag (A : Matrix n n K)
    (hn : 3 ≤ Fintype.card n) (i : n) :
    ∃ B : Matrix n n K, (∀ p, B p p = A p p) ∧
      (∀ p, ∑ k ∈ univ.erase p, ‖B p k‖ = ∑ k ∈ univ.erase p, ‖A p k‖) ∧
      A i i ∈ spectrum K B := by
  choose m hmp hmi using fun p ↦ exists_ne_ne_of_three_le_card hn p i
  let B : Matrix n n K := of fun p q ↦
    if p = q then A p p else if q = m p then algebraMap ℝ K (∑ k ∈ univ.erase p, ‖A p k‖) else 0
  have hBii : B i i = A i i := by simp [B]
  refine ⟨B, fun p ↦ by simp [B], fun p ↦ ?_,
    hBii ▸ diag_mem_spectrum_of_forall_ne_eq_zero fun p hp ↦ ?_⟩
  · rw [sum_eq_single_of_mem (m p) (mem_erase.mpr ⟨hmp p, mem_univ _⟩) fun k hk hkm ↦ by
      simp [B, (ne_of_mem_erase hk).symm, hkm]]
    have hBm : B p (m p) = algebraMap ℝ K (∑ k ∈ univ.erase p, ‖A p k‖) := by
      simp [B, (hmp p).symm]
    rw [hBm, norm_algebraMap_of_nonneg (by positivity)]
  · simp [B, hp, (hmi p).symm]

/-- The matrix realising a point `z` of the oval of `i ≠ j` with prescribed deleted row sums `R`,
using a third index `k`, for the eigenvector `t • e i + e j`. It has the diagonal of `A`; row `i`
has the entries `(z - A i i) * t` at `j` and `R i - ‖z - A i i‖ * t` at `k`; row `j` has the entry
`(z - A j j) / t` at `i`; every other row `p` has the entries `c` at `i` and `-c * t` at `j`, with
`c = R p / (1 + t)`. -/
private noncomputable def fillMatrix (A : Matrix n n K) (R : n → ℝ) (i j k : n) (z : K) (t : ℝ) :
    Matrix n n K :=
  of fun p q ↦
    if p = q then A p p
    else if p = i then
      (if q = j then (z - A i i) * algebraMap ℝ K t
        else if q = k then algebraMap ℝ K (R i - ‖z - A i i‖ * t) else 0)
    else if p = j then (if q = i then (z - A j j) / algebraMap ℝ K t else 0)
    else if q = i then algebraMap ℝ K (R p / (1 + t))
    else if q = j then -(algebraMap ℝ K (R p / (1 + t)) * algebraMap ℝ K t) else 0

/-- The deleted row sums of `fillMatrix A R i j k z t` are exactly `R` when
`‖z - A i i‖ * t ≤ R i` and `‖z - A j j‖ = t * R j`. -/
private theorem fillMatrix_rowSum {A : Matrix n n K} {R : n → ℝ} {i j k : n} {z : K} {t : ℝ}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hR : ∀ p, 0 ≤ R p) (ht : 0 < t)
    (hti : ‖z - A i i‖ * t ≤ R i) (htj : ‖z - A j j‖ = t * R j) (p : n) :
    ∑ q ∈ univ.erase p, ‖fillMatrix A R i j k z t p q‖ = R p := by
  have hnt : ‖algebraMap ℝ K t‖ = t := norm_algebraMap_of_nonneg ht.le
  by_cases hpi : p = i
  · subst hpi
    rw [sum_eq_add_of_mem j k (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
      (mem_erase.mpr ⟨hki, mem_univ k⟩) hkj.symm fun q hq hqjk ↦ by
        simp [fillMatrix, (ne_of_mem_erase hq).symm, hqjk.1, hqjk.2]]
    simp only [fillMatrix, of_apply, hij, hki.symm, hkj, ite_true, ite_false, norm_mul, hnt,
      norm_algebraMap_of_nonneg (sub_nonneg.mpr hti)]
    ring
  by_cases hpj : p = j
  · subst hpj
    rw [sum_eq_single_of_mem i (mem_erase.mpr ⟨hij, mem_univ i⟩) fun q hq hqi ↦ by
      simp [fillMatrix, (ne_of_mem_erase hq).symm, hqi, hpi]]
    simp only [fillMatrix, of_apply, hpi, Ne.symm hpi, ite_true, ite_false, norm_div, hnt, htj]
    field_simp
  · rw [sum_eq_add_of_mem i j (mem_erase.mpr ⟨Ne.symm hpi, mem_univ i⟩)
      (mem_erase.mpr ⟨Ne.symm hpj, mem_univ j⟩) hij fun q hq hqij ↦ by
        simp [fillMatrix, (ne_of_mem_erase hq).symm, hqij.1, hqij.2, hpi, hpj]]
    simp only [fillMatrix, of_apply, hpi, hpj, hij.symm, ite_true, ite_false, norm_neg, norm_mul,
      hnt, norm_algebraMap_of_nonneg (div_nonneg (hR p) (by positivity : (0 : ℝ) ≤ 1 + t))]
    field_simp

/-- For `t ≠ 0`, `t • e i + e j` is an eigenvector of `fillMatrix A R i j k z t` for `z`. -/
private theorem mem_spectrum_fillMatrix {A : Matrix n n K} {R : n → ℝ} {i j k : n} {z : K}
    {t : ℝ} (hij : i ≠ j) (ht : t ≠ 0) : z ∈ spectrum K (fillMatrix A R i j k z t) := by
  have hT : algebraMap ℝ K t ≠ 0 := (map_ne_zero _).mpr ht
  refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr
    ⟨Pi.single i (algebraMap ℝ K t) + Pi.single j 1,
      fun h ↦ by simpa [hij.symm] using congrFun h j, ?_⟩
  ext p
  rw [mulVec_single_add_single_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  by_cases hpi : p = i
  · subst hpi
    -- row `i`: `A i i * t + (z - A i i) * t = z * t`
    have hBii : fillMatrix A R p j k z t p p = A p p := by simp [fillMatrix]
    have hBij : fillMatrix A R p j k z t p j = (z - A p p) * algebraMap ℝ K t := by
      simp [fillMatrix, hij]
    rw [hBii, hBij, Pi.single_eq_same, Pi.single_eq_of_ne hij]
    ring
  by_cases hpj : p = j
  · subst hpj
    -- row `j`: `(z - A j j) / t * t + A j j = z`
    have hBji : fillMatrix A R i p k z t p i = (z - A p p) / algebraMap ℝ K t := by
      simp [fillMatrix, hpi]
    have hBjj : fillMatrix A R i p k z t p p = A p p := by simp [fillMatrix]
    rw [hBji, hBjj, Pi.single_eq_of_ne hpi, Pi.single_eq_same, div_mul_cancel₀ _ hT]
    ring
  · -- row `p`: `c * t - c * t = 0` with `c = R p / (1 + t)`
    have hBpi : fillMatrix A R i j k z t p i = algebraMap ℝ K (R p / (1 + t)) := by
      simp [fillMatrix, hpi, hpj]
    have hBpj : fillMatrix A R i j k z t p j =
        -(algebraMap ℝ K (R p / (1 + t)) * algebraMap ℝ K t) := by
      simp [fillMatrix, hpi, hpj, hij.symm]
    rw [hBpi, hBpj, Pi.single_eq_of_ne hpi, Pi.single_eq_of_ne hpj]
    ring

/-- **Sharpness of Brauer's theorem with prescribed row sums** (Varga–Krautstengl): if `n` has at
least three elements, `A.brauerSet` is exactly the set of eigenvalues of the matrices `B` with the
diagonal and the deleted row sums of `A`. -/
theorem setOf_mem_spectrum_rowRadius_eq_eq_brauerSet (A : Matrix n n K)
    (hn : 3 ≤ Fintype.card n) :
    {z | ∃ B : Matrix n n K, (∀ i, B i i = A i i) ∧
      (∀ i, ∑ k ∈ univ.erase i, ‖B i k‖ = ∑ k ∈ univ.erase i, ‖A i k‖) ∧
      z ∈ spectrum K B} = A.brauerSet := by
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  ext z
  refine ⟨fun ⟨B, hdiag, hrow, hz⟩ ↦
    brauerSet_mono hdiag (fun i ↦ (hrow i).le) (spectrum_subset_brauerSet B hz), fun hz ↦ ?_⟩
  obtain ⟨i, j, hij, hz⟩ := hz
  by_cases hzi : z = A i i
  · rw [hzi]
    exact exists_mem_spectrum_rowRadius_eq_diag A hn i
  by_cases hzj : z = A j j
  · rw [hzj]
    exact exists_mem_spectrum_rowRadius_eq_diag A hn j
  obtain ⟨k, hki, hkj⟩ := exists_ne_ne_of_three_le_card hn i j
  -- the ratio `x i / x j = t` of the eigenvector, chosen so that row `j` is filled exactly
  set r : n → ℝ := fun p ↦ ∑ k ∈ univ.erase p, ‖A p k‖
  have hr0 (p : n) : 0 ≤ r p := by positivity
  have hdi : 0 < ‖z - A i i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzi)
  have hdj : 0 < ‖z - A j j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzj)
  have hrj : 0 < r j := pos_of_mul_pos_right ((mul_pos hdi hdj).trans_le hz) (hr0 i)
  have ht : 0 < ‖z - A j j‖ / r j := div_pos hdj hrj
  refine ⟨fillMatrix A r i j k z (‖z - A j j‖ / r j), fun p ↦ by simp [fillMatrix],
    fillMatrix_rowSum hij hki hkj hr0 ht ?_ ?_, mem_spectrum_fillMatrix hij ht.ne'⟩
  · rw [mul_div_assoc', div_le_iff₀ hrj]
    exact hz
  · rw [div_mul_cancel₀ _ hrj.ne']

end NormedAlgebra

end Matrix
