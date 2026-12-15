/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.BrualdiLemniscates
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.MulVec.EigenvectorRowNorm

/-!
# Varga's minimal Geršgorin set

For a complex matrix, intersecting the Geršgorin regions of all its positive diagonal
similarities gives the minimal Geršgorin set. The weighted row sums defining this set make
sense for entries in any seminormed additive commutative group.

* `Matrix.mem_minimalGersgorinSet_iff` replaces the intersection over all weights by a single
  spectral radius comparison. A sufficiently large shift in `Matrix.vargaMatrix` makes the matrix
  nonnegative, so the Collatz–Wielandt formula applies even for reducible matrices.
* `Matrix.mem_minimalGersgorinSet_iff_exists_nonneg` gives a simultaneous witness for all rows.
  Unlike the weights in the intersection, this vector may have zero coordinates.
* `Matrix.minimalGersgorinSet_subset_brualdiSet` shows that the minimal Geršgorin set of a weakly
  irreducible matrix lies in its Brualdi set.
* `Matrix.spectrum_subset_minimalGersgorinSet` shows that every eigenvalue of a square matrix over
  a normed field lies in its minimal Geršgorin set.

## References

* R. S. Varga, *Minimal Gerschgorin sets*, Pacific J. Math. 15 (1965), 719–729,
  equation (4) and Theorem 1 (the irreducible case).
* R. S. Varga, *Geršgorin-type eigenvalue inclusion theorems and their sharpness*,
  Electron. Trans. Numer. Anal. 12 (2001), 113–133, Theorem 1, (3.1).
-/

public section

open Finset Metric

namespace Matrix

variable {n K : Type*} [DecidableEq n]

section SeminormedAddCommGroup

variable [SeminormedAddCommGroup K]

/-- Varga's comparison matrix shifted by `c`. Its diagonal records the distances from `z`
to the diagonal entries of `A`, subtracted from the shift. -/
noncomputable def vargaMatrix (A : Matrix n n K) (z : K) (c : ℝ) : Matrix n n ℝ :=
  of fun i j ↦ if i = j then c - ‖z - A i i‖ else ‖A i j‖

variable {A : Matrix n n K} {z : K} {c : ℝ}

@[simp]
theorem vargaMatrix_apply_diag (A : Matrix n n K) (z : K) (c : ℝ) (i : n) :
    A.vargaMatrix z c i i = c - ‖z - A i i‖ := by
  simp [vargaMatrix]

@[simp]
theorem vargaMatrix_apply_of_ne (A : Matrix n n K) (z : K) (c : ℝ) {i j : n} (h : i ≠ j) :
    A.vargaMatrix z c i j = ‖A i j‖ := by
  simp [vargaMatrix, h]

/-- A shift dominating the diagonal distances makes Varga's matrix entrywise nonnegative. -/
theorem vargaMatrix_nonneg (hc : ∀ i, ‖z - A i i‖ ≤ c) (i j : n) :
    0 ≤ A.vargaMatrix z c i j := by
  by_cases hij : i = j
  · subst j
    rw [vargaMatrix_apply_diag]
    exact sub_nonneg.mpr (hc i)
  rw [vargaMatrix_apply_of_ne _ _ _ hij]
  exact norm_nonneg _

variable [Fintype n]

/-- Row expansion of the shifted matrix, separating the deleted row sum. -/
theorem vargaMatrix_mulVec_apply (A : Matrix n n K) (z : K) (c : ℝ) (x : n → ℝ) (i : n) :
    (A.vargaMatrix z c *ᵥ x) i =
      (c - ‖z - A i i‖) * x i + ∑ j ∈ univ.erase i, ‖A i j‖ * x j := by
  rw [mulVec_apply_eq_sum, ← add_sum_erase _ _ (mem_univ i), vargaMatrix_apply_diag]
  refine congrArg (_ + ·) (sum_congr rfl fun j hj ↦ ?_)
  rw [vargaMatrix_apply_of_ne _ _ _ (ne_of_mem_erase hj).symm]

/-- The minimal Geršgorin set is the intersection of the unions of closed row discs
over all strictly positive weights. -/
noncomputable def minimalGersgorinSet (A : Matrix n n K) : Set K :=
  ⋂ x : n → ℝ, ⋂ (_ : ∀ i, 0 < x i),
    ⋃ i, closedBall (A i i) ((∑ j ∈ univ.erase i, ‖A i j‖ * x j) / x i)

/-- The closed discs in the intersection defining the minimal Geršgorin set. -/
theorem minimalGersgorinSet_def (A : Matrix n n K) :
    A.minimalGersgorinSet = ⋂ x : n → ℝ, ⋂ (_ : ∀ i, 0 < x i),
      ⋃ i, closedBall (A i i) ((∑ j ∈ univ.erase i, ‖A i j‖ * x j) / x i) := (rfl)

/-- Membership tested against each positive weight vector, with denominators cleared. -/
theorem mem_minimalGersgorinSet :
    z ∈ A.minimalGersgorinSet ↔ ∀ x : n → ℝ, (∀ i, 0 < x i) →
      ∃ i, ‖z - A i i‖ * x i ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * x j := by
  simp only [minimalGersgorinSet_def, Set.mem_iInter, Set.mem_iUnion, mem_closedBall, dist_eq_norm]
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦ exists_congr fun i ↦ le_div_iff₀ (hx i)

/-- The minimal Geršgorin set is closed. -/
theorem isClosed_minimalGersgorinSet (A : Matrix n n K) : IsClosed A.minimalGersgorinSet := by
  rw [minimalGersgorinSet_def]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iUnion_of_finite fun _ ↦
    isClosed_closedBall

private theorem le_vargaMatrix_mulVec_iff (A : Matrix n n K) (z : K) (c : ℝ)
    (x : n → ℝ) (i : n) :
    c * x i ≤ (A.vargaMatrix z c *ᵥ x) i ↔
      ‖z - A i i‖ * x i ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * x j := by
  rw [vargaMatrix_mulVec_apply, sub_mul]
  grind

/-- **Varga's Perron-root criterion.** For any shift dominating the diagonal distances,
membership in the minimal Geršgorin set is equivalent to the Perron root of the shifted
matrix being at least the shift. No irreducibility assumption is needed. -/
theorem mem_minimalGersgorinSet_iff [Nonempty n] (A : Matrix n n K) (z : K)
    (hc : ∀ i, ‖z - A i i‖ ≤ c) :
    z ∈ A.minimalGersgorinSet ↔
      ENNReal.ofReal c ≤ spectralRadius ℂ ((A.vargaMatrix z c).map (↑) : Matrix n n ℂ) := by
  rw [ofReal_le_spectralRadius_iff_forall_pos_exists_le_mulVec (vargaMatrix_nonneg hc)]
  simp only [le_vargaMatrix_mulVec_iff, mem_minimalGersgorinSet]

/-- A point belongs to the minimal Geršgorin set exactly when a single nonzero nonnegative
vector satisfies the weighted row inequality at every index. -/
theorem mem_minimalGersgorinSet_iff_exists_nonneg :
    z ∈ A.minimalGersgorinSet ↔ ∃ v : n → ℝ, 0 ≤ v ∧ v ≠ 0 ∧
      ∀ i, ‖z - A i i‖ * v i ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * v j := by
  cases isEmpty_or_nonempty n
  · simp [mem_minimalGersgorinSet, Subsingleton.elim (α := n → ℝ) _ 0]
  obtain ⟨k, hk⟩ := Finite.exists_max fun i ↦ ‖z - A i i‖
  rw [mem_minimalGersgorinSet_iff A z hk]
  constructor
  · obtain ⟨r, hr, hρ, v, hv, hv₀, hAv⟩ := exists_mulVec_eq_smul_of_nonneg (vargaMatrix_nonneg hk)
    rw [hρ, ENNReal.ofReal_le_ofReal_iff hr]
    intro h
    refine ⟨v, hv, hv₀, fun i ↦ ?_⟩
    rw [← le_vargaMatrix_mulVec_iff A z ‖z - A k k‖, hAv, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right h (hv i)
  · rintro ⟨v, hv, hv₀, h⟩
    exact ofReal_le_spectralRadius_of_smul_le_mulVec (vargaMatrix_nonneg hk) hv hv₀
      fun i ↦ (le_vargaMatrix_mulVec_iff _ _ _ _ _).mpr (h i)

/-- **Varga's minimal Geršgorin set lies in Brualdi's set**: for every weakly irreducible
square matrix `A`, the minimal Geršgorin set of `A` lies in its Brualdi set. -/
theorem minimalGersgorinSet_subset_brualdiSet (hA : A.IsWeaklyIrreducible) :
    A.minimalGersgorinSet ⊆ A.brualdiSet := by
  intro z hz
  obtain ⟨v, hv, hv₀, h⟩ := mem_minimalGersgorinSet_iff_exists_nonneg.mp hz
  exact mem_brualdiSet_of_le_sum hA hv hv₀ h

end SeminormedAddCommGroup

section NormedField

variable [Fintype n] [NormedField K]

/-- Every eigenvalue of a square matrix over a normed field lies in its minimal Geršgorin set. -/
theorem spectrum_subset_minimalGersgorinSet (A : Matrix n n K) :
    spectrum K A ⊆ A.minimalGersgorinSet := by
  intro μ hμ
  obtain ⟨x, hx0, hx⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  refine mem_minimalGersgorinSet_iff_exists_nonneg.mpr
    ⟨fun i ↦ ‖x i‖, fun i ↦ norm_nonneg (x i), ?_, norm_sub_diag_mul_le_of_mulVec_eq_smul hx⟩
  exact mt (fun h ↦ funext fun i ↦ norm_eq_zero.mp (congrFun h i)) hx0

end NormedField

end Matrix
