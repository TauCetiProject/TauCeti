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
  Its reverse direction, `Matrix.mem_minimalGersgorinSet_of_norm_sub_diag_mul_le`, is elementary.
* The set is closed (`Matrix.isClosed_minimalGersgorinSet`), contains the diagonal entries
  (`Matrix.diag_mem_minimalGersgorinSet`) and lies in the union of the Geršgorin discs
  (`Matrix.minimalGersgorinSet_subset_iUnion_closedBall`).
* `Matrix.minimalGersgorinSet_subset_brualdiSet` shows that the minimal Geršgorin set of a weakly
  irreducible matrix lies in its Brualdi set.
* `Matrix.spectrum_subset_minimalGersgorinSet` shows that every eigenvalue of a square matrix over
  a normed field lies in its minimal Geršgorin set.
* `Matrix.minimalGersgorinSet_subset_closedBall` bounds the norm of every point in the minimal
  Geršgorin set by the spectral radius of the matrix of entrywise norms.
* For an entrywise nonnegative real matrix on a nonempty index type, the Perron root lies on
  the frontier of the complex minimal Geršgorin set, even when the spectral radius is zero
  (`Matrix.ofReal_mem_frontier_minimalGersgorinSet`).

## References

* R. S. Varga, *Minimal Gerschgorin sets*, Pacific J. Math. 15 (1965), 719–729,
  equation (4) and Theorem 1 (the irreducible case).
  Corollary 3 gives the boundary result for irreducible matrices.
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

/-- Decreasing the off-diagonal norms while keeping the diagonal fixed can only shrink
the minimal Geršgorin set. -/
theorem minimalGersgorinSet_mono {B : Matrix n n K} (hdiag : ∀ i, B i i = A i i)
    (hle : ∀ i j, i ≠ j → ‖B i j‖ ≤ ‖A i j‖) :
    B.minimalGersgorinSet ⊆ A.minimalGersgorinSet := by
  intro z hz
  refine mem_minimalGersgorinSet.mpr fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := mem_minimalGersgorinSet.mp hz x hx
  rw [hdiag] at hi
  exact ⟨i, hi.trans (sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_right (hle i j (ne_of_mem_erase hj).symm) (hx j).le)⟩

/-- The minimal Geršgorin set is closed. -/
theorem isClosed_minimalGersgorinSet (A : Matrix n n K) : IsClosed A.minimalGersgorinSet := by
  rw [minimalGersgorinSet_def]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iUnion_of_finite fun _ ↦
    isClosed_closedBall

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
    A.minimalGersgorinSet ⊆ ⋃ i, closedBall (A i i) (∑ j ∈ univ.erase i, ‖A i j‖) := by
  intro z hz
  obtain ⟨i, hi⟩ := mem_minimalGersgorinSet.1 hz (fun _ ↦ 1) fun _ ↦ one_pos
  simp only [mul_one] at hi
  exact Set.mem_iUnion.2 ⟨i, by rwa [mem_closedBall, dist_eq_norm]⟩

/-- If a nonzero vector `v` with nonnegative entries satisfies
`‖z - A i i‖ * v i ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * v j` for every `i`, then `z` lies in the
minimal Geršgorin set of `A`. Unlike `mem_minimalGersgorinSet_iff_exists_nonneg`, this direction
needs no Perron–Frobenius theory. -/
theorem mem_minimalGersgorinSet_of_norm_sub_diag_mul_le {v : n → ℝ} (hv : 0 ≤ v) (hv0 : v ≠ 0)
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
  · simp [Subsingleton.elim (α := n → ℝ) _ 0]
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

/-- If `r ≥ 0` bounds the spectral radius of the matrix of entrywise norms of `A`, then
the minimal Geršgorin set of `A` lies in the closed ball of radius `r` about zero. -/
theorem minimalGersgorinSet_subset_closedBall {r : ℝ} (hr : 0 ≤ r)
    (hρ : spectralRadius ℂ ((A.map (‖·‖)).map ((↑) : ℝ → ℂ)) ≤ ENNReal.ofReal r) :
    A.minimalGersgorinSet ⊆ closedBall 0 r := by
  intro z hz
  obtain ⟨v, hv, hv₀, h⟩ := mem_minimalGersgorinSet_iff_exists_nonneg.mp hz
  rw [mem_closedBall_zero_iff, ← ENNReal.ofReal_le_ofReal_iff hr]
  refine le_trans ?_ hρ
  refine ofReal_le_spectralRadius_of_smul_le_mulVec (fun i j ↦ by simp) hv hv₀ fun i ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, mulVec_apply_eq_sum, ← add_sum_erase _ _ (mem_univ i)]
  refine (mul_le_mul_of_nonneg_right (norm_le_norm_add_norm_sub' z (A i i)) (hv i)).trans ?_
  simpa only [add_mul, map_apply, add_le_add_iff_left] using h i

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

section Nonnegative

variable [Fintype n] {A : Matrix n n ℝ}

/-- If an entrywise nonnegative real matrix on a nonempty index type has spectral radius
`r ≥ 0`, then `r` lies on the frontier of its complex minimal Geršgorin set. This also holds
for reducible matrices. -/
theorem ofReal_mem_frontier_minimalGersgorinSet [Nonempty n] (hA : ∀ i j, 0 ≤ A i j) {r : ℝ}
    (hr : 0 ≤ r) (hρ : spectralRadius ℂ (A.map ((↑) : ℝ → ℂ)) = ENNReal.ofReal r) :
    (r : ℂ) ∈ frontier (A.map ((↑) : ℝ → ℂ)).minimalGersgorinSet := by
  obtain ⟨s, hs, hρs, v, -, hv₀, hAv⟩ := exists_mulVec_eq_smul_of_nonneg hA
  obtain rfl := (ENNReal.ofReal_eq_ofReal_iff hr hs).mp (hρ.symm.trans hρs)
  refine (mem_frontier_iff_notMem_interior (spectrum_subset_minimalGersgorinSet _ ?_)).mpr ?_
  · rw [← Complex.coe_algebraMap, algebraMap_mem_spectrum_map_iff,
      mem_spectrum_iff_exists_mulVec_eq_smul]
    exact ⟨v, hv₀, hAv⟩
  · have hnorm : (A.map ((↑) : ℝ → ℂ)).map (‖·‖) = A := by
      ext i j
      simp only [map_apply, Complex.norm_of_nonneg, hA]
    apply Set.notMem_subset (interior_mono
      (minimalGersgorinSet_subset_closedBall hr (by rw [hnorm, hρ])))
    rw [interior_closedBall', mem_ball_zero_iff, Complex.norm_of_nonneg hr]
    exact lt_irrefl _

end Nonnegative

end Matrix
