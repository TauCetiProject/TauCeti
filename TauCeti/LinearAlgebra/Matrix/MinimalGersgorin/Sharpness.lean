/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MinimalGersgorin.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Sharpness of the minimal Geršgorin set

Fix the diagonal of a matrix and allow each off-diagonal entry to vary in the closed disc
about zero of radius its original norm. The resulting spectra fill the minimal Geršgorin set
(`Matrix.minimalGersgorinSet_eq_setOf_mem_spectrum`). To attain a frontier point one can
keep all the original off-diagonal norms (`Matrix.frontier_minimalGersgorinSet_subset`).

Both results use the simultaneous row inequalities in
`Matrix.mem_minimalGersgorinSet_iff_exists_nonneg`. At a frontier point a Perron vector
gives equality in every row, including rows where its coordinate vanishes. This works for
reducible matrices as well.

## References

* R. S. Varga, *Minimal Gerschgorin sets*, Pacific J. Math. 15 (1965), 719–729,
  Theorems 4 and 6.
-/

public section

open Finset Metric

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n]

section SeminormedAddCommGroup

variable [SeminormedAddCommGroup K] {A B : Matrix n n K} {z : K}

/-- Decreasing the off-diagonal norms while keeping the diagonal fixed can only shrink
the minimal Geršgorin set. -/
theorem minimalGersgorinSet_mono (hdiag : ∀ i, B i i = A i i)
    (hle : ∀ i j, i ≠ j → ‖B i j‖ ≤ ‖A i j‖) :
    B.minimalGersgorinSet ⊆ A.minimalGersgorinSet := by
  intro z hz
  refine mem_minimalGersgorinSet.mpr fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := mem_minimalGersgorinSet.mp hz x hx
  rw [hdiag] at hi
  exact ⟨i, hi.trans (sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_right (hle i j (ne_of_mem_erase hj).symm) (hx j).le)⟩

/-- At a frontier point of the minimal Geršgorin set there is a nonzero nonnegative
vector for which all the weighted row inequalities are equalities. -/
theorem exists_nonneg_of_mem_frontier_minimalGersgorinSet
    (hz : z ∈ frontier A.minimalGersgorinSet) :
    ∃ v : n → ℝ, 0 ≤ v ∧ v ≠ 0 ∧
      ∀ i, ‖z - A i i‖ * v i = ∑ j ∈ univ.erase i, ‖A i j‖ * v j := by
  rw [A.isClosed_minimalGersgorinSet.frontier_eq] at hz
  cases isEmpty_or_nonempty n
  · simp at hz
  obtain ⟨k, hk⟩ := Finite.exists_max fun i ↦ ‖z - A i i‖
  set c := ‖z - A k k‖
  obtain ⟨r, hr, hρ, v, hv, hv₀, hPv⟩ := exists_mulVec_eq_smul_of_nonneg (vargaMatrix_nonneg hk)
  have hcr := (A.mem_minimalGersgorinSet_iff z hk).mp hz.1
  rw [hρ, ENNReal.ofReal_le_ofReal_iff hr] at hcr
  have hrow (i : n) :
      (r - c + ‖z - A i i‖) * v i = ∑ j ∈ univ.erase i, ‖A i j‖ * v j := by
    have hi := congrFun hPv i
    rw [vargaMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hi
    linear_combination -hi
  rcases hcr.eq_or_lt with heq | hlt
  · exact ⟨v, hv, hv₀, fun i ↦ by simpa only [heq, sub_self, zero_add] using hrow i⟩
  -- Any excess of the Perron root over the shift gives a whole ball in the set.
  exfalso
  apply hz.2
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r - c, sub_pos.mpr hlt, ?_⟩)
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  refine mem_minimalGersgorinSet_of_norm_sub_diag_mul_le hv hv₀ fun i ↦ ?_
  rw [← hrow]
  exact mul_le_mul_of_nonneg_right
    ((norm_sub_le_norm_sub_add_norm_sub w z (A i i)).trans (add_le_add_left hw.le _)) (hv i)

end SeminormedAddCommGroup

section NormedAlgebra

variable [NormedField K] [NormedAlgebra ℝ K] {A : Matrix n n K} {z : K}

/-- Scale each row of off-diagonal norms by one scalar. A tight row admits a scalar of
norm one, even when the weighted sum is zero. -/
private theorem exists_mem_spectrum_of_norm_sub_diag_mul_le {v : n → ℝ} (hv : 0 ≤ v) (hv₀ : v ≠ 0)
    (h : ∀ i, ‖z - A i i‖ * v i ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * v j) :
    ∃ B : Matrix n n K, (∀ i, B i i = A i i) ∧ z ∈ spectrum K B ∧
      ∀ i j, i ≠ j → ‖B i j‖ ≤ ‖A i j‖ ∧
        (‖z - A i i‖ * v i = ∑ k ∈ univ.erase i, ‖A i k‖ * v k → ‖B i j‖ = ‖A i j‖) := by
  let S (i : n) := ∑ j ∈ univ.erase i, ‖A i j‖ * v j
  let f := algebraMap ℝ K
  have row (i : n) : ∃ u : K, u * f (S i) = (z - A i i) * f (v i) ∧ ‖u‖ ≤ 1 ∧
      (‖z - A i i‖ * v i = S i → ‖u‖ = 1) := by
    have hn : ‖(z - A i i) * f (v i)‖ = ‖z - A i i‖ * v i := by
      rw [norm_mul, norm_algebraMap', Real.norm_of_nonneg (hv i)]
    have hi : ‖(z - A i i) * f (v i)‖ ≤ S i := hn.trans_le (h i)
    rcases ((norm_nonneg _).trans hi).eq_or_lt with hS | hS
    · have hzero := norm_le_zero_iff.mp (hi.trans hS.ge)
      exact ⟨1, by simp [← hS, hzero], norm_one.le, fun _ ↦ norm_one⟩
    refine ⟨(z - A i i) * f (v i) / f (S i), div_mul_cancel₀ _ ((map_ne_zero f).mpr hS.ne'), ?_⟩
    rw [norm_div, norm_algebraMap', Real.norm_of_nonneg hS.le]
    exact ⟨(div_le_one hS).mpr hi, fun he ↦ (div_eq_one_iff_eq hS.ne').mpr (hn.trans he)⟩
  choose u hu hle heq using row
  let B := of fun i j ↦ if i = j then A i i else u i * f ‖A i j‖
  have hd (i : n) : B i i = A i i := by simp [B]
  refine ⟨B, hd, mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨f ∘ v, ?_, ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv₀
    exact Function.ne_iff.mpr ⟨i, (map_ne_zero f).mpr hi⟩
  · ext i
    rw [mulVec_apply_eq_sum, ← add_sum_erase _ _ (mem_univ i), hd, Pi.smul_apply, smul_eq_mul]
    have hs : ∑ j ∈ univ.erase i, B i j * (f ∘ v) j = u i * f (S i) := by
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      simp only [B, of_apply, ite_eq_right (ne_of_mem_erase hj).symm, Function.comp_apply,
        map_mul, mul_assoc]
    rw [hs, hu, Function.comp_apply, sub_mul, add_sub_cancel]
  · intro i j hij
    simp only [B, of_apply, ite_eq_right hij, f, norm_mul, norm_algebraMap', norm_norm]
    exact ⟨mul_le_of_le_one_left (norm_nonneg _) (hle i), fun hrow ↦ by rw [heq i hrow, one_mul]⟩

/-- **Varga's spectral characterization.** The minimal Geršgorin set consists exactly of the
eigenvalues attainable with the same diagonal and no larger off-diagonal norms. -/
theorem minimalGersgorinSet_eq_setOf_mem_spectrum (A : Matrix n n K) :
    A.minimalGersgorinSet = {z | ∃ B : Matrix n n K, (∀ i, B i i = A i i) ∧
      (∀ i j, i ≠ j → ‖B i j‖ ≤ ‖A i j‖) ∧ z ∈ spectrum K B} := by
  ext z
  constructor
  · intro hz
    obtain ⟨v, hv, hv₀, h⟩ := mem_minimalGersgorinSet_iff_exists_nonneg.mp hz
    obtain ⟨B, hd, hzB, hB⟩ := exists_mem_spectrum_of_norm_sub_diag_mul_le hv hv₀ h
    exact ⟨B, hd, fun i j hij ↦ (hB i j hij).1, hzB⟩
  · rintro ⟨B, hd, hle, hzB⟩
    exact minimalGersgorinSet_mono hd hle (B.spectrum_subset_minimalGersgorinSet hzB)

/-- **Varga's boundary theorem.** Every frontier point of the minimal Geršgorin set is an
eigenvalue of a matrix with the same diagonal and the same off-diagonal norms. -/
theorem frontier_minimalGersgorinSet_subset (A : Matrix n n K) :
    frontier A.minimalGersgorinSet ⊆ {z | ∃ B : Matrix n n K, (∀ i, B i i = A i i) ∧
      (∀ i j, i ≠ j → ‖B i j‖ = ‖A i j‖) ∧ z ∈ spectrum K B} := by
  intro z hz
  obtain ⟨v, hv, hv₀, h⟩ := exists_nonneg_of_mem_frontier_minimalGersgorinSet hz
  obtain ⟨B, hd, hzB, hB⟩ := exists_mem_spectrum_of_norm_sub_diag_mul_le hv hv₀
    (A := A) (z := z) fun i ↦ (h i).le
  exact ⟨B, hd, fun i j hij ↦ (hB i j hij).2 (h i), hzB⟩

end NormedAlgebra

end Matrix
