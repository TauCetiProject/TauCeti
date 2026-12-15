/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Complex spectrum and characteristic roots of real row-stochastic matrices

Every complex eigenvalue (and every complex root of the characteristic polynomial) of a real
row-stochastic matrix has modulus at most `1`, and `|P.det| = 1` if and only if every complex
characteristic root lies on the unit circle.

## Main results

* `Matrix.norm_le_one_of_mem_spectrum_of_mem_rowStochastic`: every complex eigenvalue of a real
  row-stochastic matrix has modulus at most `1`.
* `Matrix.norm_le_one_of_mem_roots_charpoly_of_mem_rowStochastic`: every complex root of
  `P.charpoly` has modulus at most `1`.
* `Matrix.abs_det_eq_one_iff_forall_norm_eq_one`: `|P.det| = 1` if and only if every complex
  characteristic root of `P` has modulus `1`.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every complex eigenvalue of a real row-stochastic matrix has modulus at most `1`. -/
theorem norm_le_one_of_mem_spectrum_of_mem_rowStochastic {P : Matrix n n ℝ}
    (hP : P ∈ rowStochastic ℝ n) {z : ℂ} (hz : z ∈ spectrum ℂ (P.map (algebraMap ℝ ℂ))) :
    ‖z‖ ≤ 1 := by
  obtain ⟨v, hv, hzv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.1 hz
  rw [Complex.coe_algebraMap] at hzv
  refine norm_le_of_mulVec_le_smul (fun _ _ ↦ nonneg_of_mem_rowStochastic hP)
    (v := fun _ ↦ 1) (fun _ ↦ one_pos) (fun x ↦ ?_) hv hzv
  simp [mulVec, dotProduct, sum_row_of_mem_rowStochastic hP x]

/-- Every complex characteristic root of a real row-stochastic matrix has modulus at most `1`. -/
theorem norm_le_one_of_mem_roots_charpoly_of_mem_rowStochastic {P : Matrix n n ℝ}
    (hP : P ∈ rowStochastic ℝ n) {z : ℂ} (hz : z ∈ (P.charpoly.map (algebraMap ℝ ℂ)).roots) :
    ‖z‖ ≤ 1 :=
  norm_le_one_of_mem_spectrum_of_mem_rowStochastic hP <| by
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map]
    exact Polynomial.isRoot_of_mem_roots hz

/-- For a real row-stochastic matrix `P`, `|P.det| = 1` if and only if every complex root of
`P.charpoly` has modulus `1`. -/
theorem abs_det_eq_one_iff_forall_norm_eq_one {P : Matrix n n ℝ} (hP : P ∈ rowStochastic ℝ n) :
    |P.det| = 1 ↔ ∀ z ∈ (P.charpoly.map (algebraMap ℝ ℂ)).roots, ‖z‖ = 1 := by
  set R := (P.charpoly.map (algebraMap ℝ ℂ)).roots
  have hnorm_le (z : ℂ) (hz : z ∈ R) : ‖z‖ ≤ 1 :=
    norm_le_one_of_mem_roots_charpoly_of_mem_rowStochastic hP hz
  have hdet_prod : |P.det| = (R.map fun z ↦ ‖z‖).prod := by
    have hd : (P.det : ℂ) = R.prod := by
      rw [← Complex.coe_algebraMap, RingHom.map_det, RingHom.mapMatrix_apply,
        det_eq_prod_roots_charpoly, charpoly_map]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hd, Multiset.norm_prod]
  rw [hdet_prod]
  refine ⟨fun hprod z hzR ↦ ?_, fun hall ↦ Multiset.prod_eq_one fun r hr ↦ ?_⟩
  · have hpm := congrArg (fun s : Multiset ℂ ↦ (s.map fun w ↦ ‖w‖).prod) (Multiset.cons_erase hzR)
    rw [hprod, Multiset.map_cons, Multiset.prod_cons] at hpm
    have hrest_le : ((R.erase z).map fun w ↦ ‖w‖).prod ≤ 1 := by
      simpa using Multiset.prod_map_le_prod_map₀ (s := R.erase z) (f := fun w : ℂ ↦ ‖w‖)
        (g := fun _ ↦ (1 : ℝ)) (fun w _ ↦ norm_nonneg w)
        (fun w hw ↦ hnorm_le w (Multiset.mem_of_mem_erase hw))
    have h1 : ‖z‖ * ((R.erase z).map fun w ↦ ‖w‖).prod ≤ ‖z‖ * 1 :=
      mul_le_mul_of_nonneg_left hrest_le (norm_nonneg z)
    exact le_antisymm (hnorm_le z hzR) (by linarith)
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
    exact hall z hz

end Matrix
