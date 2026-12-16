/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.CollatzWielandt

/-!
# Operator norm, Neumann series, and complex spectrum of real row-stochastic matrices

The rows of a real row-stochastic matrix `P` are probability vectors, so `P` has norm at most `1`
for the `L∞` operator norm, the largest absolute row sum
(`Matrix.linfty_opNorm_le_one_of_mem_rowStochastic`); in particular each of its real eigenvalues
has absolute value at most `1` (`Matrix.abs_le_one_of_mulVec_eq_smul_of_mem_rowStochastic`). For a
discount `0 ≤ c < 1`, and more generally for `|c| < 1`, the matrix `c • P` therefore has norm
below `1`, and its Neumann series
converges to the inverse of `1 - c • P`: `∑ₖ (c • P) ^ k = Ring.inverse (1 - c • P)`
(`Matrix.hasSum_pow_smul_of_mem_rowStochastic`), in the entrywise topology of matrices, which
the operator norm induces.

Every complex eigenvalue (`Matrix.norm_le_one_of_mem_spectrum_of_mem_rowStochastic`) and every
complex root of `P.charpoly` (`Matrix.norm_le_one_of_mem_roots_charpoly_of_mem_rowStochastic`) of
a real row-stochastic matrix has modulus at most `1`. Consequently, `|P.det| = 1` holds if and only
if every complex characteristic root of `P` has modulus `1`
(`Matrix.abs_det_eq_one_iff_forall_mem_roots_charpoly_norm_eq_one_of_mem_rowStochastic`).

## References

* M. L. Puterman, *Markov decision processes: discrete stochastic dynamic programming*, Wiley,
  1994, Appendix C.
-/

public section

open scoped NNReal

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Operator in
/-- A real row-stochastic matrix has `L∞` operator norm at most `1`: each of its absolute row sums
is `1`. -/
theorem linfty_opNorm_le_one_of_mem_rowStochastic {P : Matrix n n ℝ}
    (hP : P ∈ rowStochastic ℝ n) : ‖P‖ ≤ 1 := by
  rw [linfty_opNorm_def, ← NNReal.coe_one, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.1 ?_
  push_cast
  simp only [Real.norm_eq_abs, abs_of_nonneg (nonneg_of_mem_rowStochastic hP),
    sum_row_of_mem_rowStochastic hP, le_refl]

open scoped Matrix.Norms.Operator in
/-- A real eigenvalue of a real row-stochastic matrix has absolute value at most `1`: if
`P *ᵥ v = c • v` for a nonzero vector `v`, then `|c| ≤ 1`. -/
theorem abs_le_one_of_mulVec_eq_smul_of_mem_rowStochastic {P : Matrix n n ℝ}
    (hP : P ∈ rowStochastic ℝ n) {v : n → ℝ} (hv : v ≠ 0) {c : ℝ} (hc : P *ᵥ v = c • v) :
    |c| ≤ 1 := by
  have h : |c| * ‖v‖ ≤ 1 * ‖v‖ :=
    calc |c| * ‖v‖ = ‖P *ᵥ v‖ := by rw [hc, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖P‖ * ‖v‖ := linfty_opNorm_mulVec P v
      _ ≤ 1 * ‖v‖ :=
        mul_le_mul_of_nonneg_right (linfty_opNorm_le_one_of_mem_rowStochastic hP) (norm_nonneg v)
  exact le_of_mul_le_mul_right h (norm_pos_iff.2 hv)

/-- **The Neumann series of a discounted row-stochastic matrix.** For a real row-stochastic matrix
`P` and `|c| < 1`, the powers of `c • P` sum to `Ring.inverse (1 - c • P)`. -/
theorem hasSum_pow_smul_of_mem_rowStochastic {P : Matrix n n ℝ}
    (hP : P ∈ rowStochastic ℝ n) {c : ℝ} (hc : |c| < 1) :
    HasSum (fun k ↦ (c • P) ^ k) (Ring.inverse (1 - c • P)) := by
  open scoped Matrix.Norms.Operator in
  refine hasSum_geom_series_inverse _ ((norm_smul_le c P).trans_lt ?_)
  open scoped Matrix.Norms.Operator in
  calc ‖c‖ * ‖P‖ ≤ ‖c‖ * 1 :=
        mul_le_mul_of_nonneg_left (linfty_opNorm_le_one_of_mem_rowStochastic hP) (norm_nonneg c)
    _ < 1 := by rwa [mul_one, Real.norm_eq_abs]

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
theorem abs_det_eq_one_iff_forall_mem_roots_charpoly_norm_eq_one_of_mem_rowStochastic
    {P : Matrix n n ℝ} (hP : P ∈ rowStochastic ℝ n) :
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
