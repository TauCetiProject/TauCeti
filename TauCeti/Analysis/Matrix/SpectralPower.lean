/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Geometric power bounds for real matrices

If all the complex characteristic roots of a real matrix have modulus strictly less than
a positive rate, its powers admit a uniform geometric bound at that rate.
-/

public section

open Polynomial
open scoped Matrix ENNReal NNReal

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Strict bounds on all complex characteristic roots give a common geometric bound for the
action of all powers on real vectors, in the maximum norm. -/
theorem exists_norm_pow_mulVec_le_of_aroots (M : Matrix ι ι ℝ) {r : ℝ} (hr : 0 < r)
    (hM : ∀ z ∈ M.charpoly.aroots ℂ, ‖z‖ < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (x : ι → ℝ), ‖(M ^ k) *ᵥ x‖ ≤ C * r ^ k * ‖x‖ := by
  let := Matrix.linftyOpNormedRing (n := ι) (α := ℂ)
  let := Matrix.linftyOpNormedAlgebra (R := ℂ) (n := ι) (α := ℂ)
  let N : Matrix ι ι ℂ := M.map Complex.ofReal
  have hchar : N.charpoly = M.charpoly.map (algebraMap ℝ ℂ) :=
    Matrix.charpoly_map M Complex.ofRealHom
  let S := M.charpoly.aroots ℂ
  let s := S.toFinset.sup fun z ↦ ‖z‖₊
  have hs : (s : ℝ) < r := by
    have hr' : (⊥ : ℝ≥0) < ⟨r, hr.le⟩ := hr
    exact (Finset.sup_lt_iff hr').2
      (fun z hz ↦ hM z (Multiset.mem_toFinset.1 hz))
  have hrad : spectralRadius ℂ N ≤ (s : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz ↦ ?_
    have hzS : z ∈ S := by
      change z ∈ (M.charpoly.map (algebraMap ℝ ℂ)).roots
      rw [← hchar]
      exact (Polynomial.mem_roots N.charpoly_monic.ne_zero).2
        (Matrix.mem_spectrum_iff_isRoot_charpoly.1 hz)
    rw [eNorm_eq_nnNorm]
    exact_mod_cast Finset.le_sup (f := fun z : ℂ ↦ ‖z‖₊) (Multiset.mem_toFinset.2 hzS)
  rw [spectrum.spectralRadius_eq_gelfandRadius] at hrad
  have hgr : gelfandRadius N < r := by
    apply lt_of_le_of_lt _ hs
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hrad
  obtain ⟨C, hC, hb⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt N hgr
  refine ⟨C, hC, fun k x ↦ ?_⟩
  have hpow : (M ^ k).map Complex.ofReal = N ^ k := Matrix.map_pow M Complex.ofRealHom k
  have hnorm (v : ι → ℝ) : ‖(fun i ↦ (v i : ℂ))‖ = ‖v‖ := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        (fun i ↦ by simpa only [Complex.norm_real] using norm_le_pi_norm v i)
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        (fun i ↦ by simpa only [Complex.norm_real] using
          norm_le_pi_norm (fun j ↦ (v j : ℂ)) i)
  calc
    ‖(M ^ k) *ᵥ x‖ = ‖(N ^ k) *ᵥ (fun i ↦ (x i : ℂ))‖ := by
      rw [← hpow, map_ofReal_mulVec, hnorm]
    _ ≤ ‖N ^ k‖ * ‖(fun i ↦ (x i : ℂ))‖ := linfty_opNorm_mulVec _ _
    _ ≤ C * r ^ k * ‖x‖ := by
      rw [hnorm]
      exact mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)

end Matrix
