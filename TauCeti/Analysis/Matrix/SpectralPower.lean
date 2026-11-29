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

open Filter Polynomial
open scoped Matrix ENNReal NNReal

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem exists_norm_pow_le_of_gelfandRadius_lt {A : Type*} [SeminormedRing A]
    (a : A) {r : ℝ} (hr : 0 < r) (ha : gelfandRadius a < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖a ^ k‖ ≤ C * r ^ k := by
  have hev := (tendsto_gelfandRadius a).eventually (eventually_lt_nhds ha)
  obtain ⟨N₀, hN⟩ := eventually_atTop.1 hev
  let N := max N₀ 1
  let C := 1 + ∑ i ∈ Finset.range N, ‖a ^ i‖ / r ^ i
  have hnonneg (i : ℕ) : 0 ≤ ‖a ^ i‖ / r ^ i := by positivity
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hnonneg i)
  refine ⟨C, zero_lt_one.trans_le hC, fun k ↦ ?_⟩
  rcases lt_or_ge k N with hk | hk
  · apply (div_le_iff₀ (pow_pos hr k)).1
    exact (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_range.2 hk)).trans
      (le_add_of_nonneg_left zero_le_one)
  · have hkpos : 0 < k := (le_max_right N₀ 1).trans hk
    have hkreal : 0 < (k : ℝ) := Nat.cast_pos.2 hkpos
    have hpow : ‖a ^ k‖ < r ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_lt_rpow_iff (norm_nonneg _)
        (Real.rpow_nonneg hr.le _) (inv_pos.2 hkreal), ← Real.rpow_mul hr.le,
        mul_inv_cancel₀ hkreal.ne', Real.rpow_one]
      exact hN k ((le_max_left N₀ 1).trans hk)
    exact hpow.le.trans (le_mul_of_one_le_left (pow_nonneg hr.le k) hC)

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
  obtain ⟨C, hC, hb⟩ := exists_norm_pow_le_of_gelfandRadius_lt N hr hgr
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
