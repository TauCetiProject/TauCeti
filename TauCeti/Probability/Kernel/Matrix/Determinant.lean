/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Probability.Kernel.Matrix.Transition
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Probability.Kernel.Matrix.Spectral

/-!
# Determinants of transition matrices of finite Markov kernels

For a finite Markov kernel `κ` with transition matrix `P`, `|P.det| ≤ 1`, with `|P.det| = 1` if and
only if `κ` moves deterministically by a permutation of the state space, equivalently if and only
if every complex root of `P.charpoly` has modulus `1`.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

omit [MeasurableSingletonClass S] in
/-- The absolute value of the determinant of a transition matrix is at most the sum of its
permutation diagonals. -/
theorem abs_det_transitionMatrix_le_sum_perm (κ : Kernel S S) :
    |κ.transitionMatrix.det| ≤ ∑ σ : Equiv.Perm S, ∏ x, κ.transitionMatrix x (σ x) := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm S, Equiv.Perm.sign σ • ∏ x, κ.transitionMatrix (σ x) x|
      ≤ ∑ σ : Equiv.Perm S, |Equiv.Perm.sign σ • ∏ x, κ.transitionMatrix (σ x) x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm S, ∏ x, κ.transitionMatrix (σ x) x := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hnn : 0 ≤ ∏ x, κ.transitionMatrix (σ x) x :=
          Finset.prod_nonneg fun x _ ↦ transitionMatrix_nonneg κ (σ x) x
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · simp only [h, one_smul, abs_of_nonneg hnn]
        · rw [h, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, abs_neg,
            abs_of_nonneg hnn]
    _ = ∑ σ : Equiv.Perm S, ∏ x, κ.transitionMatrix x (σ x) :=
        Fintype.sum_equiv (Equiv.inv (Equiv.Perm S)) _ _ fun σ ↦
          Fintype.prod_equiv σ _ _ fun x ↦ by simp

/-- A finite Markov kernel has `|P.det| = 1` if and only if it moves deterministically by a
permutation of the state space. -/
theorem abs_det_transitionMatrix_eq_one_iff (κ : Kernel S S) [IsMarkovKernel κ] :
    |κ.transitionMatrix.det| = 1 ↔ ∃ σ : Equiv.Perm S, ∀ x, κ x {σ x} = 1 := by
  refine ⟨fun hdet ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · set P := κ.transitionMatrix
    have hprod_nn (f : S → S) : 0 ≤ ∏ x, P x (f x) :=
      Finset.prod_nonneg fun x _ ↦ transitionMatrix_nonneg κ x (f x)
    have hsum_all : ∑ f : S → S, ∏ x, P x (f x) = 1 := by
      rw [← Fintype.prod_sum (fun x y ↦ P x y)]
      exact Finset.prod_eq_one fun x _ ↦ sum_transitionMatrix_apply κ x
    have hsum_perm : ∑ σ : Equiv.Perm S, ∏ x, P x (σ x) = 1 := by
      have hle₂ : ∑ σ : Equiv.Perm S, ∏ x, P x (σ x) ≤ ∑ f : S → S, ∏ x, P x (f x) := by
        rw [← Finset.sum_image (f := fun f : S → S ↦ ∏ x, P x (f x))
          (g := (DFunLike.coe : Equiv.Perm S → S → S)) (fun _ _ _ _ h ↦ DFunLike.coe_injective h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ ↦ hprod_nn f
      exact le_antisymm (hle₂.trans_eq hsum_all) (hdet ▸ abs_det_transitionMatrix_le_sum_perm κ)
    have hnonbij (f : S → S) (hf : ¬ Function.Bijective f) : ∏ x, P x (f x) = 0 := by
      have hmem : f ∉ Finset.univ.image (DFunLike.coe : Equiv.Perm S → S → S) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun σ hσ ↦ hf (hσ ▸ σ.bijective)
      have hadd := Finset.sum_sdiff (Finset.subset_univ
        (Finset.univ.image (DFunLike.coe : Equiv.Perm S → S → S)))
        (f := fun g : S → S ↦ ∏ x, P x (g x))
      rw [Finset.sum_image (fun _ _ _ _ h ↦ DFunLike.coe_injective h), hsum_perm, hsum_all] at hadd
      exact (Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦ hprod_nn g).mp (by linarith) f
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hmem⟩)
    obtain ⟨σ, hσpos⟩ : ∃ σ : Equiv.Perm S, 0 < ∏ x, P x (σ x) := by
      by_contra! hle; linarith [Finset.sum_nonpos fun σ (_ : σ ∈ Finset.univ) ↦ hle σ]
    have hσentry (x : S) : 0 < P x (σ x) := by
      by_contra! hx
      have hx0 : P x (σ x) = 0 := le_antisymm hx (transitionMatrix_nonneg κ x (σ x))
      linarith [Finset.prod_eq_zero (f := fun z ↦ P z (σ z)) (Finset.mem_univ x) hx0]
    refine ⟨σ, fun x ↦ ?_⟩
    have hzero (y : S) (hy : y ≠ σ x) : P x y = 0 := by
      let f : S → S := Function.update σ x y
      have hne : σ.symm y ≠ x := fun h ↦ hy (by rw [← h, Equiv.apply_symm_apply])
      have hf0 : ∏ z, P z (f z) = 0 := hnonbij f fun hbij ↦
        hne (hbij.1 (by simp [f, Function.update_of_ne hne]))
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)] at hf0
      have hrest : ∏ z ∈ Finset.univ.erase x, P z (f z) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun z hz ↦ by
          simpa [f, Function.update_of_ne (Finset.mem_erase.mp hz).1] using (hσentry z).ne'
      simpa [f] using (mul_eq_zero.mp hf0).resolve_right hrest
    have hP1 : P x (σ x) = 1 := by
      have hsum := sum_transitionMatrix_apply κ x
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (σ x)),
        Finset.sum_eq_zero fun y hy ↦ hzero y (Finset.mem_erase.mp hy).1, add_zero] at hsum
      exact hsum
    rw [← ENNReal.toReal_eq_one_iff]
    simpa [P, transitionMatrix_apply, measureReal_def] using hP1
  · rw [transitionMatrix_eq_permMatrix_of_forall_apply_singleton_eq_one κ hσ,
      Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- For any finite Markov kernel `κ`, `|det P| = 1` if and only if every complex root of `χ_P`
has modulus `1`. -/
theorem abs_det_transitionMatrix_eq_one_iff_forall_norm_eq_one (κ : Kernel S S) [IsMarkovKernel κ] :
    |κ.transitionMatrix.det| = 1 ↔
      ∀ z ∈ (κ.transitionMatrix.charpoly.map (algebraMap ℝ ℂ)).roots, ‖z‖ = 1 := by
  set P := κ.transitionMatrix
  set R := (P.charpoly.map (algebraMap ℝ ℂ)).roots
  have hnorm_le (z : ℂ) (hz : z ∈ R) : ‖z‖ ≤ 1 := by
    apply norm_le_one_of_mem_spectrum (κ := κ)
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]
    exact Polynomial.isRoot_of_mem_roots hz
  have hdet_prod : |P.det| = (R.map fun z ↦ ‖z‖).prod := by
    have hd : (P.det : ℂ) = R.prod := by
      rw [← Complex.coe_algebraMap, RingHom.map_det (algebraMap ℝ ℂ) P, RingHom.mapMatrix_apply,
        Matrix.det_eq_prod_roots_charpoly (A := P.map (algebraMap ℝ ℂ)), Matrix.charpoly_map]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hd, Multiset.norm_prod]
  rw [hdet_prod]
  refine ⟨fun hprod z hzR ↦ ?_, fun hall ↦ Multiset.prod_eq_one fun r hr ↦ ?_⟩
  · have hpm := congrArg (fun s : Multiset ℂ ↦ (s.map fun w ↦ ‖w‖).prod) (Multiset.cons_erase hzR)
    rw [hprod, Multiset.map_cons, Multiset.prod_cons] at hpm
    have hrest_le : ((R.erase z).map fun w ↦ ‖w‖).prod ≤ 1 := by
      have hle := Multiset.prod_le_pow_card ((R.erase z).map fun w ↦ ‖w‖₊) (1 : NNReal)
        fun r hr ↦ by
          obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hr
          exact hnorm_le w (Multiset.mem_of_mem_erase hw)
      rw [one_pow] at hle
      simpa [NNReal.coe_multiset_prod, Multiset.map_map] using NNReal.coe_le_coe.mpr hle
    have h1 : ‖z‖ * ((R.erase z).map fun w ↦ ‖w‖).prod ≤ ‖z‖ * 1 :=
      mul_le_mul_of_nonneg_left hrest_le (norm_nonneg z)
    exact le_antisymm (hnorm_le z hzR) (by linarith)
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
    exact hall z hz

end ProbabilityTheory.Kernel
