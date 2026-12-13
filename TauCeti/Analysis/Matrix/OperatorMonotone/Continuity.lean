/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
import Mathlib.Topology.Order.LeftRightLim
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Order

/-!
# Continuity of matrix monotone functions

A function that is matrix monotone of order two on a set `I` is continuous at every interior
point of `I`. Monotonicity of order one alone does not give this: a scalar monotone function can
jump.

## Main results

* `TauCeti.IsMatrixMonotoneOn.continuousAt`: if `f` is matrix monotone of order `n ≥ 2` on `I`
  and `I` is a neighbourhood of `x`, then `f` is continuous at `x`.

## The argument

For `δ > 0` take the Hermitian `2 × 2` matrices `A = diag(x - 65δ, x + 2δ)` and
`B = x + δ M` with `M = !![11, -12; -12, 4]`. Then `B - A` is positive semidefinite, `(3, 4)` is an
eigenvector of `B` for `x - 5δ`, and the spectra of `A` and `B` lie in `[x - 65δ, x + 20δ]`.
Comparing `f(A) ≤ f(B)` on the vector `(3, 4)` gives
`9 f(x - 65δ) + 16 f(x + 2δ) ≤ 25 f(x - 5δ)`. As `δ → 0⁺` this reads `9 L + 16 R ≤ 25 L` for
the one-sided limits `L ≤ R` of `f` at `x`, so `L = R`.

## References

* B. Simon, *Loewner's Theorem on Monotone Matrix Functions*, Grundlehren der mathematischen
  Wissenschaften 354, Springer (2019), Chapter 6.
-/

public section

open Matrix Set Filter Topology
open scoped MatrixOrder ComplexOrder

namespace TauCeti

variable {n : ℕ} {f : ℝ → ℝ} {I : Set ℝ}

/-- Comparing `cfc f A ≤ cfc f B` on the vector `(3, 4)`, for `A` with eigenvectors `e₁`, `e₂`
and `B` with eigenvector `(3, 4)`. -/
private theorem IsMatrixMonotoneOn.le_of_mul_eq_mul (hf : IsMatrixMonotoneOn 2 f I)
    {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAI : spectrum ℝ A ⊆ I) (hBI : spectrum ℝ B ⊆ I) (hAB : A ≤ B) {a a' b : ℝ}
    (hAe₁ : A * !![(1 : ℂ); 0] = !![(1 : ℂ); 0] * algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) a)
    (hAe₂ : A * !![(0 : ℂ); 1] = !![(0 : ℂ); 1] * algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) a')
    (hBw : B * !![(3 : ℂ); 4] = !![(3 : ℂ); 4] * algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) b) :
    9 * f a + 16 * f a' ≤ 25 * f b := by
  have hc (r : ℝ) : (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) r).IsHermitian :=
    (IsSelfAdjoint.algebraMap _ (.all r)).isHermitian
  have hw : (!![3; 4] : Matrix (Fin 2) (Fin 1) ℂ) = (3 : ℂ) • !![1; 0] + (4 : ℂ) • !![0; 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h := conjTranspose_mul_mul_le_conjTranspose_mul_mul !![(3 : ℂ); 4]
    (hf.cfc_le_cfc hAI hBI hAB)
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hB.cfc_mul_eq_mul_cfc (hc b) hBw f, hw, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_smul, hA.cfc_mul_eq_mul_cfc (hc a) hAe₁ f,
    hA.cfc_mul_eq_mul_cfc (hc a') hAe₂ f, cfc_algebraMap, cfc_algebraMap, cfc_algebraMap,
    ← hw, Matrix.le_iff] at h
  have key : ((9 * f a + 16 * f a' : ℝ) : ℂ) ≤ ((25 * f b : ℝ) : ℂ) := sub_nonneg.1 <| by
    convert h.diag_nonneg (i := 0) using 1
    simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
    ring
  exact_mod_cast key

/-- The test inequality `9 f(x - 65δ) + 16 f(x + 2δ) ≤ 25 f(x - 5δ)` for a function that is
matrix monotone of order two on a set containing `[x - 65δ, x + 20δ]`. -/
private theorem IsMatrixMonotoneOn.test_le (hf : IsMatrixMonotoneOn 2 f I) {x δ : ℝ}
    (hδ : 0 < δ) (hI : Icc (x - 65 * δ) (x + 20 * δ) ⊆ I) :
    9 * f (x - 65 * δ) + 16 * f (x + 2 * δ) ≤ 25 * f (x - 5 * δ) := by
  set A : Matrix (Fin 2) (Fin 2) ℂ := !![((x - 65 * δ : ℝ) : ℂ), 0; 0, ((x + 2 * δ : ℝ) : ℂ)]
  set B : Matrix (Fin 2) (Fin 2) ℂ := !![(x : ℂ) + 11 * δ, -12 * δ; -12 * δ, (x : ℂ) + 4 * δ]
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  -- Each order relation is a nonnegative multiple of a Gram matrix.
  have hAB : A ≤ B := by
    rw [Matrix.le_iff, show B - A = δ • (!![(6 : ℂ), 6, 2; -1, -1, 0] *
        !![(6 : ℂ), 6, 2; -1, -1, 0]ᴴ) by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B, vecMul, dotProduct, Fin.sum_univ_succ, map_ofNat] <;> ring]
    exact (posSemidef_self_mul_conjTranspose _).smul hδ.le
  have hAlo : algebraMap ℝ _ (x - 65 * δ) ≤ A := by
    rw [Matrix.le_iff, show A - algebraMap ℝ _ (x - 65 * δ) =
        (67 * δ) • (!![(0 : ℂ); 1] * !![(0 : ℂ); 1]ᴴ) by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Algebra.algebraMap_eq_smul_one, vecMul, dotProduct]
      ring]
    exact (posSemidef_self_mul_conjTranspose _).smul (by positivity)
  have hBlo : algebraMap ℝ _ (x - 5 * δ) ≤ B := by
    rw [Matrix.le_iff, show B - algebraMap ℝ _ (x - 5 * δ) =
        δ • (!![(4 : ℂ); -3] * !![(4 : ℂ); -3]ᴴ) by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, Algebra.algebraMap_eq_smul_one, vecMul, dotProduct] <;> ring]
    exact (posSemidef_self_mul_conjTranspose _).smul hδ.le
  have hBhi : B ≤ algebraMap ℝ _ (x + 20 * δ) := by
    rw [Matrix.le_iff, show algebraMap ℝ _ (x + 20 * δ) - B =
        δ • (!![(3 : ℂ); 4] * !![(3 : ℂ); 4]ᴴ) by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, Algebra.algebraMap_eq_smul_one, vecMul, dotProduct] <;> ring]
    exact (posSemidef_self_mul_conjTranspose _).smul hδ.le
  refine hf.le_of_mul_eq_mul hA hB (fun t ht ↦ hI ?_) (fun t ht ↦ hI ?_) hAB ?_ ?_ ?_
  · exact ⟨(algebraMap_le_iff_le_spectrum (ha := hA.isSelfAdjoint)).1 hAlo t ht,
      (le_algebraMap_iff_spectrum_le (ha := hA.isSelfAdjoint)).1 (hAB.trans hBhi) t ht⟩
  · exact ⟨by linarith [(algebraMap_le_iff_le_spectrum (ha := hB.isSelfAdjoint)).1 hBlo t ht],
      (le_algebraMap_iff_spectrum_le (ha := hB.isSelfAdjoint)).1 hBhi t ht⟩
  all_goals ext i j; fin_cases i <;> fin_cases j <;>
    simp [A, B, Algebra.algebraMap_eq_smul_one] <;> ring

/-- **Matrix monotone functions are continuous inside their domain.** A function that is matrix
monotone of order `n ≥ 2` on `I` is continuous at every point `x` of which `I` is a
neighbourhood. -/
theorem IsMatrixMonotoneOn.continuousAt (hf : IsMatrixMonotoneOn n f I) (hn : 2 ≤ n) {x : ℝ}
    (hx : I ∈ 𝓝 x) : ContinuousAt f x := by
  replace hf := hf.of_le hn
  obtain ⟨r, hr, hrI⟩ := Metric.mem_nhds_iff.1 hx
  have hIcc : Icc (x - r / 2) (x + r / 2) ⊆ I := fun t ht ↦ hrI <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  -- A monotone function on `ℝ` that agrees with `f` on `[x - r / 2, x + r / 2]`.
  set g : ℝ → ℝ := fun t ↦ f (max (x - r / 2) (min t (x + r / 2)))
  have hclamp (t : ℝ) : max (x - r / 2) (min t (x + r / 2)) ∈ Icc (x - r / 2) (x + r / 2) :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hg : Monotone g := fun s t hst ↦ (hf.monotoneOn two_ne_zero) (hIcc (hclamp s))
    (hIcc (hclamp t)) (max_le_max le_rfl (min_le_min hst le_rfl))
  have hgf (t : ℝ) (ht : t ∈ Icc (x - r / 2) (x + r / 2)) : g t = f t := by
    simp [g, min_eq_left ht.2, max_eq_right ht.1]
  refine (hg.continuousAt_iff_leftLim_eq_rightLim.2 ?_).congr <| eventually_of_mem
    (Icc_mem_nhds (show x - r / 2 < x by linarith) (show x < x + r / 2 by linarith)) hgf
  -- Let `δ → 0⁺` in the test inequality.
  have hle : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      9 * g (x - 65 * δ) + 16 * g (x + 2 * δ) ≤ 25 * g (x - 5 * δ) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r / 130 by positivity)] with δ hδ
    have hsub : Icc (x - 65 * δ) (x + 20 * δ) ⊆ Icc (x - r / 2) (x + r / 2) :=
      Icc_subset_Icc (by linarith [hδ.2]) (by linarith [hδ.2])
    rw [hgf _ (hsub ⟨le_rfl, by linarith [hδ.1]⟩),
      hgf _ (hsub ⟨by linarith [hδ.1], by linarith [hδ.1]⟩),
      hgf _ (hsub ⟨by linarith [hδ.1], by linarith [hδ.1]⟩)]
    exact hf.test_le hδ.1 (hsub.trans hIcc)
  have hL (k : ℝ) (hk : 0 < k) : Tendsto (fun δ : ℝ ↦ x - k * δ) (𝓝[>] 0) (𝓝[<] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const.sub (continuous_const.mul continuous_id)).tendsto' 0 x
        (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact sub_lt_self x (mul_pos hk hδ)
  have hR : Tendsto (fun δ : ℝ ↦ x + 2 * δ) (𝓝[>] 0) (𝓝[>] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 x
        (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact lt_add_of_pos_right x (mul_pos two_pos hδ)
  have h := le_of_tendsto_of_tendsto
    ((((hg.tendsto_leftLim x).comp (hL 65 (by norm_num))).const_mul 9).add
      (((hg.tendsto_rightLim x).comp hR).const_mul 16))
    (((hg.tendsto_leftLim x).comp (hL 5 (by norm_num))).const_mul 25) hle
  linarith [hg.leftLim_le_rightLim (le_refl x)]

end TauCeti
