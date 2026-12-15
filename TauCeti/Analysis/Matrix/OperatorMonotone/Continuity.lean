/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
import Mathlib.Topology.Algebra.Group.Order
import Mathlib.Topology.Order.LeftRightLim
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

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
private theorem IsMatrixMonotoneOn.mul_add_mul_le_mul_of_mul_eq_mul (hf : IsMatrixMonotoneOn 2 f I)
    {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hAI : spectrum ℝ A ⊆ I) (hBI : spectrum ℝ B ⊆ I) (hAB : A ≤ B) {a a' b : ℝ}
    (hAe₁ : A * !![(1 : ℂ); 0] = !![(1 : ℂ); 0] * algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) a)
    (hAe₂ : A * !![(0 : ℂ); 1] = !![(0 : ℂ); 1] * algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) a')
    (hBw : B * !![(3 : ℂ); 4] = !![(3 : ℂ); 4] * algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) b) :
    9 * f a + 16 * f a' ≤ 25 * f b := by
  -- The eigenvector equations say that `A` is the real diagonal matrix with entries `a`, `a'`.
  have hAd : A = diagonal ![(a : ℂ), (a' : ℂ)] := by
    ext i j
    fin_cases j
    · have h := congr($hAe₁ i 0)
      fin_cases i <;> simpa [Matrix.mul_apply, Algebra.algebraMap_eq_smul_one] using h
    · have h := congr($hAe₂ i 0)
      fin_cases i <;> simpa [Matrix.mul_apply, Algebra.algebraMap_eq_smul_one] using h
  have hA : A.IsHermitian := by
    rw [hAd]
    exact isHermitian_diagonal_iff.2 fun i ↦ by fin_cases i <;> simp [IsSelfAdjoint]
  have hB : B.IsHermitian := by simpa using (Matrix.le_iff.1 hAB).isHermitian.add hA
  have hc (r : ℝ) : (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) r).IsHermitian :=
    (IsSelfAdjoint.algebraMap _ (.all r)).isHermitian
  have hw : (!![3; 4] : Matrix (Fin 2) (Fin 1) ℂ) = (3 : ℂ) • !![1; 0] + (4 : ℂ) • !![0; 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hwA : cfc f A * !![(3 : ℂ); 4] =
      (3 : ℂ) • (!![(1 : ℂ); 0] * algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) (f a)) +
      (4 : ℂ) • (!![(0 : ℂ); 1] * algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) (f a')) := by
    rw [hw]
    simp only [Matrix.mul_add, Matrix.mul_smul, hA.cfc_mul_eq_mul_cfc (hc a) hAe₁ f,
      hA.cfc_mul_eq_mul_cfc (hc a') hAe₂ f, cfc_algebraMap]
  have hwB : cfc f B * !![(3 : ℂ); 4] =
      !![(3 : ℂ); 4] * algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) (f b) := by
    rw [hB.cfc_mul_eq_mul_cfc (hc b) hBw f, cfc_algebraMap]
  have h := conjTranspose_mul_mul_le_conjTranspose_mul_mul !![(3 : ℂ); 4]
    (hf.cfc_le_cfc hAI hBI hAB)
  simp only [Matrix.mul_assoc, hwA, hwB, Matrix.le_iff] at h
  have key : ((9 * f a + 16 * f a' : ℝ) : ℂ) ≤ ((25 * f b : ℝ) : ℂ) := sub_nonneg.1 <| by
    convert h.diag_nonneg (i := 0) using 1
    simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
    ring
  exact_mod_cast key

/-- The test inequality `9 f(x - 65δ) + 16 f(x + 2δ) ≤ 25 f(x - 5δ)` for a function that is
matrix monotone of order two on a set containing `[x - 65δ, x + 20δ]`. -/
private theorem IsMatrixMonotoneOn.mul_add_mul_le_mul_of_Icc_subset
    (hf : IsMatrixMonotoneOn 2 f I) {x δ : ℝ} (hδ : 0 < δ)
    (hI : Icc (x - 65 * δ) (x + 20 * δ) ⊆ I) :
    9 * f (x - 65 * δ) + 16 * f (x + 2 * δ) ≤ 25 * f (x - 5 * δ) := by
  set A : Matrix (Fin 2) (Fin 2) ℂ := !![((x - 65 * δ : ℝ) : ℂ), 0; 0, ((x + 2 * δ : ℝ) : ℂ)]
  set B : Matrix (Fin 2) (Fin 2) ℂ := !![(x : ℂ) + 11 * δ, -12 * δ; -12 * δ, (x : ℂ) + 4 * δ]
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  -- Each difference is `δ` times a real symmetric matrix `!![a, b; b, c]` with `b² ≤ a c`.
  have hle {X Y : Matrix (Fin 2) (Fin 2) ℂ} {a b c : ℝ}
      (h : Y - X = δ • !![(a : ℂ), (b : ℂ); (b : ℂ), (c : ℂ)])
      (habc : 0 ≤ a ∧ 0 ≤ c ∧ b ^ 2 ≤ a * c) : X ≤ Y := by
    rw [Matrix.le_iff, h]
    exact ((posSemidef_fin_two_ofReal_iff a b c).2 habc).smul hδ.le
  have hBA : B - A = δ • !![((76 : ℝ) : ℂ), ((-12 : ℝ) : ℂ); ((-12 : ℝ) : ℂ), ((2 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> ring
  have hAlo' : A - algebraMap ℝ _ (x - 65 * δ) =
      δ • !![((0 : ℝ) : ℂ), ((0 : ℝ) : ℂ); ((0 : ℝ) : ℂ), ((67 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Algebra.algebraMap_eq_smul_one]
    ring
  have hBhi' : algebraMap ℝ _ (x + 20 * δ) - B =
      δ • !![((9 : ℝ) : ℂ), ((12 : ℝ) : ℂ); ((12 : ℝ) : ℂ), ((16 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Algebra.algebraMap_eq_smul_one] <;> ring
  have hAB : A ≤ B := hle hBA (by norm_num)
  have hAlo : algebraMap ℝ _ (x - 65 * δ) ≤ A := hle hAlo' (by norm_num)
  have hBhi : B ≤ algebraMap ℝ _ (x + 20 * δ) := hle hBhi' (by norm_num)
  refine hf.mul_add_mul_le_mul_of_mul_eq_mul (fun t ht ↦ hI ?_) (fun t ht ↦ hI ?_)
    hAB ?_ ?_ ?_
  · exact ⟨(algebraMap_le_iff_le_spectrum (ha := hA.isSelfAdjoint)).1 hAlo t ht,
      (le_algebraMap_iff_spectrum_le (ha := hA.isSelfAdjoint)).1 (hAB.trans hBhi) t ht⟩
  · exact ⟨(algebraMap_le_iff_le_spectrum (ha := hB.isSelfAdjoint)).1 (hAlo.trans hAB) t ht,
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
  have hIcc : Icc (x - r / 2) (x + r / 2) ⊆ I := by
    rw [← Real.closedBall_eq_Icc]
    exact (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrI
  have hlo : x - r / 2 < x := sub_lt_self x (half_pos hr)
  have hhi : x < x + r / 2 := lt_add_of_pos_right x (half_pos hr)
  have hr130 : 0 < r / 130 := by positivity
  -- A monotone function on `ℝ` that agrees with `f` on `[x - r / 2, x + r / 2]`.
  have hab : x - r / 2 ≤ x + r / 2 := (hlo.trans hhi).le
  let g := IccExtend hab (fun t ↦ f t)
  have hg : Monotone g := Monotone.IccExtend hab
    (monotoneOn_iff_monotone.mp ((hf.monotoneOn two_ne_zero).mono hIcc))
  have hgf (t : ℝ) (ht : t ∈ Icc (x - r / 2) (x + r / 2)) : g t = f t :=
    IccExtend_of_mem hab (fun t ↦ f t) ht
  refine (hg.continuousAt_iff_leftLim_eq_rightLim.2 ?_).congr <| eventually_of_mem
    (Icc_mem_nhds hlo hhi) hgf
  -- Let `δ → 0⁺` in the test inequality.
  have hle : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      9 * g (x - 65 * δ) + 16 * g (x + 2 * δ) ≤ 25 * g (x - 5 * δ) := by
    filter_upwards [Ioo_mem_nhdsGT hr130] with δ hδ
    have hsub : Icc (x - 65 * δ) (x + 20 * δ) ⊆ Icc (x - r / 2) (x + r / 2) :=
      Icc_subset_Icc (by linarith [hδ.2]) (by linarith [hδ.2])
    rw [hgf _ (hsub ⟨le_rfl, by linarith [hδ.1]⟩),
      hgf _ (hsub ⟨by linarith [hδ.1], by linarith [hδ.1]⟩),
      hgf _ (hsub ⟨by linarith [hδ.1], by linarith [hδ.1]⟩)]
    exact hf.mul_add_mul_le_mul_of_Icc_subset hδ.1 (hsub.trans hIcc)
  -- The affine maps `δ ↦ k δ`, `δ ↦ x - k δ` and `δ ↦ x + 2 δ` respect the one-sided limits.
  have hmul (k : ℝ) (hk : 0 < k) : Tendsto (fun δ : ℝ ↦ k * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [mul_zero, id] using
      TendstoNhdsWithinIoi.const_mul hk (tendsto_id (x := 𝓝[>] (0 : ℝ)))
  have hL (k : ℝ) (hk : 0 < k) : Tendsto (fun δ : ℝ ↦ x - k * δ) (𝓝[>] 0) (𝓝[<] x) := by
    have h := (Filter.map_add_left_nhdsLT (c := x) (a := -0)).le
    simpa only [Function.comp_def, ← sub_eq_add_neg, neg_zero, add_zero] using
      Tendsto.comp h (tendsto_neg_nhdsGT.comp (hmul k hk))
  have hR : Tendsto (fun δ : ℝ ↦ x + 2 * δ) (𝓝[>] 0) (𝓝[>] x) := by
    have h := (Filter.map_add_left_nhdsGT (c := x) (a := 0)).le
    simpa only [Function.comp_def, add_zero] using Tendsto.comp h (hmul 2 two_pos)
  have h := le_of_tendsto_of_tendsto
    ((((hg.tendsto_leftLim x).comp (hL 65 (by norm_num))).const_mul 9).add
      (((hg.tendsto_rightLim x).comp hR).const_mul 16))
    (((hg.tendsto_leftLim x).comp (hL 5 (by norm_num))).const_mul 25) hle
  linarith [hg.leftLim_le_rightLim (le_refl x)]

end TauCeti
