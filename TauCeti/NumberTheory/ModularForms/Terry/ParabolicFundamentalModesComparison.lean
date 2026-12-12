/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import TauCeti.NumberTheory.ModularForms.Terry.ParabolicFundamentalModesCore
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Phase-field comparison for normalized parabolic modes

This file turns the second-order vector equation into a first-order phase flow and applies the
native ODE uniqueness theorem to the normalized fundamental modes.
-/

public section

noncomputable section

open scoped Interval
open MeasureTheory Set

namespace TauCeti
namespace ParabolicFundamentalModes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- First-order phase vector field associated to the fixed-height second-order mode equation. -/
def parabolicPhaseField (k y : ℝ) (B : Block ι)
    (uv : (ι → ℂ) × (ι → ℂ)) : (ι → ℂ) × (ι → ℂ) :=
  (uv.2, -(k / y) • uv.2 - (2 * Real.pi * k / y) • Matrix.mulVec B uv.1 +
    (4 * Real.pi ^ 2) • Matrix.mulVec (B * B) uv.1)

omit [DecidableEq ι] in
/-- A twice differentiable vector solution gives an integral curve of the phase vector field. -/
theorem hasDerivAt_phase_of_vectorModeODE {k y : ℝ} {B : Block ι}
    {f f' : ℝ → (ι → ℂ)} {f'' : ι → ℂ}
    (hf : HasVectorDerivAt f (f' y) y) (hf' : HasVectorDerivAt f' f'' y)
    (hode : vectorModeODE k y B (f y) (f' y) f'' = 0) :
    HasDerivAt (fun t ↦ (f t, f' t)) (parabolicPhaseField k y B (f y, f' y)) y := by
  have hsecond : f'' = (parabolicPhaseField k y B (f y, f' y)).2 := by
    ext i
    have hi := congrFun hode i
    simp only [parabolicPhaseField, vectorModeODE, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, Pi.neg_apply, neg_smul] at hi ⊢
    linear_combination hi
  exact ((hasDerivAt_pi.mpr hf).prodMk (hasDerivAt_pi.mpr hf')).congr_deriv
    (Prod.ext rfl hsecond)

open scoped Matrix.Norms.Operator in
/-- A uniform phase-field norm bound on heights bounded below by `a`. -/
theorem norm_parabolicPhaseField_le (k : ℝ) (B : Block ι) {a t : ℝ}
    (ha : 0 < a) (hat : a ≤ t) (uv : (ι → ℂ) × (ι → ℂ)) :
    ‖parabolicPhaseField k t B uv‖ ≤
      (1 + |k| / a + (2 * Real.pi * |k| / a) * ‖B‖ +
        (4 * Real.pi ^ 2) * ‖B * B‖) * ‖uv‖ := by
  have ht : 0 < t := ha.trans_le hat
  have hdiv : |k / t| ≤ |k| / a := by
    rw [abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_left (abs_nonneg k) ha hat
  have hdiv₂ : |2 * Real.pi * k / t| ≤ 2 * Real.pi * |k| / a := by
    rw [show 2 * Real.pi * k / t = (2 * Real.pi) * (k / t) by ring, abs_mul,
      abs_of_nonneg (by positivity)]
    calc
      2 * Real.pi * |k / t| ≤ 2 * Real.pi * (|k| / a) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 2 * Real.pi * |k| / a := by ring
  have hfst : ‖uv.1‖ ≤ ‖uv‖ := by simp [Prod.norm_def]
  have hsnd : ‖uv.2‖ ≤ ‖uv‖ := by simp [Prod.norm_def]
  have hB := Matrix.linfty_opNorm_mulVec B uv.1
  have hB₂ := Matrix.linfty_opNorm_mulVec (B * B) uv.1
  have hmB : ‖Matrix.mulVec B uv.1‖ ≤ ‖B‖ * ‖uv‖ :=
    hB.trans (mul_le_mul_of_nonneg_left hfst (norm_nonneg B))
  have hmB₂ : ‖Matrix.mulVec (B * B) uv.1‖ ≤ ‖B * B‖ * ‖uv‖ :=
    hB₂.trans (mul_le_mul_of_nonneg_left hfst (norm_nonneg (B * B)))
  have h₁ : |k / t| * ‖uv.2‖ ≤ (|k| / a) * ‖uv‖ :=
    mul_le_mul hdiv hsnd (norm_nonneg _) (by positivity)
  have h₂ : |2 * Real.pi * k / t| * ‖Matrix.mulVec B uv.1‖ ≤
      (2 * Real.pi * |k| / a) * (‖B‖ * ‖uv‖) :=
    mul_le_mul hdiv₂ hmB (norm_nonneg _) (by positivity)
  have h₃ : |4 * Real.pi ^ 2| * ‖Matrix.mulVec (B * B) uv.1‖ ≤
      (4 * Real.pi ^ 2) * (‖B * B‖ * ‖uv‖) := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hmB₂ (by positivity)
  have hsecond : ‖(parabolicPhaseField k t B uv).2‖ ≤
      (|k| / a + (2 * Real.pi * |k| / a) * ‖B‖ +
        (4 * Real.pi ^ 2) * ‖B * B‖) * ‖uv‖ := by
    simp only [parabolicPhaseField]
    calc
      ‖-(k / t) • uv.2 - (2 * Real.pi * k / t) • Matrix.mulVec B uv.1 +
          (4 * Real.pi ^ 2) • Matrix.mulVec (B * B) uv.1‖ ≤
          (‖-(k / t) • uv.2‖ + ‖(2 * Real.pi * k / t) • Matrix.mulVec B uv.1‖) +
            ‖(4 * Real.pi ^ 2) • Matrix.mulVec (B * B) uv.1‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ (|k| / a + (2 * Real.pi * |k| / a) * ‖B‖ +
          (4 * Real.pi ^ 2) * ‖B * B‖) * ‖uv‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_neg]
        rw [abs_of_nonneg (show 0 ≤ 4 * Real.pi ^ 2 by positivity)]
        nlinarith [h₁, h₂, h₃]
  have hC : 0 ≤ |k| / a + (2 * Real.pi * |k| / a) * ‖B‖ +
      (4 * Real.pi ^ 2) * ‖B * B‖ := by positivity
  rw [Prod.norm_def]
  apply max_le
  · change ‖uv.2‖ ≤ _
    exact hsnd.trans (by nlinarith [norm_nonneg uv])
  · exact hsecond.trans (by nlinarith [norm_nonneg uv])

omit [DecidableEq ι] in
open scoped Matrix.Norms.Operator in
/-- On every positive half-line the phase field has one uniform Lipschitz constant. -/
theorem exists_lipschitzWith_parabolicPhaseField (k : ℝ) (B : Block ι) {r : ℝ}
    (hr : 0 < r) : ∃ K : NNReal, ∀ t, r ≤ t → LipschitzWith K (parabolicPhaseField k t B) := by
  classical
  let C := 1 + |k| / r + (2 * Real.pi * |k| / r) * ‖B‖ +
    (4 * Real.pi ^ 2) * ‖B * B‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨⟨C, hC⟩, fun t hat ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hlinear : parabolicPhaseField k t B x - parabolicPhaseField k t B y =
      parabolicPhaseField k t B (x - y) := by
    apply Prod.ext
    · rfl
    · change
        (-(k / t) • x.2 - (2 * Real.pi * k / t) • Matrix.mulVec B x.1 +
          (4 * Real.pi ^ 2) • Matrix.mulVec (B * B) x.1) -
        (-(k / t) • y.2 - (2 * Real.pi * k / t) • Matrix.mulVec B y.1 +
          (4 * Real.pi ^ 2) • Matrix.mulVec (B * B) y.1) = -(k / t) • (x.2 - y.2) -
        (2 * Real.pi * k / t) • Matrix.mulVec B (x.1 - y.1) +
        (4 * Real.pi ^ 2) • Matrix.mulVec (B * B) (x.1 - y.1)
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, smul_sub, smul_sub, smul_sub]
      abel
  rw [dist_eq_norm, dist_eq_norm, hlinear]
  exact norm_parabolicPhaseField_le k B hr hat (x - y)

omit [DecidableEq ι] in
/-- Two positive-height phase trajectories that agree at height one agree everywhere. -/
theorem phase_solution_unique_of_eq_one (k : ℝ) (B : Block ι)
    {u v : ℝ → (ι → ℂ) × (ι → ℂ)}
    (hu : ∀ y, 0 < y → HasDerivAt u (parabolicPhaseField k y B (u y)) y)
    (hv : ∀ y, 0 < y → HasDerivAt v (parabolicPhaseField k y B (v y)) y)
    (h₁ : u 1 = v 1) {y : ℝ} (hy : 0 < y) : u y = v y := by
  let a := min y 1 / 2
  let b := max y 1 + 1
  have hmin : 0 < min y 1 := lt_min hy zero_lt_one
  have ha : 0 < a := by dsimp [a]; positivity
  have hay : a < y := by
    exact (show min y 1 / 2 < y from (half_lt_self hmin).trans_le (min_le_left y 1))
  have ha₁ : a < 1 := by
    exact (show min y 1 / 2 < 1 from (half_lt_self hmin).trans_le (min_le_right y 1))
  have hyb : y < b := by dsimp [b]; nlinarith [le_max_left y 1]
  have h₁b : 1 < b := by dsimp [b]; nlinarith [le_max_right y 1]
  obtain ⟨K, hK⟩ := exists_lipschitzWith_parabolicPhaseField k B ha
  have huniq := ODE_solution_unique_of_mem_Icc
    (s := fun _ ↦ Set.univ) (v := fun t ↦ parabolicPhaseField k t B) (K := K)
    (fun t ht ↦ (hK t (le_of_lt ht.1)).lipschitzOnWith)
    (show (1 : ℝ) ∈ Ioo a b from ⟨ha₁, h₁b⟩)
    (fun t ht ↦ (hu t (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hu t (ha.trans ht.1)) (fun _ _ ↦ Set.mem_univ _)
    (fun t ht ↦ (hv t (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hv t (ha.trans ht.1)) (fun _ _ ↦ Set.mem_univ _) h₁
  exact huniq ⟨hay.le, hyb.le⟩

/-- Every positive-height solution is recovered from its height-one Cauchy data. -/
theorem eq_normalizedVectorSolution_of_vectorModeODE (k : ℝ) (β : ℂ) (N : Block ι)
    (ell : ℕ) (hN : N ^ ell = 0) {f f' f'' : ℝ → (ι → ℂ)}
    (hf : ∀ y, 0 < y → HasVectorDerivAt f (f' y) y)
    (hf' : ∀ y, 0 < y → HasVectorDerivAt f' (f'' y) y)
    (hode : ∀ y, 0 < y → vectorModeODE k y (exponentBlock β N)
      (f y) (f' y) (f'' y) = 0) :
    let ab := normalizedHeightOneVectorCoefficients k β N ell (f 1, f' 1)
    ∀ y, 0 < y → (f y, f' y) =
      (normalizedVectorSolution k β N ell ab.1 ab.2 y,
        normalizedVectorSolutionDeriv k β N ell ab.1 ab.2 y) := by
  dsimp only
  let ab := normalizedHeightOneVectorCoefficients k β N ell (f 1, f' 1)
  have hphase : ∀ y, 0 < y → HasDerivAt (fun t ↦ (f t, f' t))
      (parabolicPhaseField k y (exponentBlock β N) (f y, f' y)) y := by
    exact fun y hy ↦ hasDerivAt_phase_of_vectorModeODE (hf y hy) (hf' y hy) (hode y hy)
  have hnormalized : ∀ y, 0 < y →
      HasDerivAt
        (fun t ↦ (normalizedVectorSolution k β N ell ab.1 ab.2 t,
          normalizedVectorSolutionDeriv k β N ell ab.1 ab.2 t))
        (parabolicPhaseField k y (exponentBlock β N)
          (normalizedVectorSolution k β N ell ab.1 ab.2 y,
            normalizedVectorSolutionDeriv k β N ell ab.1 ab.2 y)) y := by
    intro y hy
    exact hasDerivAt_phase_of_vectorModeODE
      (hasVectorDerivAt_normalizedVectorSolution k β N ell ab.1 ab.2 hy)
      (hasVectorDerivAt_normalizedVectorSolutionDeriv k β N ell ab.1 ab.2 hy hN)
      (vectorModeODE_normalizedVectorSolution_eq_zero k β N ell ab.1 ab.2 hy hN)
  have hnormalized₁ : (normalizedVectorSolution k β N ell ab.1 ab.2 1,
      normalizedVectorSolutionDeriv k β N ell ab.1 ab.2 1) = (f 1, f' 1) := by
    simpa [ab, normalizedVectorSolution, normalizedVectorSolutionDeriv,
      normalizedHeightOneVectorInitialData] using
      (normalizedHeightOneVectorCoefficients_rightInverse k β N ell hN (f 1, f' 1))
  intro y hy
  exact phase_solution_unique_of_eq_one k (exponentBlock β N) hphase hnormalized
    hnormalized₁.symm hy

end ParabolicFundamentalModes
end TauCeti
