/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.ModularForms.ParabolicFundamentalModes.Core
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.ExistUnique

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

variable {ι : Type*} [Fintype ι]

/-- First-order phase vector field associated to the fixed-height second-order mode equation. -/
def parabolicPhaseField (k y : ℝ) (B : Block ι)
    (uv : (ι → ℂ) × (ι → ℂ)) : (ι → ℂ) × (ι → ℂ) :=
  (uv.2, -(k / y) • uv.2 - (2 * Real.pi * k / y) • Matrix.mulVec B uv.1 +
    (4 * Real.pi ^ 2) • Matrix.mulVec (B * B) uv.1)

@[simp]
theorem parabolicPhaseField_fst (k y : ℝ) (B : Block ι) (uv : (ι → ℂ) × (ι → ℂ)) :
    (parabolicPhaseField k y B uv).1 = uv.2 := (rfl)

@[simp]
theorem parabolicPhaseField_snd (k y : ℝ) (B : Block ι) (uv : (ι → ℂ) × (ι → ℂ)) :
    (parabolicPhaseField k y B uv).2 = -(k / y) • uv.2 - (2 * Real.pi * k / y) •
      Matrix.mulVec B uv.1 + (4 * Real.pi ^ 2) • Matrix.mulVec (B * B) uv.1 := (rfl)

/-- If a vector function has derivative `f' y` and `f'` has derivative `f''` at the height `y`,
and these satisfy the mode equation there, then the phase pair `(f, f')` has derivative given
by the phase vector field at `y`. -/
theorem hasDerivAt_phase_of_vectorModeODE {k y : ℝ} {B : Block ι}
    {f f' : ℝ → (ι → ℂ)} {f'' : ι → ℂ}
    (hf : HasDerivAt f (f' y) y) (hf' : HasDerivAt f' f'' y)
    (hode : vectorModeODE k y B (f y) (f' y) f'' = 0) :
    HasDerivAt (fun t ↦ (f t, f' t)) (parabolicPhaseField k y B (f y, f' y)) y := by
  have hsecond : f'' = (parabolicPhaseField k y B (f y, f' y)).2 := by
    ext i
    have hi := congrFun hode i
    simp only [parabolicPhaseField_snd, vectorModeODE_def, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.zero_apply, Pi.neg_apply, neg_smul] at hi ⊢
    linear_combination hi
  exact (hf.prodMk hf').congr_deriv (Prod.ext rfl hsecond)

/-- The phase field is continuously differentiable at every nonzero time. -/
private theorem contDiffAt_parabolicPhaseField (k : ℝ) (B : Block ι)
    (p : ℝ × ((ι → ℂ) × (ι → ℂ))) (hp : p.1 ≠ 0) :
    ContDiffAt ℝ 1 (fun q : ℝ × ((ι → ℂ) × (ι → ℂ)) ↦
      parabolicPhaseField k q.1 B q.2) p := by
  have ht : ContDiffAt ℝ 1 Prod.fst p := contDiff_fst.contDiffAt
  have hf : ContDiffAt ℝ 1 (fun q ↦ q.2.1) p := (contDiff_fst.comp contDiff_snd).contDiffAt
  have hg : ContDiffAt ℝ 1 (fun q ↦ q.2.2) p := (contDiff_snd.comp contDiff_snd).contDiffAt
  have hmul (A : Block ι) : ContDiffAt ℝ 1 (fun q ↦ A.mulVec q.2.1) p := by
    exact ((Matrix.mulVecLin A).restrictScalars ℝ).toContinuousLinearMap.contDiff.contDiffAt.comp
      p hf
  unfold parabolicPhaseField
  exact hg.prodMk (((((contDiffAt_const.div ht hp).neg).smul hg).sub
    ((contDiffAt_const.div ht hp).smul (hmul B))).add
    ((hmul (B * B)).const_smul (4 * Real.pi ^ 2)))

/-- Two phase trajectories on positive heights that agree at a positive base height agree at every
positive height. -/
theorem phase_solution_unique_of_eq (k : ℝ) (B : Block ι)
    {u v : ℝ → (ι → ℂ) × (ι → ℂ)}
    (hu : ∀ y, 0 < y → HasDerivAt u (parabolicPhaseField k y B (u y)) y)
    (hv : ∀ y, 0 < y → HasDerivAt v (parabolicPhaseField k y B (v y)) y)
    {y₀ : ℝ} (hy₀ : 0 < y₀) (h₀ : u y₀ = v y₀) {y : ℝ} (hy : 0 < y) : u y = v y := by
  exact ((convex_Ioi (0 : ℝ)).isPreconnected.ode_eqOn_of_contDiffAt
    (V := fun p ↦ parabolicPhaseField k p.1 B p.2)
    (fun t ht ↦ contDiffAt_parabolicPhaseField k B (t, u t) (ne_of_gt ht))
    (mem_Ioi.mpr hy₀) h₀
    (fun t ht ↦ (hu t ht).hasDerivWithinAt)
    (fun t ht ↦ (hv t ht).hasDerivWithinAt)) hy

variable [DecidableEq ι]

/-- Under the nilpotence bound, every twice differentiable solution of the mode equation on
positive heights is the normalized vector solution whose coefficients are recovered from its
height-one Cauchy data. -/
theorem eq_normalizedVectorSolution_of_vectorModeODE (k : ℝ) (β : ℂ) (N : Block ι)
    (ell : ℕ) (hN : N ^ ell = 0) {f f' f'' : ℝ → (ι → ℂ)}
    (hf : ∀ y, 0 < y → HasDerivAt f (f' y) y)
    (hf' : ∀ y, 0 < y → HasDerivAt f' (f'' y) y)
    (hode : ∀ y, 0 < y → vectorModeODE k y (exponentBlock β N)
      (f y) (f' y) (f'' y) = 0) :
    ∀ y, 0 < y → (f y, f' y) =
      (normalizedVectorSolution k β N ell
        (normalizedHeightOneVectorCoefficients k β N ell (f 1, f' 1)).1
        (normalizedHeightOneVectorCoefficients k β N ell (f 1, f' 1)).2 y,
      normalizedVectorSolutionDeriv k β N ell
        (normalizedHeightOneVectorCoefficients k β N ell (f 1, f' 1)).1
        (normalizedHeightOneVectorCoefficients k β N ell (f 1, f' 1)).2 y) := by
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
      (hasDerivAt_normalizedVectorSolution k β N ell ab.1 ab.2 hy)
      (hasDerivAt_normalizedVectorSolutionDeriv k β N ell ab.1 ab.2 hy hN)
      (vectorModeODE_normalizedVectorSolution_eq_zero k β N ell ab.1 ab.2 hy hN)
  have hnormalized₁ : (normalizedVectorSolution k β N ell ab.1 ab.2 1,
      normalizedVectorSolutionDeriv k β N ell ab.1 ab.2 1) = (f 1, f' 1) := by
    simpa only [normalizedHeightOneVectorInitialDataEquiv_apply,
      normalizedHeightOneVectorInitialDataEquiv_symm_apply,
      normalizedHeightOneVectorInitialData_apply, ab] using
      (normalizedHeightOneVectorInitialDataEquiv k β N ell hN).apply_symm_apply (f 1, f' 1)
  intro y hy
  exact phase_solution_unique_of_eq k (exponentBlock β N) hphase hnormalized
    zero_lt_one hnormalized₁.symm hy

end ParabolicFundamentalModes
end TauCeti
