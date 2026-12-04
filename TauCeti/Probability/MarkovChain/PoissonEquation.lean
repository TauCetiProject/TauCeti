/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.MarkovChain.FundamentalMatrix

/-!
# The Poisson equation for a finite Markov chain

`ProbabilityTheory.Kernel.poisson_iff` states that for a finite irreducible Markov chain with
stationary law `π`, the solutions of `g - P g = f - E_π f` are exactly `Z f + c`, where `Z` is
the fundamental matrix and `c` is constant. A solution `g` is used in MCMC asymptotic-variance
formulas and central limit theorems.

`ProbabilityTheory.Kernel.exists_sub_transitionMatrix_mulVec_eq_iff` gives the solvability
criterion for any finite invariant measure `π` with `1 - P + Π` invertible:
`g - P g = h` has a solution if and only if `∫ x, h x ∂π = 0`.
-/

public section

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The finite-state Poisson equation `g - P g = h` is solvable exactly when `h` has
zero integral under the finite invariant measure `π`, provided `1 - P + Π` is invertible.
This includes unnormalized and zero invariant measures. The identity
`one_sub_transitionMatrix_mul_fundamentalMatrix` does not cover them: for a one-state identity
kernel and mass two, `1 - P` is zero but `1 - Π` is not. Instead, the fundamental matrix still
gives a solution on zero-integral inputs because the stationary correction vanishes there;
this only requires invariance, not stochasticity.
For an irreducible Markov kernel and a nonzero finite measure, invertibility follows from
`isUnit_one_sub_transitionMatrix_add_stationaryMatrix`. -/
-- Not a simp lemma: the measure `π` cannot be inferred from the solvability proposition.
theorem exists_sub_transitionMatrix_mulVec_eq_iff (κ : Kernel S S) {π : Measure S}
    [IsFiniteMeasure π] (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) {h : S → ℝ} :
    (∃ g : S → ℝ, g - κ.transitionMatrix *ᵥ g = h) ↔ (∫ x, h x ∂π) = 0 := by
  rw [← π.stationaryMatrix_mulVec_eq_zero_iff]
  refine ⟨?_, fun hhzero => ?_⟩
  · rintro ⟨g, rfl⟩
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hπ.stationaryMatrix_mul_transitionMatrix, sub_self]
  · let A := 1 - κ.transitionMatrix + π.stationaryMatrix
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
    have hstat : π.real Set.univ • (π.stationaryMatrix * A⁻¹) = π.stationaryMatrix := by
      rw [← Matrix.smul_mul, ← Measure.stationaryMatrix_mul_stationaryMatrix]
      rw [← hπ.stationaryMatrix_mul_one_sub_transitionMatrix_add_stationaryMatrix,
        Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
    have hgzero : π.stationaryMatrix *ᵥ (A⁻¹ *ᵥ h) = 0 := by
      have hzero : π.real Set.univ • (π.stationaryMatrix *ᵥ (A⁻¹ *ᵥ h)) = 0 := by
        rw [Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, hstat, hhzero]
      -- At zero total mass, the matrix identity itself gives `Π = 0`.
      rcases smul_eq_zero.mp hzero with hmass | hz
      · rw [hmass, zero_smul] at hstat
        rw [← hstat, Matrix.zero_mulVec]
      · exact hz
    refine ⟨κ.fundamentalMatrix π *ᵥ h, ?_⟩
    have hsolve := congrArg (· *ᵥ h) (Matrix.mul_nonsing_inv A hdet)
    simpa only [← Matrix.mulVec_mulVec, A, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      fundamentalMatrix_def, hhzero, hgzero, sub_zero, add_zero] using hsolve

/-- For an irreducible Markov kernel `κ` with stationary probability measure `π`, the solutions
of `g - P g = f - E_π f` are exactly the functions `Z f + c`, where `Z` is the fundamental
matrix and `c` is constant. -/
theorem poisson_iff (κ : Kernel S S) [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (f g : S → ℝ) :
    (∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - ∫ y, f y ∂π) ↔
      ∃ c : ℝ, g = κ.fundamentalMatrix π *ᵥ f + (fun _ => c) := by
  have hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix) :=
    isUnit_one_sub_transitionMatrix_add_stationaryMatrix π
  have hsolve (x : S) :
      (κ.fundamentalMatrix π *ᵥ f) x -
          (κ.transitionMatrix *ᵥ (κ.fundamentalMatrix π *ᵥ f)) x =
        f x - ∫ y, f y ∂π := by
    simpa only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Measure.stationaryMatrix_mulVec, Pi.sub_apply] using
      congrArg (fun M => (M *ᵥ f) x) (one_sub_transitionMatrix_mul_fundamentalMatrix hπ hA)
  constructor
  · intro hg
    have hfixed :
        κ.transitionMatrix *ᵥ (g - κ.fundamentalMatrix π *ᵥ f) =
          g - κ.fundamentalMatrix π *ᵥ f := by
      funext x
      simp only [Matrix.mulVec_sub, Pi.sub_apply]
      linarith only [hg x, hsolve x]
    obtain ⟨c, hc⟩ := transitionMatrix_mulVec_eq_self_iff.mp hfixed
    exact ⟨c, sub_eq_iff_eq_add'.mp hc⟩
  · rintro ⟨c, rfl⟩ x
    simp only [Matrix.mulVec_add, transitionMatrix_mulVec_const, Pi.add_apply]
    linarith only [hsolve x]

end ProbabilityTheory.Kernel
