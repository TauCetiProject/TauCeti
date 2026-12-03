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
-/

public section

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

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
