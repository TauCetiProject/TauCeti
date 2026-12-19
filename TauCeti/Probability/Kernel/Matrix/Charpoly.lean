/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Probability.Kernel.Matrix.Transition
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Charpoly.RankOne

/-!
# Characteristic polynomial identities for transition matrices

For a Markov kernel `κ` on a finite state space `S` with transition matrix `P` and any probability
measure `π` with stationary matrix `Π`, Brauer's rank-one shift identity states
`(X - 1) * (P - Π).charpoly = X * P.charpoly`.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Brauer's identity**: for a Markov kernel `κ` and any probability measure `π` (not necessarily
stationary), `(X - 1) * χ_{P - Π} = X * χ_P`. -/
theorem charpoly_transitionMatrix_sub_stationaryMatrix (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) [IsProbabilityMeasure π] :
    (X - 1) * (κ.transitionMatrix - π.stationaryMatrix).charpoly =
      X * κ.transitionMatrix.charpoly := by
  set u : S → ℝ := fun _ ↦ 1
  set v : S → ℝ := fun y ↦ -π.real {y}
  have hu : κ.transitionMatrix *ᵥ u = (1 : ℝ) • u := by simp [u]
  have hsub : κ.transitionMatrix - π.stationaryMatrix =
      κ.transitionMatrix + Matrix.vecMulVec u v := by
    ext x y
    simp [u, v, Matrix.vecMulVec_apply, sub_eq_add_neg]
  have hdot : v ⬝ᵥ u = -1 := by simp [dotProduct, u, v, Finset.sum_neg_distrib]
  have h := Matrix.charpoly_add_vecMulVec_of_mulVec_eq_smul hu v
  rw [← hsub, hdot, add_neg_cancel, map_one, C_0, sub_zero] at h
  exact h

/-- Complexified **Brauer's identity**: for a Markov kernel `κ` and any probability measure `π`,
`(X - 1) * χ_{(P - Π)_ℂ} = X * χ_{P_ℂ}`. -/
theorem charpoly_map_transitionMatrix_sub_stationaryMatrix (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) [IsProbabilityMeasure π] :
    (X - 1) * ((κ.transitionMatrix - π.stationaryMatrix).map (algebraMap ℝ ℂ)).charpoly =
      X * (κ.transitionMatrix.map (algebraMap ℝ ℂ)).charpoly := by
  have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ))
    (charpoly_transitionMatrix_sub_stationaryMatrix κ π)
  simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    ← Matrix.charpoly_map] using hmap

/-- For a Markov kernel `κ` and any probability measure `π`, the complex characteristic roots of
`P - Π` are `0` together with the complex characteristic roots of `P` with one copy of `1`
removed. -/
theorem roots_charpoly_transitionMatrix_sub_stationaryMatrix (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) [IsProbabilityMeasure π] :
    ((κ.transitionMatrix - π.stationaryMatrix).charpoly.map (algebraMap ℝ ℂ)).roots =
      0 ::ₘ (κ.transitionMatrix.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1 := by
  have hr := congrArg Polynomial.roots (charpoly_map_transitionMatrix_sub_stationaryMatrix κ π)
  have hne₁ : (X - 1 : ℂ[X]) *
      ((κ.transitionMatrix - π.stationaryMatrix).map (algebraMap ℝ ℂ)).charpoly ≠ 0 :=
    mul_ne_zero (monic_X_sub_C (1 : ℂ)).ne_zero (Matrix.charpoly_monic _).ne_zero
  have hne₂ : (X : ℂ[X]) * (κ.transitionMatrix.map (algebraMap ℝ ℂ)).charpoly ≠ 0 :=
    mul_ne_zero X_ne_zero (Matrix.charpoly_monic _).ne_zero
  rw [roots_mul hne₁, roots_mul hne₂] at hr
  simp only [← map_one C, roots_X_sub_C, roots_X, Multiset.singleton_add,
    Matrix.charpoly_map] at hr
  simpa [Multiset.erase_cons_head, Multiset.erase_cons_tail _ (zero_ne_one (α := ℂ))] using
    congrArg (fun s : Multiset ℂ ↦ s.erase 1) hr

end ProbabilityTheory.Kernel
