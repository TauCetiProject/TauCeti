/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Probability.MarkovChain.MetricPoincare.Basic
import TauCeti.Analysis.Convex.DoublyStochasticMatrix

/-!
# The kernel of a law on permutations

A probability `μ` on the permutations of a finite set `V` defines a Markov chain on `V`, whose step
from `x` goes to `σ x` for a permutation `σ` drawn from `μ`. Its transition matrix is
`Σ_σ μ σ • σ.permMatrix ℝ`, which is doubly stochastic. This file defines this matrix, and shows
that the energy of two maps along it is the average over `μ` of the energies along the permutations.

## Main definitions

* `TauCeti.permKernel μ`: the matrix `Σ_σ μ σ • σ.permMatrix ℝ`.

## Main results

* `Matrix.kernelEnergy_permMatrix`: the energy along a permutation matrix.
* `TauCeti.permKernel_mem_doublyStochastic`: the kernel of a probability is doubly stochastic.
* `TauCeti.kernelEnergy_permKernel`: the energy along `permKernel μ` as an average over `μ`.

## References

* M. Mendel and A. Naor, *Nonlinear spectral calculus and super-expanders*, Publ. Math. IHÉS 119
  (2014), 1--95.
-/

public section

noncomputable section

open Equiv Finset Matrix

variable {V X : Type*} [Fintype V] [DecidableEq V]

namespace Matrix

/-- The energy along a permutation matrix is the weighted sum of the kernel over the pairs
`(x, σ x)`. -/
theorem kernelEnergy_permMatrix (σ : Perm V) (π : V → ℝ) (K : X → X → ℝ) (f g : V → X) :
    (σ.permMatrix ℝ).kernelEnergy π K f g = ∑ x, π x * K (f x) (g (σ x)) := by
  simp [kernelEnergy_def, PEquiv.toMatrix_apply]

end Matrix

namespace TauCeti

/-- The kernel `Σ_σ μ σ • σ.permMatrix ℝ` of a weight `μ` on the permutations of `V`. If `μ` is a
probability, its entry at `(x, y)` is the probability that `σ x = y`. -/
def permKernel (μ : Perm V → ℝ) : Matrix V V ℝ := ∑ σ, μ σ • σ.permMatrix ℝ

/-- The defining formula of the kernel of a law on permutations. -/
theorem permKernel_def (μ : Perm V → ℝ) : permKernel μ = ∑ σ, μ σ • σ.permMatrix ℝ := (rfl)

/-- The entry of `permKernel μ` at `(x, y)` is the mass of the permutations with `σ x = y`. -/
theorem permKernel_apply (μ : Perm V → ℝ) (x y : V) :
    permKernel μ x y = ∑ σ with σ x = y, μ σ := by
  simp [permKernel_def, Matrix.sum_apply, PEquiv.toMatrix_apply, Finset.sum_filter]

/-- The kernel of a probability on permutations is doubly stochastic. -/
theorem permKernel_mem_doublyStochastic {μ : Perm V → ℝ} (hμ : ∀ σ, 0 ≤ μ σ)
    (hμ1 : ∑ σ, μ σ = 1) : permKernel μ ∈ doublyStochastic ℝ V :=
  sum_smul_permMatrix_mem_doublyStochastic (fun σ _ => hμ σ) hμ1

/-- The energy along `permKernel μ` is the average over `μ` of the energies along the
permutations. -/
theorem kernelEnergy_permKernel (μ : Perm V → ℝ) (π : V → ℝ) (K : X → X → ℝ) (f g : V → X) :
    (permKernel μ).kernelEnergy π K f g =
      ∑ σ, μ σ * (σ.permMatrix ℝ).kernelEnergy π K f g := by
  simp only [kernelEnergy_def, permKernel_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => by ring

end TauCeti
