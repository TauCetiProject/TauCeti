/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Overlap
import TauCeti.Analysis.SpecialFunctions.Log.SumExp.Basic

/-!
# Overlaps and the Hopfield partition function

A configuration of the Hopfield model is a family of binary spins on the sites `ι`. The
patterns `ξ` are configurations indexed by `κ`. Their overlaps with the configuration form a
Euclidean vector: the squared length of this vector determines the Boltzmann weight. We include
self-couplings in `hopfieldPartition`, the convention in which the Gaussian integral gives
exactly the partition function after division by the mass of the free Gaussian.
-/

noncomputable section

public section

open Finset Real

namespace TauCeti.Hopfield

variable {ι κ : Type*} [Fintype ι] (ξ : κ → ι → Bool)

/-- The overlaps `spinOverlap (ξ μ) x` of the configuration with the patterns, as a Euclidean
vector: the average product of the two spins over all sites. With no sites the overlap vector is
zero. -/
def overlap (x : ι → Bool) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun μ ↦ spinOverlap (ξ μ) x

@[simp]
theorem overlap_apply (x : ι → Bool) (μ : κ) : overlap ξ x μ = spinOverlap (ξ μ) x :=
  (rfl)

variable [Fintype κ] [DecidableEq ι]

/-- The partition function of the Hopfield model at inverse temperature `β`, including
self-couplings. -/
def hopfieldPartition (β : ℝ) : ℝ :=
  ∑ x : ι → Bool, exp (β * Fintype.card ι * ‖overlap ξ x‖ ^ 2 / 2)

theorem hopfieldPartition_def (β : ℝ) :
    hopfieldPartition ξ β = ∑ x : ι → Bool, exp (β * Fintype.card ι * ‖overlap ξ x‖ ^ 2 / 2) :=
  (rfl)

theorem hopfieldPartition_pos (β : ℝ) : 0 < hopfieldPartition ξ β := by
  rw [hopfieldPartition_def]
  exact univ.sum_exp_pos univ_nonempty _

end TauCeti.Hopfield
