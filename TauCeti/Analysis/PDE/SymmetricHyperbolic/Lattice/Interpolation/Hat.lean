/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Interpolation.Basic

/-!
# The hat-function representation and continuity of multilinear interpolation

The multilinear interpolant `interp h v` of a lattice function is a tensor product of
one-dimensional hat functions `φ t = max 0 (1 − |t|)` (`hatFunction`):

    interp h v x = Σ_k (Π_i φ (xᵢ/h − kᵢ)) • v k,

where the sum may run over any finite set of lattice points containing the vertices `j + 1_s`
of the cell of `x` (`interp_eq_sum_hatFunction`): the other terms vanish, and on the vertex
`j + 1_s` the product of hats is the weight `Π_{i ∈ s} θᵢ Π_{i ∉ s} (1 − θᵢ)`.

The identity `interp_eq_latticeHatExtension` identifies this interpolant with the general
tensor-hat extension at `x/h`. Its continuity (`continuous_interp`) follows from the locally
finite tensor-hat partition of unity; the formulas on neighbouring cells agree on their
common faces.
-/

public section

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Continuity of the interpolant.** The multilinear interpolant of any lattice function is
continuous. -/
theorem continuous_interp [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (h : ℝ) (v : (Fin n → ℤ) → E) : Continuous (interp h v) := by
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      latticeHatExtension v (fun i ↦ x i / h)) :=
    (continuous_latticeHatExtension v).comp (by fun_prop)
  exact hc.congr fun x ↦ (interp_eq_latticeHatExtension h v x).symm

end TauCeti.SymmetricHyperbolic.LatticeGrid
