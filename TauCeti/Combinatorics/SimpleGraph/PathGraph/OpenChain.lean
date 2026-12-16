/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum

/-!
# The finite open tight-binding chain: observables and fundamental mode

This file defines the finite open tight-binding chain on `ℓ²(Fin N)`:
- `TauCeti.openChainAdj N` : the real adjacency matrix `A(P_N)` of the `N`-vertex path graph.
- `TauCeti.openHamiltonian t N` : the tight-binding Hamiltonian `H = -t · A(P_N)`.
- `TauCeti.positionOp a N` : the diagonal position observable `(X ψ)_i = a (i + 1) ψ_i`.
- `TauCeti.expectation A ψ` and `TauCeti.variance A ψ` : quantum expectation and variance.
- `TauCeti.modeOneState d` : the normalized fundamental transport mode `pathSinVec d 1`.

It proves symmetry (`IsHermitian`) of `openChainAdj`, `openHamiltonian`, and `positionOp`, and
the golden-ratio identity `2 * cos (π / 5) = φ` for the `N = 4` chain.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.4,
  p. 9.
-/

public section

open Matrix Real
open scoped InnerProductSpace

namespace TauCeti

/-- The real adjacency matrix `A(P_N)` of the open `N`-site chain on `ℓ²(Fin N)`. -/
noncomputable def openChainAdj (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  letI := Classical.decRel (SimpleGraph.pathGraph N).Adj
  (SimpleGraph.pathGraph N).adjMatrix ℝ

/-- The open tight-binding Hamiltonian `H = -t · A(P_N)` with hopping amplitude `t`. -/
noncomputable def openHamiltonian (t : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (-t) • openChainAdj N

/-- Position observable `X` on `ℓ²(Fin N)` with lattice spacing `a`: `(X ψ)_i = a (i + 1) ψ_i`. -/
noncomputable def positionOp (a : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i : Fin N => a * ((i : ℝ) + 1)

/-- Expectation value `⟨ψ, A ψ⟩` of an observable `A` in a state `ψ : EuclideanSpace ℝ (Fin N)`. -/
noncomputable def expectation {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (ψ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ⟪ψ, WithLp.toLp 2 (A *ᵥ ψ.ofLp)⟫_ℝ

/-- Variance `⟨ψ, A² ψ⟩ - ⟨ψ, A ψ⟩²` of an observable `A` in a state `ψ`. -/
noncomputable def variance {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (ψ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  expectation (A ^ 2) ψ - (expectation A ψ) ^ 2

/-- Normalized fundamental transport mode `pathSinVec d 1` on the `d`-site open chain. -/
noncomputable def modeOneState (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (‖WithLp.toLp 2 (pathSinVec d 1)‖⁻¹ : ℝ) • WithLp.toLp 2 (pathSinVec d 1)

/-- `H = -t · A(P_N)`. -/
theorem openHamiltonian_def (t : ℝ) (N : ℕ) : openHamiltonian t N = (-t) • openChainAdj N :=
  (rfl)

/-- The entries of the position observable: `a (i + 1)` on the diagonal, `0` off it. -/
theorem positionOp_apply (a : ℝ) (N : ℕ) (i j : Fin N) :
    positionOp a N i j = if i = j then a * ((i : ℝ) + 1) else 0 := by
  simp [positionOp, Matrix.diagonal_apply]

/-- `⟨ψ, A ψ⟩`. -/
theorem expectation_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (ψ : EuclideanSpace ℝ (Fin N)) :
    expectation A ψ = ⟪ψ, WithLp.toLp 2 (A *ᵥ ψ.ofLp)⟫_ℝ :=
  (rfl)

/-- `⟨ψ, A² ψ⟩ - ⟨ψ, A ψ⟩²`. -/
theorem variance_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (ψ : EuclideanSpace ℝ (Fin N)) :
    variance A ψ = expectation (A ^ 2) ψ - (expectation A ψ) ^ 2 :=
  (rfl)

/-- The adjacency matrix `openChainAdj N` is symmetric (`IsHermitian`). -/
theorem openChainAdj_isHermitian (N : ℕ) : (openChainAdj N).IsHermitian := by
  let _ := Classical.decRel (SimpleGraph.pathGraph N).Adj
  exact (SimpleGraph.pathGraph N).isHermitian_adjMatrix ℝ

/-- The open tight-binding Hamiltonian `openHamiltonian t N` is symmetric (`IsHermitian`). -/
theorem openHamiltonian_isHermitian (t : ℝ) (N : ℕ) : (openHamiltonian t N).IsHermitian := by
  unfold openHamiltonian
  exact (openChainAdj_isHermitian N).smul (IsSelfAdjoint.all (-t))

/-- The position observable `positionOp a N` is symmetric (`IsHermitian`). -/
theorem positionOp_isHermitian (a : ℝ) (N : ℕ) : (positionOp a N).IsHermitian := by
  unfold positionOp
  exact Matrix.isHermitian_diagonal _

/-- At `N = 4`, the fundamental cosine factor `2 cos (π / 5)` equals the golden ratio `φ`. -/
theorem two_mul_cos_pi_div_five_eq_goldenRatio :
    2 * Real.cos (Real.pi / 5) = Real.goldenRatio := by
  rw [Real.goldenRatio]
  norm_num [Real.cos_pi_div_five]
  ring

end TauCeti
