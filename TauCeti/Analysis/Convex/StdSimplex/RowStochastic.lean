/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Matrix
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Row-stochastic matrices acting on the probability simplex

A square matrix is row-stochastic exactly when each of its rows is a point of the probability
simplex `TauCeti.simplex ι`. A matrix `Q` with rows in the simplex, square or not, sends a
probability vector `p` to the mixture `p ᵥ* Q` of its rows with weights `p`, which is again a
probability vector.

For a square `Q` this is a continuous self-map of the simplex, a nonempty compact convex set, so
by Brouwer's fixed-point theorem it has a fixed point: every row-stochastic matrix on a finite
nonempty type has a stationary distribution. No irreducibility is assumed, so the stationary
distribution need not be unique.

## Main results

* `Matrix.mem_rowStochastic_iff_forall_mem_simplex`: a real square matrix is row-stochastic
  exactly when its rows are points of the simplex.
* `Matrix.vecMul_mem_simplex`: a matrix with rows in the simplex maps the simplex into the simplex.
* `Matrix.rowStochastic.exists_stationary_distribution`: every row-stochastic matrix on a finite
  nonempty type has a stationary distribution.

The file ends with the stationary distributions of three matrices of size two.
-/

public section

open Finset TauCeti

namespace Matrix

variable {ι κ : Type*} [Fintype ι]

/-- A real square matrix is row-stochastic exactly when each of its rows is a point of the
probability simplex. -/
theorem mem_rowStochastic_iff_forall_mem_simplex [DecidableEq ι] {Q : Matrix ι ι ℝ} :
    Q ∈ rowStochastic ℝ ι ↔ ∀ i, Q i ∈ simplex ι := by
  simp only [mem_rowStochastic_iff_sum, mem_simplex_iff, forall_and]

/-- If the rows of `Q` are points of the probability simplex, then so is `p ᵥ* Q` for every point
`p` of the simplex: it is the mixture of the rows of `Q` with weights `p`. -/
theorem vecMul_mem_simplex {Q : Matrix ι κ ℝ} (hQ : ∀ i, Q i ∈ simplex κ) {p : ι → ℝ}
    (hp : p ∈ simplex ι) : p ᵥ* Q ∈ simplex κ := by
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  rw [vecMul_eq_sum]
  exact (convex_simplex κ).sum_mem (fun i _ ↦ hp0 i) hp1 fun i _ ↦ hQ i

/-- **Existence of a stationary distribution.** Every row-stochastic matrix `Q` on a finite
nonempty type has a stationary distribution: a point `p` of the probability simplex with
`p ᵥ* Q = p`. -/
theorem rowStochastic.exists_stationary_distribution [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ rowStochastic ℝ ι) : ∃ p ∈ simplex ι, p ᵥ* Q = p :=
  brouwerFixedPoint_compactConvex_continuousOn (f := fun p ↦ p ᵥ* Q) (isCompact_simplex ι)
    (convex_simplex ι) (simplex_nonempty ι) (by fun_prop)
    fun _ hp ↦ vecMul_mem_simplex (mem_rowStochastic_iff_forall_mem_simplex.1 hQ) hp

section Examples

/-! ### Examples -/

/-- Stationary distributions are left fixed vectors: `(1, 0)` is stationary for the matrix with
both rows `(1, 0)`, but multiplying it by the matrix on the left gives `(1, 1)`. -/
example : ![1, 0] ᵥ* !![1, 0; 1, 0] = (![1, 0] : Fin 2 → ℝ) ∧
    !![1, 0; 1, 0] *ᵥ ![1, 0] = (![1, 1] : Fin 2 → ℝ) := by
  constructor <;> ext i <;> fin_cases i <;> simp [vecMul, mulVec, dotProduct]

/-- Stationary distributions need not be unique: every point of the simplex is stationary for the
identity matrix. -/
example [DecidableEq ι] (p : ι → ℝ) : p ᵥ* (1 : Matrix ι ι ℝ) = p :=
  vecMul_one p

/-- The matrix that exchanges two states has the uniform distribution as its only stationary
distribution. -/
example {p : Fin 2 → ℝ} (hp : p ∈ simplex (Fin 2)) :
    p ᵥ* !![0, 1; 1, 0] = p ↔ p = ![1 / 2, 1 / 2] := by
  have hsum : p 0 + p 1 = 1 := by simpa using (mem_simplex_iff.1 hp).2
  simp only [funext_iff, Fin.forall_fin_two, vecMul, dotProduct, Fin.sum_univ_two, of_apply,
    cons_val_zero, cons_val_one, mul_zero, mul_one, zero_add, add_zero]
  exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.1]⟩,
    fun h ↦ ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩⟩

end Examples

end Matrix
