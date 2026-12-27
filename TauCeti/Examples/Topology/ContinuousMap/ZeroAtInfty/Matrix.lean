/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Diagonal
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Matrix.Reindex
import Mathlib.Data.Matrix.Reflection

/-!
# Reindexing and diagonal operators on model spaces: worked examples

* The cyclic permutation `0 ↦ 1 ↦ 2 ↦ 0` of three coordinates. Reindexing along it sends
  `single 0 1` to `single 1 1`, and its output-first matrix has the entries `1` at `(1, 0)`,
  `(2, 1)` and `(0, 2)`. The transposed matrix belongs to the inverse permutation, so the example
  distinguishes the two conventions `f ↦ f ∘ σ⁻¹` and `f ↦ f ∘ σ`.
* The diagonal operator `diag (p ^ n)` on `C₀(ℕ, ℚ_p)`. Its entries are nonzero but not bounded
  away from zero, so it is injective with dense range but not surjective. The null family
  `n ↦ p ^ n` is not in its range, since its preimage would be the constant family `1`.
-/

public section

open Filter Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace TauCeti.ModelSpaceExample

/-! ### The cyclic permutation of three coordinates -/

section Cyclic

variable {R : Type*} [SeminormedRing R]

/-- Reindexing along `0 ↦ 1 ↦ 2 ↦ 0` sends the coordinate vector at `0` to the one at `1`. -/
example : congrLeft R R (finRotate 3).toHomeomorphOfDiscrete (single 0 1) = single 1 1 := by
  simp [Equiv.toHomeomorphOfDiscrete]

/-- The matrix of the reindexing along `0 ↦ 1 ↦ 2 ↦ 0`. -/
theorem matrixCoeff_congrLeft_finRotate_three :
    (congrLeft R R (finRotate 3).toHomeomorphOfDiscrete :
      C₀(Fin 3, R) →L[R] C₀(Fin 3, R)).matrixCoeff = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
  rw [ContinuousLinearMap.matrixCoeff_congrLeft]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Equiv.toHomeomorphOfDiscrete, PEquiv.toMatrix_apply, Fin.ext_iff,
      Fin.val_neg]

/-- The inverse reindexing has the transposed matrix. -/
example : ((congrLeft R R (finRotate 3).toHomeomorphOfDiscrete).symm :
    C₀(Fin 3, R) →L[R] C₀(Fin 3, R)).matrixCoeff = !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
  rw [ContinuousLinearMap.matrixCoeff_congrLeft_symm, matrixCoeff_congrLeft_finRotate_three]
  exact (Matrix.transposeᵣ_eq _).symm

end Cyclic

/-! ### The diagonal operator `diag (p ^ n)` -/

section Diagonal

variable (p : ℕ) [Fact p.Prime]

/-- The null family `n ↦ p ^ n` in `ℚ_p`. -/
noncomputable def primePowers : C₀(ℕ, ℚ_[p]) :=
  mkOfDiscrete (fun n ↦ (p : ℚ_[p]) ^ n) <| by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one

@[simp]
theorem primePowers_apply (n : ℕ) : primePowers p n = (p : ℚ_[p]) ^ n := by
  simp [primePowers]

theorem primePowers_ne_zero (n : ℕ) : primePowers p n ≠ 0 := by
  simp [(Fact.out : p.Prime).ne_zero]

/-- `diag (p ^ n)` is injective. -/
example : Function.Injective (diagonalCLM (primePowers p).toBCF) :=
  diagonalCLM_injective fun n ↦ (IsRegular.of_ne_zero (primePowers_ne_zero p n)).right

/-- `diag (p ^ n)` has dense range. -/
example : DenseRange (diagonalCLM (primePowers p).toBCF) :=
  denseRange_diagonalCLM fun n ↦ (primePowers_ne_zero p n).isUnit

/-- The family `n ↦ p ^ n` is not in the range of `diag (p ^ n)`. -/
example : primePowers p ∉ Set.range (diagonalCLM (primePowers p).toBCF) :=
  notMem_range_diagonalCLM_toBCF fun n ↦ (IsRegular.of_ne_zero (primePowers_ne_zero p n)).right

/-- `diag (p ^ n)` is not surjective, because its entries are not bounded away from zero. -/
theorem not_surjective_diagonalCLM_primePowers :
    ¬Function.Surjective (diagonalCLM (primePowers p).toBCF) := by
  rw [diagonalCLM_surjective_iff]
  rintro ⟨c, hc, h⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc (Padic.norm_p_lt_one (p := p))
  exact (h n).not_gt (by simpa using hn)

end Diagonal

end TauCeti.ModelSpaceExample
