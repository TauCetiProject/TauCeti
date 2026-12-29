/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.Analysis.InnerProductSpace.Equiangular.Basic
public import TauCeti.Combinatorics.SimpleGraph.TwoGraph

import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.InnerProductSpace.Equiangular.AbsoluteBound
import TauCeti.Analysis.InnerProductSpace.Equiangular.RelativeBound
import TauCeti.Combinatorics.SimpleGraph.SeidelMatrix.TwoGraph
import TauCeti.LinearAlgebra.Eigenspace.Quadratic
import TauCeti.NumberTheory.Real.GoldenRatio

/-!
# The six diagonals of the icosahedron

The twelve vertices of a regular icosahedron are the points `(0, ±1, ±φ)`, `(±1, ±φ, 0)` and
`(±φ, 0, ±1)` of `ℝ³`, for the golden ratio `φ`, and its six diagonals are the lines through
opposite vertices. This file takes the unit vectors `TauCeti.Examples.icosahedronDiagonal` on these
lines and works out the theory of equiangular lines on them.

* The six unit vectors are equiangular with angle `1/√5`
  (`TauCeti.Examples.isEquiangular_icosahedronDiagonal`). Their sign graph, for the choice of signs
  made here, is a pentagon together with an isolated vertex
  (`TauCeti.Examples.signGraph_icosahedronDiagonal`).
* Six lines in `ℝ³` attain the absolute bound `2 n ≤ d (d + 1)`, and so `(d + 2) α² = 1`; they
  also attain the relative bound, `n (1 - d α²) = d (1 - α²)`.
* Hence the Seidel matrix `S` of the sign graph satisfies `S² = 5 I`
  (`TauCeti.Examples.seidelMatrix_mul_self_signGraph_icosahedronDiagonal`): its eigenvalues are
  `√5` and `-√5`, each of multiplicity `3`, and its two-graph is regular of degree `2`. The same
  identity `S² = 5 I` and the same regular two-graph follow for the pentagon with an isolated
  vertex.
* Here `n = 2 d`, and `1/α = √5` is not an odd integer. So Neumann's theorem
  (`TauCeti.IsEquiangular.exists_odd_mul_eq_one`) fails for `n ≥ 2 d` in place of `n > 2 d`, and
  the integrality of the Seidel eigenvalues at equality in the relative bound
  (`TauCeti.IsEquiangular.exists_odd_intCast_eq_of_card_mul_eq`) fails without `n ≠ 2 d`.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, Springer, 2012, §1.8.2, §10.6.1, Theorem
  10.6.1 and Proposition 10.6.3.
* P. W. H. Lemmens, J. J. Seidel, *Equiangular lines*, J. Algebra 24 (1973), 494–512.
-/

public section

open Matrix Module SimpleGraph
open scoped InnerProductSpace goldenRatio

namespace TauCeti.Examples

/-- Unit vectors on the six diagonals of the regular icosahedron with vertices `(0, ±1, ±φ)`,
`(±1, ±φ, 0)` and `(±φ, 0, ±1)`: the vertices `(0, 1, φ)`, `(0, -1, φ)`, `(1, φ, 0)`,
`(-φ, 0, 1)`, `(φ, 0, 1)` and `(-1, φ, 0)`, divided by their common norm `√(φ + 2)`. -/
noncomputable def icosahedronDiagonal (i : Fin 6) : EuclideanSpace ℝ (Fin 3) :=
  (√(φ + 2))⁻¹ • ![!₂[0, 1, φ], !₂[0, -1, φ], !₂[1, φ, 0], !₂[-φ, 0, 1], !₂[φ, 0, 1],
    !₂[-1, φ, 0]] i

/-- The coordinates of the six unit vectors on the diagonals of the icosahedron. -/
@[simp]
theorem icosahedronDiagonal_apply (i : Fin 6) (k : Fin 3) :
    icosahedronDiagonal i k = (√(φ + 2))⁻¹ * ![![0, 1, φ], ![0, -1, φ], ![1, φ, 0], ![-φ, 0, 1],
      ![φ, 0, 1], ![-1, φ, 0]] i k := by
  fin_cases i <;> rfl

/-- The Gram matrix of the six diagonals of the icosahedron: `1` on the diagonal and `±1/√5` off
it, with the sign `-` exactly for the pairs `{1, 2}`, `{2, 3}`, `{3, 4}`, `{4, 5}` and `{5, 1}`. -/
theorem inner_icosahedronDiagonal (i j : Fin 6) :
    ⟪icosahedronDiagonal i, icosahedronDiagonal j⟫_ℝ =
      ![![1, (√5)⁻¹, (√5)⁻¹, (√5)⁻¹, (√5)⁻¹, (√5)⁻¹],
        ![(√5)⁻¹, 1, -(√5)⁻¹, (√5)⁻¹, (√5)⁻¹, -(√5)⁻¹],
        ![(√5)⁻¹, -(√5)⁻¹, 1, -(√5)⁻¹, (√5)⁻¹, (√5)⁻¹],
        ![(√5)⁻¹, (√5)⁻¹, -(√5)⁻¹, 1, -(√5)⁻¹, (√5)⁻¹],
        ![(√5)⁻¹, (√5)⁻¹, (√5)⁻¹, -(√5)⁻¹, 1, -(√5)⁻¹],
        ![(√5)⁻¹, -(√5)⁻¹, (√5)⁻¹, (√5)⁻¹, -(√5)⁻¹, 1]] i j := by
  have h2 : 0 < φ + 2 := by linarith [Real.goldenRatio_pos]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc (x y : ℝ) : (√(φ + 2))⁻¹ * x * ((√(φ + 2))⁻¹ * y) = x * y / (φ + 2) := by
    rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt h2.le, inv_mul_eq_div]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, icosahedronDiagonal_apply, hc,
    ← Finset.sum_div, Fin.sum_univ_three, ← goldenRatio_div_goldenRatio_add_two]
  -- Each entry is an inner product of two of the vectors divided by `φ + 2`, compared with `1` or
  -- with `±φ / (φ + 2)`; writing `φ = (1 + √5) / 2`, both sides agree since `√5 ^ 2 = 5`.
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> linarith

/-- The six diagonals of the icosahedron are equiangular with angle `1/√5`. -/
theorem isEquiangular_icosahedronDiagonal : IsEquiangular ℝ icosahedronDiagonal (√5)⁻¹ := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
      inner_icosahedronDiagonal]
    fin_cases i <;> simp
  · rw [inner_icosahedronDiagonal, Real.norm_eq_abs]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- The sign graph of the six diagonals of the icosahedron is the pentagon `cycleGraph 5` on the
vertices `1, …, 5`, together with the isolated vertex `0`. -/
theorem signGraph_icosahedronDiagonal :
    signGraph icosahedronDiagonal = (cycleGraph 5).map (Fin.succEmb 5) := by
  ext i j
  rw [signGraph_adj, inner_icosahedronDiagonal, SimpleGraph.map_adj]
  fin_cases i <;> fin_cases j <;>
    simp +decide [not_lt.2 (Real.sqrt_nonneg 5)]

/-! ### The absolute and relative bounds -/

/-- The angle `1/√5` is less than `1`: the six diagonals are distinct lines. -/
private theorem inv_sqrt_five_lt_one : (√5)⁻¹ < 1 := by
  rw [inv_lt_one₀ (by positivity), Real.lt_sqrt zero_le_one]
  norm_num

/-- The six diagonals of the icosahedron attain the absolute bound: `2 n = d (d + 1)` for `n = 6`
and `d = 3`. -/
example : 2 * Fintype.card (Fin 6) =
    finrank ℝ (EuclideanSpace ℝ (Fin 3)) * (finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1) := by
  simp

/-- As equality in the absolute bound in dimension `d = 3` requires, `(d + 2) α² = 1`. -/
example : ((finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) + 2) * (√5)⁻¹ ^ 2 = 1 :=
  isEquiangular_icosahedronDiagonal.add_two_mul_sq_eq_one inv_sqrt_five_lt_one (by simp)
    (by simp)

/-- The six diagonals of the icosahedron attain the relative bound: `n (1 - d α²) = d (1 - α²)`
for `n = 6`, `d = 3` and `α = 1/√5`, which follows from equality in the absolute bound. -/
private theorem card_mul_eq_icosahedron :
    (Fintype.card (Fin 6) : ℝ) * (1 - finrank ℝ (EuclideanSpace ℝ (Fin 3)) * (√5)⁻¹ ^ 2) =
      finrank ℝ (EuclideanSpace ℝ (Fin 3)) * (1 - (√5)⁻¹ ^ 2) :=
  isEquiangular_icosahedronDiagonal.card_mul_eq_of_finrank_mul_le_two_mul_card
    inv_sqrt_five_lt_one (by simp)

/-! ### The Seidel matrix and the two-graph -/

/-- The number `ρ = (n - d) / (α d)` of the equality case of the relative bound is `√5` for the
six diagonals of the icosahedron. -/
private theorem card_sub_finrank_div_icosahedron :
    ((Fintype.card (Fin 6) : ℝ) - finrank ℝ (EuclideanSpace ℝ (Fin 3))) /
      ((√5)⁻¹ * finrank ℝ (EuclideanSpace ℝ (Fin 3))) = √5 := by
  simp only [Fintype.card_fin, finrank_euclideanSpace_fin]
  field_simp
  norm_num

/-- The Seidel matrix `S` of the sign graph of the six diagonals of the icosahedron satisfies
`(S - √5 I) (S + √5 I) = 0`. -/
theorem seidelMatrix_sub_smul_one_mul_eq_zero_signGraph_icosahedronDiagonal :
    ((signGraph icosahedronDiagonal).seidelMatrix ℝ - √5 • 1) *
      ((signGraph icosahedronDiagonal).seidelMatrix ℝ - (-√5) • 1) = 0 := by
  have h :=
    isEquiangular_icosahedronDiagonal.seidelMatrix_sub_smul_one_mul_eq_zero_of_card_mul_eq
      (by positivity) card_mul_eq_icosahedron
  rwa [card_sub_finrank_div_icosahedron, inv_inv] at h

/-- The Seidel matrix `S` of the sign graph of the six diagonals of the icosahedron satisfies
`S² = 5 I`. -/
theorem seidelMatrix_mul_self_signGraph_icosahedronDiagonal :
    (signGraph icosahedronDiagonal).seidelMatrix ℝ *
      (signGraph icosahedronDiagonal).seidelMatrix ℝ = (5 : ℝ) • 1 := by
  rw [sub_smul_one_mul_sub_smul_one_eq_zero_iff.1
    seidelMatrix_sub_smul_one_mul_eq_zero_signGraph_icosahedronDiagonal]
  simp

/-- The Seidel eigenvalues of the sign graph of the six diagonals of the icosahedron are `√5` and
`-√5`. -/
example (θ : ℝ) :
    End.HasEigenvalue ((signGraph icosahedronDiagonal).seidelMatrix ℝ).mulVecLin θ ↔
      θ = √5 ∨ θ = -√5 :=
  hasEigenvalue_mulVecLin_seidelMatrix_iff (by simp)
    seidelMatrix_sub_smul_one_mul_eq_zero_signGraph_icosahedronDiagonal

/-- The Seidel eigenvalue `√5` of the six diagonals of the icosahedron has multiplicity `d = 3`. -/
example : finrank ℝ (End.eigenspace ((signGraph icosahedronDiagonal).seidelMatrix ℝ).mulVecLin
    √5) = 3 := by
  have h := isEquiangular_icosahedronDiagonal.finrank_eigenspace_seidelMatrix_div_of_card_mul_eq
    (by positivity) (by simp; norm_num) card_mul_eq_icosahedron
  rwa [card_sub_finrank_div_icosahedron, finrank_euclideanSpace_fin] at h

/-- The Seidel eigenvalue `-√5 = -1/α` of the six diagonals of the icosahedron has multiplicity
`n - d = 3`. -/
example : finrank ℝ (End.eigenspace ((signGraph icosahedronDiagonal).seidelMatrix ℝ).mulVecLin
    (-√5)) = 3 := by
  have h :=
    isEquiangular_icosahedronDiagonal.finrank_eigenspace_seidelMatrix_neg_inv_of_card_mul_eq
      (by positivity) card_mul_eq_icosahedron
  rwa [inv_inv, Fintype.card_fin, finrank_euclideanSpace_fin] at h

/-- The two-graph of the sign graph of the six diagonals of the icosahedron is regular of degree
`2`: `S² = 5 I = (n - 1) I + (n - 2 - 2 a) S` for `n = 6` and `a = 2`. -/
theorem isRegularTwoGraph_oddTripleSet_signGraph_icosahedronDiagonal :
    IsRegularTwoGraph (signGraph icosahedronDiagonal).oddTripleSet 2 := by
  rw [isRegularTwoGraph_oddTripleSet_iff_seidelMatrix_mul_self_eq (R := ℝ),
    seidelMatrix_mul_self_signGraph_icosahedronDiagonal]
  norm_num

/-! ### The pentagon with an isolated vertex -/

/-- The Seidel matrix `S` of the pentagon with an isolated vertex satisfies `S² = 5 I`. -/
example [DecidableRel ((cycleGraph 5).map (Fin.succEmb 5)).Adj] :
    ((cycleGraph 5).map (Fin.succEmb 5)).seidelMatrix ℝ *
      ((cycleGraph 5).map (Fin.succEmb 5)).seidelMatrix ℝ = (5 : ℝ) • 1 := by
  convert seidelMatrix_mul_self_signGraph_icosahedronDiagonal <;>
    exact signGraph_icosahedronDiagonal.symm

/-- The two-graph of the pentagon with an isolated vertex is regular of degree `2`. -/
example : IsRegularTwoGraph ((cycleGraph 5).map (Fin.succEmb 5)).oddTripleSet 2 :=
  signGraph_icosahedronDiagonal ▸ isRegularTwoGraph_oddTripleSet_signGraph_icosahedronDiagonal

/-! ### Six lines in dimension three: `n = 2 d` -/

/-- The six diagonals of the icosahedron in `ℝ³` have `n = 2 d`, and `1/α = √5` is not an odd
integer: Neumann's theorem `TauCeti.IsEquiangular.exists_odd_mul_eq_one` needs `n > 2 d`. -/
example : Fintype.card (Fin 6) = 2 * finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
    ¬∃ m : ℕ, Odd m ∧ m * (√5)⁻¹ = 1 := by
  refine ⟨by simp, fun ⟨m, _, hm⟩ => ?_⟩
  rw [mul_inv_eq_one₀ (by positivity)] at hm
  exact (Nat.Prime.irrational_sqrt (p := 5) (by norm_num)).ne_nat m (by simpa using hm.symm)

/-- At equality in the relative bound with `n = 2 d`, the Seidel eigenvalue `ρ = √5` of the six
diagonals of the icosahedron is not an integer: the integrality statement
`TauCeti.IsEquiangular.exists_odd_intCast_eq_of_card_mul_eq` needs `n ≠ 2 d`. -/
example : ¬∃ k : ℤ, ((Fintype.card (Fin 6) : ℝ) - finrank ℝ (EuclideanSpace ℝ (Fin 3))) /
    ((√5)⁻¹ * finrank ℝ (EuclideanSpace ℝ (Fin 3))) = k := by
  rintro ⟨k, hk⟩
  rw [card_sub_finrank_div_icosahedron] at hk
  exact (Nat.Prime.irrational_sqrt (p := 5) (by norm_num)).ne_int k (by simpa using hk)

end TauCeti.Examples
