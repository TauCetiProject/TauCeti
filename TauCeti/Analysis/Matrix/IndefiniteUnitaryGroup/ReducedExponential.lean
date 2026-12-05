/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Triangular.BlockStrictPart
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Diagonal.Sign
import TauCeti.LinearAlgebra.Matrix.Trace.CoordinateProjection

/-!
# The reduced exponential for a signed unitary group

In the exponential product used to study principal minors near the identity, remove the
strictly triangular parts of a Lie algebra element within each sign block. Write
`G(t) = exp(tA) exp(tZ) exp(tB)`, where `A` and `B` are the negatives of these parts.
For a coordinate projection `P` onto an initial segment, this file computes the trace
expressions giving the linear and quadratic coefficients of `log det(1 + P(G(t) - 1))`:
`tr(PZ)` and a quarter of the squared Frobenius norm of `[P, Z]`, respectively.

The reduced exponential and the trace identity correspond to `New.DiscreteSeries.reducedExp`
and `New.DiscreteSeries.crossTraceSum_coordProj_eq` in
[lsernau/grh-lean][short-proof], `New/Appendix/DiscreteSeries/OneMinor.lean`.

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

open scoped ComplexConjugate Matrix.Norms.Frobenius
open Finset NormedSpace

namespace Matrix

variable {ι α β 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Preorder α] [DecidableLT α]
  [DecidableEq β] [RCLike 𝕜]

/-- The reduced exponential removes the strict upper and lower parts within each block by
multiplying the exponential by their inverse exponentials on the left and right, respectively. -/
noncomputable def reducedExp (Z : Matrix ι ι 𝕜) (ε : ι → β) (o : ι → α) : Matrix ι ι 𝕜 :=
  exp (-Z.blockStrictUpperPart ε o) * exp Z *
    exp (-Z.blockStrictUpperPart ε (OrderDual.toDual ∘ o))

/-- The reduced exponential as a product of three exponentials. -/
theorem reducedExp_def (Z : Matrix ι ι 𝕜) (ε : ι → β) (o : ι → α) :
    Z.reducedExp ε o = exp (-Z.blockStrictUpperPart ε o) * exp Z *
      exp (-Z.blockStrictUpperPart ε (OrderDual.toDual ∘ o)) :=
  (rfl)

/-- The determinant of the reduced exponential depends only on the trace of the original matrix. -/
@[simp]
theorem det_reducedExp (Z : Matrix ι ι 𝕜) (ε : ι → β) (o : ι → α) :
    (Z.reducedExp ε o).det = exp Z.trace := by
  simp [reducedExp_def, det_mul, det_exp, trace]

/-- Subtracting the blockwise strict upper and lower parts `U` and `L` does not change the trace
against a diagonal matrix. The difference `Z - U - L` is the coefficient of `t` in
`exp(-tU) exp(tZ) exp(-tL)`. -/
theorem trace_diagonal_mul_sub_blockStrictUpperPart_sub {R : Type*} [NonUnitalNonAssocRing R]
    (Z : Matrix ι ι R) (ε : ι → β) (o : ι → α) (d : ι → R) :
    (diagonal d * (Z - Z.blockStrictUpperPart ε o -
      Z.blockStrictUpperPart ε (OrderDual.toDual ∘ o))).trace = (diagonal d * Z).trace := by
  simp only [trace, diag_apply, diagonal_mul, Matrix.sub_apply, blockStrictUpperPart_apply_self,
    sub_zero]


/-- At each entry across an initial-segment cut, the quadratic term of the reduced exponential
is half the squared modulus of that entry. -/
private theorem reducedExp_cross_term_apply {ε : ι → ℤˣ} {o : ι → α} {Z : Matrix ι ι ℂ}
    (hZ : Zᴴ * diagonal (fun i ↦ (ε i : ℂ)) + diagonal (fun i ↦ (ε i : ℂ)) * Z = 0)
    {i j : ι} (hij : o i < o j) :
    let A := -Z.blockStrictUpperPart ε o
    let B := -Z.blockStrictUpperPart ε (OrderDual.toDual ∘ o)
    (A i j * A j i + Z i j * Z j i + B i j * B j i) / 2 +
      A i j * Z j i + A i j * B j i + Z i j * B j i = (Complex.normSq (Z j i) : ℂ) / 2 := by
  have h := Z.apply_eq_ite_of_conjTranspose_mul_diagonal_add_eq_zero hZ i j
  have hn : conj (Z j i) * Z j i = (Complex.normSq (Z j i) : ℂ) :=
    (mul_comm _ _).trans (Complex.mul_conj _)
  dsimp only
  by_cases he : ε i = ε j
  · rw [← hn]
    simp [he, hij, hij.asymm, h]; ring
  · simp [he, Ne.symm he, h, hn]

/-- The two crossing blocks of a signed unitary Lie algebra element contribute equally to
its squared commutator norm at a coordinate projection. -/
private theorem frobenius_norm_lie_coordinate_sq {ε : ι → ℤˣ} {Z : Matrix ι ι ℂ}
    (hZ : Zᴴ * diagonal (fun i ↦ (ε i : ℂ)) + diagonal (fun i ↦ (ε i : ℂ)) * Z = 0)
    (s : Finset ι) :
    (‖⁅diagonal (fun i ↦ if i ∈ s then 1 else 0 : ι → ℂ), Z⁆‖ ^ 2 : ℝ) =
      2 * ∑ i ∈ s, ∑ j ∈ sᶜ, Complex.normSq (Z j i) := by
  have hsymm (i j : ι) : Complex.normSq (Z i j) = Complex.normSq (Z j i) := by
    rw [Z.apply_eq_ite_of_conjTranspose_mul_diagonal_add_eq_zero hZ i j]
    split_ifs <;> simp
  rw [frobenius_norm_lie_diagonal_ite_sq]
  simp only [frobenius_norm_toBlock_sq_eq_sum_ite, Complex.sq_norm]
  rw [sum_comm (f := fun i j ↦ if i ∉ s ∧ j ∈ s then Complex.normSq (Z i j) else 0),
    two_mul]
  simp_rw [and_comm (a := _ ∉ s)]
  have hsum : (∑ i, ∑ j, if i ∈ s ∧ j ∉ s then Complex.normSq (Z j i) else 0) =
      ∑ i ∈ s, ∑ j ∈ sᶜ, Complex.normSq (Z j i) := by
    calc
      _ = ∑ i, if i ∈ s then ∑ j, if j ∈ sᶜ then Complex.normSq (Z j i) else 0 else 0 := by
        exact sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ s <;> simp [hi]
      _ = _ := by simp only [sum_ite_mem, univ_inter]
  have hswap : (∑ i, ∑ j, if i ∈ s ∧ j ∉ s then Complex.normSq (Z i j) else 0) =
      ∑ i, ∑ j, if i ∈ s ∧ j ∉ s then Complex.normSq (Z j i) else 0 :=
    sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hsymm i j]
  rw [hswap, hsum]

/-- The weighted sum of crossing traces at the projection `P` onto an initial segment is
`‖[P, Z]‖²/4` in the Frobenius norm for a signed unitary Lie algebra element `Z`.
Here `A` and `B` are the negative strict upper and lower parts within the sign blocks, and
`q X Y = tr(P X (1 - P) Y)`. The squared terms `q A A`, `q Z Z`, and `q B B` have weight `1/2`.
This sum is `tr(P Q₂) - tr((P Q₁)²)/2`, the coefficient of `t²` in
`log det(1 + P(exp(tA) exp(tZ) exp(tB) - 1))`, where `Q₁ = A + Z + B` and
`Q₂ = (A² + Z² + B²)/2 + AZ + AB + ZB`. -/
theorem weighted_crossing_traces_eq_frobenius_norm_lie_sq_div_four
    {ε : ι → ℤˣ} {o : ι → α} {Z : Matrix ι ι ℂ}
    (hZ : Zᴴ * diagonal (fun i ↦ (ε i : ℂ)) + diagonal (fun i ↦ (ε i : ℂ)) * Z = 0)
    (s : Finset ι)
    (hs : ∀ i ∈ s, ∀ j ∉ s, o i < o j) :
    let P := diagonal (fun i ↦ if i ∈ s then 1 else 0 : ι → ℂ)
    let A := -Z.blockStrictUpperPart ε o
    let B := -Z.blockStrictUpperPart ε (OrderDual.toDual ∘ o)
    let q := fun (X Y : Matrix ι ι ℂ) ↦ (P * X * (1 - P) * Y).trace
    (q A A + q Z Z + q B B) / 2 + q A Z + q A B + q Z B = ((‖⁅P, Z⁆‖ ^ 2 / 4 : ℝ) : ℂ) := by
  dsimp only
  simp only [trace_diagonal_mul_mul_one_sub_diagonal_mul, ← sum_add_distrib]
  simp only [Finset.sum_div, ← sum_add_distrib]
  rw [frobenius_norm_lie_coordinate_sq hZ s]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_ofNat,
    mul_sum, Finset.sum_div]
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  rw [reducedExp_cross_term_apply hZ (hs i hi j (mem_compl.mp hj))]
  ring

end Matrix
