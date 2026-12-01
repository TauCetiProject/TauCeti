/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Triangular.BlockStrictPart
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Trace.CoordinateProjection

/-!
# The reduced exponential for a signed unitary group

In the exponential product used to study principal minors near the identity, remove the
strictly triangular parts of a Lie algebra element within each sign block. At a coordinate
projection onto an initial segment, the linear trace term is unchanged and the quadratic
trace term is a quarter of the squared Frobenius norm of the commutator. In particular,
the compact and noncompact entries contribute with the same sign to this quadratic term.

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
  simp [reducedExp_def, det_mul, det_exp, trace, diag_apply]

/-- The linear trace term of the reduced exponential at a diagonal compression is unchanged. -/
theorem trace_diagonal_mul_reducedExp_linear {R : Type*} [Ring R]
    (Z : Matrix ι ι R) (ε : ι → β) (o : ι → α) (d : ι → R) :
    (diagonal d * (-Z.blockStrictUpperPart ε o + Z +
      -Z.blockStrictUpperPart ε (OrderDual.toDual ∘ o))).trace = (diagonal d * Z).trace := by
  simp [trace, diag_apply, diagonal_mul]

end Matrix

namespace TauCeti.Fock

open _root_.Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An element of the signed unitary Lie algebra is skew-Hermitian within each sign block and
Hermitian across opposite signs. -/
theorem apply_of_conjTranspose_mul_signMatrix_add_eq_zero {ε : ι → ℤˣ} {Z : Matrix ι ι ℂ}
    (hZ : Zᴴ * signMatrix ε + signMatrix ε * Z = 0) (i j : ι) :
    Z i j = if ε i = ε j then -conj (Z j i) else conj (Z j i) := by
  have h : conj (Z j i) * (ε j : ℤ) + (ε i : ℤ) * Z i j = 0 := by
    simpa only [signMatrix_eq_diagonal, Matrix.add_apply, mul_diagonal, diagonal_mul,
      conjTranspose_apply, starRingEnd_apply, Matrix.zero_apply]
      using congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hZ
  have hi : ((ε i : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ε i).ne_zero
  apply mul_left_cancel₀ hi
  by_cases he : ε i = ε j
  · simp only [he, ite_true] at h ⊢
    linear_combination h
  · rw [ite_eq_right he]
    rw [Int.units_ne_iff_eq_neg.mp he, Units.val_neg, Int.cast_neg] at h ⊢
    linear_combination h

variable {α : Type*} [Preorder α] [DecidableLT α]

/-- At each entry across an initial-segment cut, the quadratic term of the reduced exponential
is half the squared modulus of that entry. -/
private theorem reducedExp_cross_term_apply {ε : ι → ℤˣ} {o : ι → α} {Z : Matrix ι ι ℂ}
    (hZ : Zᴴ * signMatrix ε + signMatrix ε * Z = 0) {i j : ι} (hij : o i < o j) :
    let A := -Z.blockStrictUpperPart ε o
    let B := -Z.blockStrictUpperPart ε (OrderDual.toDual ∘ o)
    (A i j * A j i + Z i j * Z j i + B i j * B j i) / 2 +
      A i j * Z j i + A i j * B j i + Z i j * B j i = (Complex.normSq (Z j i) : ℂ) / 2 := by
  have h := apply_of_conjTranspose_mul_signMatrix_add_eq_zero hZ i j
  have hn : conj (Z j i) * Z j i = (Complex.normSq (Z j i) : ℂ) :=
    (mul_comm _ _).trans (Complex.mul_conj _)
  dsimp only
  by_cases he : ε i = ε j
  · rw [ite_eq_left he] at h
    simp only [Matrix.neg_apply, blockStrictUpperPart_apply, Function.comp_apply,
      OrderDual.toDual_lt_toDual]
    rw [ite_eq_left ⟨he, hij⟩, ite_eq_right (fun k ↦ hij.asymm k.2),
      ite_eq_right (fun k ↦ hij.asymm k.2), ite_eq_left ⟨he.symm, hij⟩, h, ← hn]
    ring
  · simp [he, Ne.symm he, h, hn]

/-- The two crossing blocks of a signed unitary Lie algebra element contribute equally to
its squared commutator norm at a coordinate projection. -/
private theorem frobenius_norm_lie_coordinate_sq {ε : ι → ℤˣ} {Z : Matrix ι ι ℂ}
    (hZ : Zᴴ * signMatrix ε + signMatrix ε * Z = 0) (s : Finset ι) :
    (‖⁅diagonal (fun i ↦ if i ∈ s then 1 else 0 : ι → ℂ), Z⁆‖ ^ 2 : ℝ) =
      2 * ∑ i ∈ s, ∑ j ∈ sᶜ, Complex.normSq (Z j i) := by
  rw [frobenius_norm_sq_eq_sum_normSq]
  simp only [Ring.lie_def, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  have hsymm (i j : ι) : Complex.normSq (Z i j) = Complex.normSq (Z j i) := by
    rw [apply_of_conjTranspose_mul_signMatrix_add_eq_zero hZ i j]
    split_ifs <;> simp
  have hentry (i j : ι) :
      Complex.normSq ((if i ∈ s then 1 else 0) * Z i j - Z i j *
        (if j ∈ s then 1 else 0)) =
        (if i ∈ s ∧ j ∉ s then Complex.normSq (Z j i) else 0) +
        (if j ∈ s ∧ i ∉ s then Complex.normSq (Z i j) else 0) := by
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi, hj, hsymm i j]
  simp_rw [hentry, sum_add_distrib]
  rw [sum_comm (f := fun i j ↦ if j ∈ s ∧ i ∉ s then Complex.normSq (Z i j) else 0), two_mul]
  have hsum : (∑ i, ∑ j, if i ∈ s ∧ j ∉ s then Complex.normSq (Z j i) else 0) =
      ∑ i ∈ s, ∑ j ∈ sᶜ, Complex.normSq (Z j i) := by
    calc
      _ = ∑ i, if i ∈ s then ∑ j, if j ∈ sᶜ then Complex.normSq (Z j i) else 0 else 0 := by
        exact sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ s <;> simp [hi]
      _ = _ := by simp only [← sum_filter, filter_mem_eq_of_subset (subset_univ _)]
  rw [hsum]

/-- For a signed unitary Lie algebra element `Z`, at the diagonal projection `P` onto an initial
segment of the ranking, the second-order crossing traces for the reduced exponential sum to
`‖[P,Z]‖²/4` in the Frobenius norm. Here `A` and `B` are the negative strict upper and lower
parts within the sign blocks. Each of the three diagonal terms receives weight `1/2`. -/
theorem reducedExp_quadratic_trace {ε : ι → ℤˣ} {o : ι → α} {Z : Matrix ι ι ℂ}
    (hZ : Zᴴ * signMatrix ε + signMatrix ε * Z = 0) (s : Finset ι)
    (hs : ∀ i ∈ s, ∀ j ∉ s, o i < o j) :
    let P := diagonal (fun i ↦ if i ∈ s then 1 else 0 : ι → ℂ)
    let A := -Z.blockStrictUpperPart ε o
    let B := -Z.blockStrictUpperPart ε (OrderDual.toDual ∘ o)
    let q := fun (X Y : Matrix ι ι ℂ) ↦ (P * X * (1 - P) * Y).trace
    (q A A + q Z Z + q B B) / 2 + q A Z + q A B + q Z B = ((‖⁅P, Z⁆‖ ^ 2 / 4 : ℝ) : ℂ) := by
  dsimp only
  simp only [trace_mul_one_sub_diagonal_mul, ← sum_add_distrib]
  simp only [Finset.sum_div, ← sum_add_distrib]
  rw [frobenius_norm_lie_coordinate_sq hZ s]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_ofNat,
    mul_sum, Finset.sum_div]
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  rw [reducedExp_cross_term_apply hZ (hs i hi j (mem_compl.mp hj))]
  ring

end TauCeti.Fock
