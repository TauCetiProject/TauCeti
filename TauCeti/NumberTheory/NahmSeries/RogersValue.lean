/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.Potential
public import TauCeti.NumberTheory.NahmSeries.PositiveSolution
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.NumberTheory.Real.GoldenRatio

/-!
# The Rogers value and the leading constant of a Nahm sum

Let `A` be a positive definite real matrix indexed by a finite type `ι` with `N` elements, and let
`x` be the positive solution of its unsigned Nahm equations. The *Rogers value* of `A` is

`Λ = ∑ i, R(1 - x i)`,

where `R` is the Rogers dilogarithm on `[0, 1]`, normalised by `R(0) = 0` and `R(1) = π² / 6`. By
the reflection formula `Λ = N π² / 6 - ∑ i, R(x i)`, so `N π² / 6 - Λ` is the critical value of the
Nahm potential. The Nahm sum of `A` grows like `exp (Λ / ε)` at `q = exp (-ε)` as `ε → 0⁺`. At
`q = ζ exp (-ε / m)`, for a primitive `m`-th root of unity `ζ`, the individual terms are bounded by
a constant multiple of `exp (Λ / (m ε))`. The sum itself can be smaller there, as its terms can
cancel.

In the literature `Λ` is often written as `∑ i, L(x i)` for the decreasing normalisation
`L(x) = R(1 - x)`.

For a vector `B` the growth of the Nahm sum at `q = exp (-ε)` is `K_{A,B} exp (Λ / ε)` with the
*leading constant* `K_{A,B} = (det H) ^ (-1/2) ∏ i, x i ^ B i (1 - x i) ^ (-1/2)`, where
`H = A + diag (x / (1 - x))`.

## Main definitions

* `TauCeti.nahmRogersValue A`: the Rogers value of `A`.
* `TauCeti.nahmLeadingConstant A B`: the leading constant `K_{A,B}`.

## Main results

* `TauCeti.nahmRogersValue_add_sum_rogers`: `Λ + ∑ i, R(x i) = N π² / 6`.
* `TauCeti.nahmRogersValue_eq_sum_dilogExpNeg`: `Λ` as a sum over the coordinates of values of
  `F(t) = Li₂(exp (-t))` and of products of logarithms.
* `TauCeti.nahmRogersValue_nonneg`, `TauCeti.nahmRogersValue_pos`: `Λ ≥ 0`, and `Λ > 0` if there is
  at least one variable.
* `TauCeti.nahmRogersValue_reindex`, `TauCeti.nahmRogersValue_fromBlocks`: `Λ` is invariant under
  permutations of the coordinates and additive for block sums.
* `TauCeti.card_mul_add_le_nahmRogersValue_add_nahmPotential`: the quadratic lower bound for the
  Nahm potential in terms of `Λ`.
* `TauCeti.nahmLeadingConstant_pos`, `TauCeti.nahmLeadingConstant_reindex`: `K_{A,B} > 0` for
  positive semidefinite `A` whose Nahm equations have exactly one solution, and `K_{A,B}` is
  invariant under permutations of the coordinates.
* `TauCeti.nahmLeadingConstant_fromBlocks`: `K_{A,B}` is multiplicative for block sums of positive
  semidefinite matrices.
* `TauCeti.nahmRogersValue_one`, `TauCeti.nahmRogersValue_two`, `TauCeti.nahmRogersValue_half`: the
  values for the scalar matrices `1` and `2` and for the `1 × 1` matrix `1 / 2`.
* `TauCeti.nahmLeadingConstant_one`, `TauCeti.nahmLeadingConstant_two`: the leading constants for
  the scalar matrices `1` and `2`.

## References

* F. Calegari, S. Garoufalidis, D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  Conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023), §7.1, equation (42).
* M. Vlasenko, S. Zwegers, *Nahm's conjecture: asymptotic computations and counterexamples*,
  Commun. Number Theory Phys. 5 (2011), Theorem 2.3.
-/

public section

open Matrix
open scoped Real goldenRatio

namespace TauCeti

open Polylog

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The *Rogers value* `Λ = ∑ i, R(1 - x i)` of a real matrix `A`, where `x` is the positive
solution `TauCeti.nahmSolution A` of its unsigned Nahm equations and `R` is the Rogers dilogarithm
`TauCeti.Polylog.rogers`. -/
noncomputable def nahmRogersValue (A : Matrix ι ι ℝ) : ℝ :=
  ∑ i, rogers (1 - nahmSolution A i)

theorem nahmRogersValue_def (A : Matrix ι ι ℝ) :
    nahmRogersValue A = ∑ i, rogers (1 - nahmSolution A i) :=
  (rfl)

/-- The Rogers value satisfies `Λ + ∑ i, R(x i) = N π² / 6`, where `N` is the number of
variables. -/
theorem nahmRogersValue_add_sum_rogers (A : Matrix ι ι ℝ) :
    nahmRogersValue A + ∑ i, rogers (nahmSolution A i) = Fintype.card ι * (π ^ 2 / 6) := by
  rw [nahmRogersValue_def, ← Finset.sum_add_distrib]
  simp [add_comm (rogers (1 - _)), rogers_add_rogers_one_sub]

/-- The Rogers value in terms of `F(t) = Li₂(exp (-t))` at the critical point `s = -log x` of the
Nahm potential: `Λ = ∑ i, (π² / 6 - F(s i) - log (x i) log (1 - x i) / 2)`. The Nahm equations must
have exactly one solution, as they do for a positive definite matrix
(`TauCeti.existsUnique_nahmEq`). -/
theorem nahmRogersValue_eq_sum_dilogExpNeg {A : Matrix ι ι ℝ} (h : ∃! x, NahmEq A x) :
    nahmRogersValue A = ∑ i, (π ^ 2 / 6 - dilogExpNeg (-Real.log (nahmSolution A i)) -
      Real.log (nahmSolution A i) * Real.log (1 - nahmSolution A i) / 2) := by
  rw [nahmRogersValue_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hR := rogers_add_rogers_one_sub (nahmSolution A i)
  rw [rogers_def (nahmSolution A i)] at hR
  rw [dilogExpNeg_def, neg_neg, Real.exp_log ((nahmEq_nahmSolution_of_existsUnique h).pos i)]
  linarith

theorem nahmRogersValue_nonneg (A : Matrix ι ι ℝ) : 0 ≤ nahmRogersValue A := by
  rw [nahmRogersValue_def]
  exact Finset.sum_nonneg fun i _ ↦ (mapsTo_rogers ⟨sub_nonneg.2 (nahmSolution_lt_one A i).le,
    sub_le_self _ (nahmSolution_nonneg A i)⟩).1

/-- The Rogers value is positive if there is at least one variable. -/
theorem nahmRogersValue_pos [Nonempty ι] (A : Matrix ι ι ℝ) : 0 < nahmRogersValue A := by
  rw [nahmRogersValue_def]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have hx : 0 < 1 - nahmSolution A i := sub_pos.2 (nahmSolution_lt_one A i)
  simpa using strictMonoOn_rogers ⟨le_rfl, zero_le_one⟩
    ⟨hx.le, sub_le_self _ (nahmSolution_nonneg A i)⟩ hx

/-- The Rogers value is invariant under a simultaneous permutation of the rows and columns. -/
@[simp]
theorem nahmRogersValue_reindex (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    nahmRogersValue (A.submatrix e.symm e.symm) = nahmRogersValue A := by
  simp only [nahmRogersValue_def, nahmSolution_reindex, Function.comp_apply]
  exact e.symm.sum_comp fun i ↦ rogers (1 - nahmSolution A i)

/-- **The Rogers value of a block sum** is the sum of the Rogers values of the blocks, if the Nahm
equations of each block have exactly one solution. -/
theorem nahmRogersValue_fromBlocks {A : Matrix ι ι ℝ} {A' : Matrix κ κ ℝ}
    (hA : ∃! x, NahmEq A x) (hA' : ∃! y, NahmEq A' y) :
    nahmRogersValue (fromBlocks A 0 0 A') = nahmRogersValue A + nahmRogersValue A' := by
  simp only [nahmRogersValue_def, nahmSolution_fromBlocks hA hA', Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]

/-- In rank zero the Rogers value is `0`. -/
@[simp]
theorem nahmRogersValue_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℝ) : nahmRogersValue A = 0 := by
  simp [nahmRogersValue_def]

/-- **The quadratic lower bound for the Nahm potential** of a symmetric matrix `A` with `N` rows and
positive solution `x`: `N π² / 6 + (u + log x)ᵀ A (u + log x) / 2 ≤ Λ + V(u)` for every `u` in the
closed positive orthant. If the Nahm equations of `A` do not have exactly one solution, then this
holds for the junk values `x = 0` and `log x = 0`. -/
theorem card_mul_add_le_nahmRogersValue_add_nahmPotential {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {u : ι → ℝ} (hu : 0 ≤ u) :
    Fintype.card ι * (π ^ 2 / 6) + (u + fun i ↦ Real.log (nahmSolution A i)) ⬝ᵥ
        A *ᵥ (u + fun i ↦ Real.log (nahmSolution A i)) / 2 ≤
      nahmRogersValue A + nahmPotential A u := by
  rw [← nahmRogersValue_add_sum_rogers, add_assoc, add_le_add_iff_left]
  by_cases h : ∃! x, NahmEq A x
  · exact (nahmEq_nahmSolution_of_existsUnique h).sum_rogers_add_le_nahmPotential hA hu
  · have h₀ : (u + fun _ ↦ (0 : ℝ)) = u := by
      ext
      simp
    simpa [nahmSolution_of_not_existsUnique h, nahmPotential_def, h₀] using
      Finset.sum_nonneg fun i _ ↦ dilogExpNeg_nonneg (hu i)

/-! ### The leading constant -/

section LeadingConstant

variable [DecidableEq ι] [DecidableEq κ]

/-- The constant `K_{A,B} = (det H) ^ (-1/2) ∏ i, x i ^ B i (1 - x i) ^ (-1/2)`, where `x` is the
positive solution of the Nahm equations of `A` and `H = A + diag (x / (1 - x))`. For positive
definite `A` it is the limit of `exp (-Λ / t) f_{A,B,C}(i t / (2π))` as `t → 0⁺`
(see `TauCeti.tendsto_exp_neg_mul_analyticNahmSum`). -/
noncomputable def nahmLeadingConstant (A : Matrix ι ι ℝ) (B : ι → ℝ) : ℝ :=
  (nahmHessian A (nahmSolution A)).det ^ (-(1 / 2) : ℝ) *
    ∏ i, nahmSolution A i ^ B i * (1 - nahmSolution A i) ^ (-(1 / 2) : ℝ)

theorem nahmLeadingConstant_def (A : Matrix ι ι ℝ) (B : ι → ℝ) :
    nahmLeadingConstant A B = (nahmHessian A (nahmSolution A)).det ^ (-(1 / 2) : ℝ) *
      ∏ i, nahmSolution A i ^ B i * (1 - nahmSolution A i) ^ (-(1 / 2) : ℝ) :=
  (rfl)

/-- The leading constant of a positive semidefinite matrix is positive if the Nahm equations have
exactly one solution, as they do for a positive definite matrix
(`TauCeti.existsUnique_nahmEq`). -/
theorem nahmLeadingConstant_pos {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (h : ∃! x, NahmEq A x)
    (B : ι → ℝ) : 0 < nahmLeadingConstant A B := by
  have hx := nahmEq_nahmSolution_of_existsUnique h
  rw [nahmLeadingConstant_def]
  exact mul_pos (Real.rpow_pos_of_pos (posDef_nahmHessian_of_posSemidef hA fun i ↦
    ⟨hx.pos i, hx.lt_one i⟩).det_pos _) <| Finset.prod_pos fun i _ ↦
      mul_pos (Real.rpow_pos_of_pos (hx.pos i) _)
        (Real.rpow_pos_of_pos (sub_pos.2 (hx.lt_one i)) _)

/-- The leading constant is invariant under a simultaneous permutation of the coordinates. -/
@[simp]
theorem nahmLeadingConstant_reindex (e : ι ≃ κ) (A : Matrix ι ι ℝ) (B : ι → ℝ) :
    nahmLeadingConstant (A.submatrix e.symm e.symm) (B ∘ e.symm) = nahmLeadingConstant A B := by
  rw [nahmLeadingConstant_def, nahmLeadingConstant_def, nahmSolution_reindex,
    nahmHessian_reindex, det_submatrix_equiv_self]
  exact congrArg _ (e.symm.prod_comp fun i ↦
    nahmSolution A i ^ B i * (1 - nahmSolution A i) ^ (-(1 / 2) : ℝ))

/-- A positive semidefinite matrix whose Nahm equations do not have exactly one solution is
singular, so its leading constant has the junk value `0`. -/
theorem nahmLeadingConstant_of_not_existsUnique {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (h : ¬∃! x, NahmEq A x) (B : ι → ℝ) : nahmLeadingConstant A B = 0 := by
  have hdet : A.det = 0 := by
    by_contra h₀
    exact h (existsUnique_nahmEq (hA.posDef_iff_det_ne_zero.2 h₀))
  rw [nahmLeadingConstant_def, nahmSolution_of_not_existsUnique h]
  simp [nahmHessian_def, hdet]

/-- **The leading constant of a block sum** of positive semidefinite matrices is the product of the
leading constants of the blocks. -/
theorem nahmLeadingConstant_fromBlocks {A : Matrix ι ι ℝ} {A' : Matrix κ κ ℝ} (hA : A.PosSemidef)
    (hA' : A'.PosSemidef) (B : ι → ℝ) (B' : κ → ℝ) :
    nahmLeadingConstant (fromBlocks A 0 0 A') (Sum.elim B B') =
      nahmLeadingConstant A B * nahmLeadingConstant A' B' := by
  by_cases h : (∃! x, NahmEq A x) ∧ ∃! y, NahmEq A' y
  · have hH := (posDef_nahmHessian_of_posSemidef hA
      (nahmEq_iff.1 (nahmEq_nahmSolution_of_existsUnique h.1)).1).det_pos
    have hH' := (posDef_nahmHessian_of_posSemidef hA'
      (nahmEq_iff.1 (nahmEq_nahmSolution_of_existsUnique h.2)).1).det_pos
    simp only [nahmLeadingConstant_def, nahmSolution_fromBlocks h.1 h.2, nahmHessian_fromBlocks,
      det_fromBlocks_zero₂₁, Real.mul_rpow hH.le hH'.le, Fintype.prod_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    ring
  · -- Both sides are `0`: the block sum has no solution either.
    have hs : ¬∃! z, NahmEq (fromBlocks A 0 0 A') z := fun ⟨z, hz, _⟩ ↦ by
      obtain ⟨hl, hr⟩ := nahmEq_fromBlocks_iff.1 hz
      exact h ⟨⟨_, hl, fun _ hy ↦ hy.unique hA hl⟩, ⟨_, hr, fun _ hy ↦ hy.unique hA' hr⟩⟩
    rw [nahmLeadingConstant_of_not_existsUnique
      (posSemidef_fromBlocks_zero₁₂_zero₂₁_iff.2 ⟨hA, hA'⟩) hs]
    rcases not_and_or.1 h with h | h
    · rw [nahmLeadingConstant_of_not_existsUnique hA h, zero_mul]
    · rw [nahmLeadingConstant_of_not_existsUnique hA' h, mul_zero]

/-- In rank zero the leading constant is `1`. -/
@[simp]
theorem nahmLeadingConstant_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℝ) (B : ι → ℝ) :
    nahmLeadingConstant A B = 1 := by
  simp [nahmLeadingConstant_def]

end LeadingConstant

/-! ### Examples -/

/-- For an identity matrix with `N` rows, `Λ = N π² / 12`. -/
@[simp]
theorem nahmRogersValue_one [DecidableEq ι] :
    nahmRogersValue (1 : Matrix ι ι ℝ) = Fintype.card ι * (π ^ 2 / 12) := by
  rw [nahmRogersValue_def, nahmSolution_one]
  norm_num [rogers_half]

/-- For the scalar matrix `2` with `N` rows, `Λ = N π² / 15`. -/
@[simp]
theorem nahmRogersValue_two [DecidableEq ι] :
    nahmRogersValue (2 : Matrix ι ι ℝ) = Fintype.card ι * (π ^ 2 / 15) := by
  have h : rogers (1 - φ⁻¹) = π ^ 2 / 15 := by
    linarith [rogers_add_rogers_one_sub φ⁻¹, rogers_inv_goldenRatio]
  simp only [nahmRogersValue_def, nahmSolution_two, h, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

/-- For the `1 × 1` matrix `1 / 2`, `Λ = π² / 10`. -/
theorem nahmRogersValue_half : nahmRogersValue !![(1 / 2 : ℝ)] = π ^ 2 / 10 := by
  simp only [nahmRogersValue_def, nahmSolution_half, sub_sub_cancel, rogers_inv_goldenRatio,
    Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul]

/-- For an identity matrix the leading constant is `∏ i, 2 ^ (-B i)`. -/
@[simp]
theorem nahmLeadingConstant_one [DecidableEq ι] (B : ι → ℝ) :
    nahmLeadingConstant (1 : Matrix ι ι ℝ) B = ∏ i, (1 / 2 : ℝ) ^ B i := by
  have h : nahmHessian (1 : Matrix ι ι ℝ) (nahmSolution 1) = diagonal fun _ ↦ 2 := by
    rw [nahmHessian_def, nahmSolution_one, ← diagonal_one, diagonal_add]
    norm_num
  have h₂ : (2 : ℝ) ^ (-(1 / 2) : ℝ) * (1 - 1 / 2) ^ (-(1 / 2) : ℝ) = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [nahmLeadingConstant_def, h, det_diagonal, ← Real.finsetProd_rpow _ _ fun _ _ ↦ two_pos.le,
    ← Finset.prod_mul_distrib]
  simp only [nahmSolution_one, mul_left_comm _ (_ ^ B _), h₂, mul_one]

/-- For the scalar matrix `2` the leading constant is `∏ i, φ ^ (-B i) φ / √(φ + 2)`. -/
@[simp]
theorem nahmLeadingConstant_two [DecidableEq ι] (B : ι → ℝ) :
    nahmLeadingConstant (2 : Matrix ι ι ℝ) B = ∏ i, φ⁻¹ ^ B i * (φ / √(φ + 2)) := by
  have hφ₀ : φ⁻¹ ≠ 0 := inv_goldenRatio_mem_Ioo.1.ne'
  have h₁ : 2 + φ⁻¹ / (1 - φ⁻¹) = φ + 2 := by
    rw [← inv_goldenRatio_sq, sq, div_mul_cancel_left₀ hφ₀, inv_inv, add_comm]
  have h₂ : (φ + 2) ^ (-(1 / 2) : ℝ) * (1 - φ⁻¹) ^ (-(1 / 2) : ℝ) = φ / √(φ + 2) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (sub_pos.2 inv_goldenRatio_mem_Ioo.2).le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, sqrt_one_sub_inv_goldenRatio, inv_inv,
      inv_mul_eq_div]
  have h : nahmHessian (2 : Matrix ι ι ℝ) (nahmSolution 2) =
      diagonal fun _ ↦ φ + 2 := by
    rw [nahmHessian_def, nahmSolution_two, ← diagonal_ofNat, diagonal_add]
    simp only [h₁]
  rw [nahmLeadingConstant_def, h, det_diagonal, ← Real.finsetProd_rpow _ _ fun _ _ ↦ by positivity,
    ← Finset.prod_mul_distrib]
  simp only [nahmSolution_two, mul_left_comm _ (_ ^ B _), h₂]

end TauCeti
