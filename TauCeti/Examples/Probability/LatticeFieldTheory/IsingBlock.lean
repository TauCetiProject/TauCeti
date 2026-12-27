/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LatticeFieldTheory.Ising.Block
import TauCeti.Algebra.BigOperators.Fin

/-!
# Two-spin Ising systems and Ising blocks

The Ising model on two sites with coupling `J` has partition function `cosh J` and two-point
function `tanh J`. This fixes the normalization of the coupling: summing over ordered pairs without
the factor `½` would give `cosh (2 J)` and `tanh (2 J)`.

Blocks of two Ising spins give the first Ising-block measures that are not Ising measures:

* *Griffiths' trick*: with weights `(½, ½)` and coupling `(log 2) / 2`, the block measure is the
  uniform measure on `{-1, 0, 1}` (Simon, *Twelve tales in mathematical physics*, Section 3).
* With weights `(1, -1)`, whose signs differ, and coupling `(log 3) / 2`, the block measure is
  `¾ δ₀ + ⅛ (δ₂ + δ₋₂)`, with `∫ φ⁴ = 4 > 3 = 3 (∫ φ²)²`. This violates the inequality
  `∫ φ⁴ ≤ 3 (∫ φ²)²` satisfied by blocks with a ferromagnetic coupling and nonnegative weights,
  and is why `TauCeti.LatticeFieldTheory.IsIsingBlock` asks for `q ≥ 0`.

For two sites with the single-site measure `½ (δ_{-s} + δ_s)`, the block-spin representation gives
the two-point function `s² tanh (J s²)`.
-/

public section

noncomputable section

open MeasureTheory TauCeti.LatticeFieldTheory TauCeti.Probability

namespace TauCeti.Examples.IsingBlock

/-- The Hamiltonian of two coupled spins is `-J φ₀ φ₁`. -/
theorem hamiltonian_fin_two (J : Sym2 (Fin 2) → ℝ) (φ : Fin 2 → ℝ) :
    hamiltonian J φ = -(J s(0, 1) * (φ 0 * φ 1)) := by
  simp [hamiltonian_eq_sum_sum, Fin.sum_univ_two, Sym2.eq_swap (a := (1 : Fin 2))]
  ring

/-- The partition function of two Ising spins with coupling `J` is `cosh J`. -/
theorem toReal_partitionFunction_fin_two (J : Sym2 (Fin 2) → ℝ) :
    (partitionFunction J rademacherMeasure).toReal = Real.cosh (J s(0, 1)) := by
  rw [toReal_partitionFunction_rademacherMeasure, Fintype.sum_finTwoArrow]
  simp [hamiltonian_fin_two, Real.cosh_eq, UnitsInt.univ]
  ring

/-- The two-point function of two Ising spins with coupling `J` is `tanh J`. -/
theorem integral_mul_gibbsMeasure_fin_two (J : Sym2 (Fin 2) → ℝ) :
    ∫ σ, σ 0 * σ 1 ∂gibbsMeasure J rademacherMeasure = Real.tanh (J s(0, 1)) := by
  rw [integral_gibbsMeasure_rademacherMeasure, Fintype.sum_finTwoArrow, Fintype.sum_finTwoArrow,
    Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  simp [hamiltonian_fin_two, UnitsInt.univ]
  field_simp
  ring

/-- The block of two Ising spins with weights `a`, `b` and coupling `K` gives the mass
`e^{2K} / (2 (e^{2K} + 1))` to each of `±(a + b)` and `1 / (2 (e^{2K} + 1))` to each of
`±(a - b)`. -/
theorem isingBlockMeasure_fin_two (K a b : ℝ) :
    isingBlockMeasure (fun _ : Sym2 (Fin 2) ↦ K) ![a, b] =
      ENNReal.ofReal (Real.exp (2 * K) / (2 * (Real.exp (2 * K) + 1))) •
          (Measure.dirac (a + b) + Measure.dirac (-a - b)) +
        ENNReal.ofReal (1 / (2 * (Real.exp (2 * K) + 1))) •
          (Measure.dirac (a - b) + Measure.dirac (b - a)) := by
  have hZ : Real.exp K + Real.exp (-K) + (Real.exp (-K) + Real.exp K) =
      2 * (Real.exp (2 * K) + 1) / Real.exp K := by
    rw [Real.exp_neg, two_mul K, Real.exp_add]
    field_simp
    ring
  have h₁ : Real.exp K / (2 * (Real.exp (2 * K) + 1) / Real.exp K) =
      Real.exp (2 * K) / (2 * (Real.exp (2 * K) + 1)) := by
    rw [div_div_eq_mul_div, two_mul K, Real.exp_add]
  have h₂ : Real.exp (-K) / (2 * (Real.exp (2 * K) + 1) / Real.exp K) =
      1 / (2 * (Real.exp (2 * K) + 1)) := by
    rw [div_div_eq_mul_div, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [isingBlockMeasure_eq_sum, Fintype.sum_finTwoArrow, Fintype.sum_finTwoArrow]
  simp only [UnitsInt.univ, Finset.sum_pair (show (1 : ℤˣ) ≠ -1 by decide), hamiltonian_fin_two,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, Units.val_neg,
    Int.cast_one, Int.cast_neg, mul_one, mul_neg, neg_neg, hZ, h₁, h₂, ← sub_eq_add_neg,
    ← sub_eq_neg_add]
  module

/-- **Griffiths' trick.** The block of two Ising spins with weights `½` and coupling `(log 2) / 2`
is the uniform measure on `{-1, 0, 1}`. -/
theorem isingBlockMeasure_griffiths :
    isingBlockMeasure (fun _ : Sym2 (Fin 2) ↦ Real.log 2 / 2) ![1 / 2, 1 / 2] =
      ENNReal.ofReal (1 / 3) • (Measure.dirac (-1) + Measure.dirac 0 + Measure.dirac 1) := by
  have h : ENNReal.ofReal (1 / 3) = ENNReal.ofReal (1 / 6) + ENNReal.ofReal (1 / 6) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [isingBlockMeasure_fin_two, mul_div_cancel₀ _ two_ne_zero, Real.exp_log two_pos, sub_self,
    smul_add _ _ (Measure.dirac 0), ← add_smul]
  norm_num [h, add_comm, add_left_comm]

/-- The block of two Ising spins with weights `1` and `-1` and coupling `(log 3) / 2` is
`¾ δ₀ + ⅛ (δ₂ + δ₋₂)`. -/
theorem isingBlockMeasure_mixed_sign :
    isingBlockMeasure (fun _ : Sym2 (Fin 2) ↦ Real.log 3 / 2) ![1, -1] =
      ENNReal.ofReal (3 / 4) • Measure.dirac 0 +
        ENNReal.ofReal (1 / 8) • (Measure.dirac 2 + Measure.dirac (-2)) := by
  have h : ENNReal.ofReal (3 / 4) = ENNReal.ofReal (3 / 8) + ENNReal.ofReal (3 / 8) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [isingBlockMeasure_fin_two, mul_div_cancel₀ _ two_ne_zero, Real.exp_log three_pos, h,
    add_smul]
  norm_num

/-- The integral of a function against the block of two Ising spins with weights `1` and `-1` and
coupling `(log 3) / 2`. -/
theorem integral_isingBlockMeasure_mixed_sign {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    ∫ φ, f φ ∂isingBlockMeasure (fun _ : Sym2 (Fin 2) ↦ Real.log 3 / 2) ![1, -1] =
      (3 / 4 : ℝ) • f 0 + (1 / 8 : ℝ) • (f 2 + f (-2)) := by
  have hint (a : ℝ) : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
  rw [isingBlockMeasure_mixed_sign, integral_add_measure
    ((hint 0).smul_measure ENNReal.ofReal_ne_top)
    (((hint 2).add_measure (hint (-2))).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_add_measure (hint 2) (hint (-2)),
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  simp only [integral_dirac]

/-- For the block with weights `1` and `-1` and coupling `(log 3) / 2`, the fourth moment exceeds
three times the square of the second moment. -/
theorem three_mul_sq_lt_integral_pow_four_mixed_sign :
    3 * (∫ φ, φ ^ 2 ∂isingBlockMeasure (fun _ : Sym2 (Fin 2) ↦ Real.log 3 / 2) ![1, -1]) ^ 2 <
      ∫ φ, φ ^ 4 ∂isingBlockMeasure (fun _ : Sym2 (Fin 2) ↦ Real.log 3 / 2) ![1, -1] := by
  rw [integral_isingBlockMeasure_mixed_sign, integral_isingBlockMeasure_mixed_sign]
  norm_num

/-- For two sites with coupling `J` and the single-site measure `½ (δ_{-s} + δ_s)`, the
block-spin representation gives the two-point function `s² tanh (J s²)`. -/
theorem integral_mul_gibbsMeasure_isingBlockMeasure (J : Sym2 (Fin 2) → ℝ) (s : ℝ) :
    ∫ φ, φ 0 * φ 1 ∂gibbsMeasure J (isingBlockMeasure (0 : Sym2 Unit → ℝ) fun _ ↦ s) =
      s ^ 2 * Real.tanh (J s(0, 1) * s ^ 2) := by
  -- The enlarged site set `Fin 2 × Unit` is a copy of `Fin 2`.
  have h := integral_mul_gibbsMeasure_fin_two
    (blockCoupling J (0 : Sym2 Unit → ℝ) (fun _ ↦ s) ∘ Sym2.map (Equiv.prodPUnit (Fin 2)).symm)
  rw [← gibbsMeasure_map_comp_equiv, integral_map (Measurable.aemeasurable (by fun_prop))
    (Measurable.aestronglyMeasurable (by fun_prop))] at h
  rw [gibbsMeasure_isingBlockMeasure, integral_map (Measurable.aemeasurable (by fun_prop))
    (Measurable.aestronglyMeasurable (by fun_prop))]
  simp only [Function.comp_apply, Equiv.prodPUnit_symm_apply, Sym2.map_mk, blockCoupling_mk,
    zero_ne_one, ↓reduceIte, ← sq] at h
  rw [← h, ← integral_const_mul]
  congr with σ
  simp only [Finset.univ_unique, Finset.sum_singleton]
  ring

end TauCeti.Examples.IsingBlock
