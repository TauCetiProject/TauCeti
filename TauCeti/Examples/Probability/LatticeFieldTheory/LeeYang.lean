/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LatticeFieldTheory.Ising.LeeYang

import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Examples.Probability.LatticeFieldTheory.IsingBlock
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# The Lee–Yang theorem on one and two sites

On one site the Ising partition function in the field `h` is `cosh h`, whose zeros are purely
imaginary. The zero `h = iπ/2` shows that the hypothesis `0 < Re h_x` of
`TauCeti.LatticeFieldTheory.leeYang` cannot be weakened to `0 ≤ Re h_x`.

On two sites with coupling `J` and equal fields `h` it is `½ (e^J cosh (2h) + e^{-J})`. For the
antiferromagnetic coupling `J = -(log 2) / 2` it vanishes at `h = ½ log (2 + √3) + iπ/2`, whose real
part is positive, so the Lee–Yang theorem needs a ferromagnetic coupling.

For a block of two spins with coupling `(log 3) / 2` and the weights `1` and `-1`, the Laplace
transform is `(3 + cosh (2h)) / 4`, which vanishes at `h = ½ log (3 + 2√2) + iπ/2`. So the Lee–Yang
property of Ising-block measures needs nonnegative weights.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.LatticeFieldTheory TauCeti.Probability

namespace TauCeti.Examples.LeeYang

/-- On one site, the Ising partition function in the field `h` is `cosh h`. -/
theorem complexPartitionFunction_unit (J : Sym2 Unit → ℝ) (h : Unit → ℂ) :
    complexPartitionFunction J rademacherMeasure h = Complex.cosh (h ()) := by
  rw [complexPartitionFunction_of_subsingleton, Fintype.prod_unique, complexMGF,
    integral_rademacherMeasure, Complex.cosh]
  simp
  ring

/-- Fields with real part zero are not allowed in the Lee–Yang theorem: on one site the partition
function vanishes in the field `iπ/2`. -/
theorem complexPartitionFunction_unit_pi_div_two_mul_I (J : Sym2 Unit → ℝ) :
    complexPartitionFunction J rademacherMeasure (fun _ ↦ Real.pi / 2 * Complex.I) = 0 := by
  rw [complexPartitionFunction_unit, Complex.cosh_mul_I, Complex.cos_pi_div_two]

/-- On two sites with coupling `J` and equal fields `h`, the Ising partition function is
`½ (e^J cosh (2h) + e^{-J})`. -/
theorem complexPartitionFunction_fin_two (J : Sym2 (Fin 2) → ℝ) (h : ℂ) :
    complexPartitionFunction J rademacherMeasure (fun _ ↦ h) =
      (Complex.exp (J s(0, 1)) * Complex.cosh (2 * h) + Complex.exp (-J s(0, 1))) / 2 := by
  rw [complexPartitionFunction_rademacherMeasure, Fintype.sum_finTwoArrow]
  simp only [IsingBlock.hamiltonian_fin_two, UnitsInt.univ,
    Finset.sum_pair (show (1 : ℤˣ) ≠ -1 by decide), Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, mul_one, mul_neg,
    neg_neg, Fintype.card_fin, Complex.exp_add, Complex.exp_neg, Complex.cosh, two_mul,
    Complex.ofReal_neg]
  field_simp [Complex.exp_ne_zero]
  ring

/-- If `x ≥ 1`, then `cosh (2h) = -x` at `h = ½ log (x + √(x² - 1)) + iπ/2`. -/
theorem cosh_two_mul_half_log_add {x y : ℝ} (hx : 0 < x + y) (hxy : (x + y) * (x - y) = 1) :
    Complex.cosh (2 * ((Real.log (x + y) / 2 : ℝ) + Real.pi / 2 * Complex.I)) = -x := by
  have h : (2 * ((Real.log (x + y) / 2 : ℝ) + Real.pi / 2 * Complex.I) : ℂ) =
      (Real.log (x + y) : ℝ) + Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.cosh_add_pi_mul_I, ← Complex.ofReal_cosh, Real.cosh_log hx,
    inv_eq_of_mul_eq_one_right hxy]
  push_cast
  ring

/-- The antiferromagnetic coupling `-(log 2) / 2` on two sites has a zero in the open right
half-plane, at `h = ½ log (2 + √3) + iπ/2`. -/
theorem complexPartitionFunction_antiferromagnetic :
    0 < ((Real.log (2 + √3) / 2 : ℝ) + Real.pi / 2 * Complex.I : ℂ).re ∧
      complexPartitionFunction (fun _ : Sym2 (Fin 2) ↦ -(Real.log 2 / 2)) rademacherMeasure
        (fun _ ↦ (Real.log (2 + √3) / 2 : ℝ) + Real.pi / 2 * Complex.I) = 0 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · have := Real.log_pos (show 1 < 2 + √3 by linarith [Real.sqrt_nonneg 3])
    simpa using this
  rw [complexPartitionFunction_fin_two,
    cosh_two_mul_half_log_add (by positivity) (by linear_combination -h3)]
  -- With `a = exp ((log 2) / 2)`, the value is `(-2 a⁻¹ + a) / 2`, and `a² = 2`.
  have ha : Complex.exp ((Real.log 2 / 2 : ℝ)) * Complex.exp ((Real.log 2 / 2 : ℝ)) = 2 := by
    rw [← Complex.exp_add, ← Complex.ofReal_add, add_halves, ← Complex.ofReal_exp,
      Real.exp_log two_pos]
    norm_num
  rw [Complex.ofReal_neg, neg_neg, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]
  push_cast at ha ⊢
  linear_combination ha

/-- The block of two Ising spins with weights `1` and `-1` and coupling `(log 3) / 2` has the
Laplace transform `(3 + cosh (2h)) / 4`. -/
theorem complexMGF_mixed_sign (h : ℂ) :
    complexMGF id (isingBlockMeasure (fun _ : Sym2 (Fin 2) ↦ Real.log 3 / 2) ![1, -1]) h =
      (3 + Complex.cosh (2 * h)) / 4 := by
  have hint (a : ℝ) : Integrable (fun φ : ℝ ↦ Complex.exp (h * (id φ : ℝ))) (Measure.dirac a) :=
    integrable_dirac (by simp)
  rw [IsingBlock.isingBlockMeasure_mixed_sign, complexMGF, integral_add_measure
    ((hint 0).smul_measure ENNReal.ofReal_ne_top)
    (((hint 2).add_measure (hint (-2))).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_add_measure (hint 2) (hint (-2)),
    integral_dirac, integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num), Complex.cosh]
  simp only [id_eq, Complex.real_smul, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  push_cast
  ring_nf

/-- The weights of an Ising block must be nonnegative in the Lee–Yang property: the block with
weights `1` and `-1` and coupling `(log 3) / 2` has a zero of its Laplace transform in the open
right half-plane, at `h = ½ log (3 + 2√2) + iπ/2`. -/
theorem complexMGF_mixed_sign_eq_zero :
    0 < ((Real.log (3 + 2 * √2) / 2 : ℝ) + Real.pi / 2 * Complex.I : ℂ).re ∧
      complexMGF id (isingBlockMeasure (fun _ : Sym2 (Fin 2) ↦ Real.log 3 / 2) ![1, -1])
        ((Real.log (3 + 2 * √2) / 2 : ℝ) + Real.pi / 2 * Complex.I) = 0 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · have := Real.log_pos (show 1 < 3 + 2 * √2 by linarith [Real.sqrt_nonneg 2])
    simpa using this
  rw [complexMGF_mixed_sign,
    cosh_two_mul_half_log_add (by positivity) (by linear_combination -4 * h2)]
  norm_num

end TauCeti.Examples.LeeYang
