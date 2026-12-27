/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.MahlerMeasure.ChangeOfVariables
public import TauCeti.Analysis.MvPolynomial.MahlerMeasure.CoeffBound
public import TauCeti.Analysis.MvPolynomial.MahlerMeasure.Integer
public import TauCeti.Analysis.MvPolynomial.MahlerMeasure.Jensen
public import TauCeti.Analysis.MvPolynomial.MahlerMeasure.Landau

/-!
# Checks for the Mahler measure in several variables

Worked values and sanity checks of `MvPolynomial.torusPoint`, `MvPolynomial.logMahlerMeasure`
and `MvPolynomial.mahlerMeasure`, and of the theorems about them, on small polynomials in the
variables `x = X 0`, `y = X 1` (and `z = X 2`) with complex coefficients.

* **The definitions.** The torus point of the angles `0`, `1/2`, `1/4` has the coordinates `1`,
  `-1`, `i`. In any number of variables `m(2) = log 2`, `m(xᵢ) = 0`, `m(0) = 0` and
  `M(1) = 1`, `M(2) = 2`; `M(0) = 0` although `e^{m(0)} = 1`. With no variables `m(c) = log ‖c‖`.
  The zero set of `x - y` on the torus is null and `m(x - y) = 0`, while the zero set of `0` is
  not null.
* **Polynomials linear in `x`.** By `MvPolynomial.logMahlerMeasure_X_none_mul_add`,
  `m(y + (2 + y)x) = m(2 + y) = log 2`, an equality case of the leading-coefficient bound
  `MvPolynomial.logMahlerMeasure_leadingCoeff_le`; `m(xy - 3) = log 3 ≥ m(y) = 0`;
  `m(2 + xy) = log 2`; `m(3 + x + y + 2xy) = log 3`. The bound fails for a coefficient other than
  the leading one: `M(1 + 3x + x²) = (3 + √5)/2 < 3`.
* **Multiplicativity.** `m((1 + x + y)(2 + x)) = m(1 + x + y) + log 2`, and in one variable
  `m(x - 2) = log 2`; additivity of `m` needs `PQ ≠ 0`, since `m(0 · 2) = 0 ≠ m(0) + m(2)`.
* **Changes of variables.** `m(1 + x² + y³) = m(1 + x + y)`, and adjoining a variable `z` does not
  change `m(1 + x + y)`. Landau's inequality gives `M(1 + x + y) ≤ √3 < 2`, so the non-injective
  renaming `x, y ↦ x`, which gives `1 + 2x`, and the exponent `0` for `x`, which gives `2 + y`,
  both change the measure to `log 2`.
* **Coefficient bounds.** For `(1 + x)²(1 + y)`, which has `M = 1`, the coefficient `2` of `x`
  attains the bound `(2 choose 1)(1 choose 0) M`, and the length `L = 8` attains `2³ M`. The
  binomial factors are needed: `(1 + x)²` has the coefficient `2 > M = 1`. For `1 + x + y`,
  `M ≤ √3` and `L = 3 ≤ 2² M`; for `1 + x + y - xy`, `M ≤ ‖P‖₂ = 2 ≤ L = 4`.
* **Integer polynomials.** `m(1 + x + y) ≥ 0` and `m(1 + x + y - xy) ≥ 0`, and `M(x - y) = 1`
  attains the bound `M ≥ 1`, while the non-integral `1/2 + x/4` has `m = log (1/2) < 0`.

The closed forms `m(1 + x + y) = (3√3/4π) L(χ₋₃, 2)` (Smyth) and `m(1 + x + y - xy) = (2/π) G`
(Catalan's constant) are not proved here; only the bounds above are.

## References

* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, Cambridge University Press,
  2020, §3.1, pp. 30–36.
-/

open MeasureTheory MvPolynomial

public section

namespace TauCeti.Examples.MvPolynomialMahlerMeasure

/-! ### Values in one variable -/

section OneVariable

variable {σ : Type*} [Fintype σ]

/-- `m(2 + xᵢ) = log 2`. -/
private theorem logMahlerMeasure_two_add_X (i : σ) :
    logMahlerMeasure (2 + X i : MvPolynomial σ ℂ) = Real.log 2 := by
  rw [show (2 + X i : MvPolynomial σ ℂ) = C 1 * X i + C 2 by simp [add_comm, ← map_ofNat C 2],
    logMahlerMeasure_C_mul_X_add_C]
  norm_num

/-- `M(1 + xᵢ) = 1`. -/
private theorem mahlerMeasure_one_add_X (i : σ) :
    mahlerMeasure (1 + X i : MvPolynomial σ ℂ) = 1 := by
  rw [show (1 + X i : MvPolynomial σ ℂ) = C 1 * X i + C 1 by simp [add_comm],
    mahlerMeasure_C_mul_X_add_C]
  simp

end OneVariable

/-- In the variables `x = X 0`, `y = X 1`, the polynomial `x A(y) + B(y)` has the logarithmic
Mahler measure of `x_none A + B` in the variables `x_none`, `x_(some 0)`. -/
private theorem logMahlerMeasure_X_zero_mul_add (A B : MvPolynomial (Fin 1) ℂ) :
    logMahlerMeasure (X 0 * rename Fin.succ A + rename Fin.succ B) =
      logMahlerMeasure (X none * rename some A + rename some B) := by
  rw [← logMahlerMeasure_rename (finSuccEquiv 1).symm.injective]
  simp [rename_rename, Function.comp_def]

/-- The sum of `f` over the coefficients of `a + b x + c y + d xy`, for `f` vanishing at `0`. It
computes the length and the sum of the squared norms of the coefficients. -/
private theorem sum_support_bilinear (a b c d : ℂ) (f : ℂ → ℝ) (hf : f 0 = 0) :
    ∑ ν ∈ (C a + C b * X 0 + C c * X 1 + C d * (X 0 * X 1) : MvPolynomial (Fin 2) ℂ).support,
      f ((C a + C b * X 0 + C c * X 1 + C d * (X 0 * X 1) : MvPolynomial (Fin 2) ℂ).coeff ν) =
      f a + f b + f c + f d := by
  set e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  set e₁ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hP : (C a + C b * X 0 + C c * X 1 + C d * (X 0 * X 1) : MvPolynomial (Fin 2) ℂ) =
      monomial 0 a + monomial e₀ b + monomial e₁ c + monomial (e₀ + e₁) d := by
    simp only [X, C_apply, monomial_mul_monomial, mul_one, zero_add, e₀, e₁]
  have hcoeff (ν : Fin 2 →₀ ℕ) :
      (C a + C b * X 0 + C c * X 1 + C d * (X 0 * X 1) : MvPolynomial (Fin 2) ℂ).coeff ν =
        (if ν = 0 then a else 0) + (if ν = e₀ then b else 0) + (if ν = e₁ then c else 0) +
          (if ν = e₀ + e₁ then d else 0) := by
    simp only [hP, AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply, coeff_monomial]
  have hne : (0 : Fin 2 →₀ ℕ) ≠ e₀ ∧ (0 : Fin 2 →₀ ℕ) ≠ e₁ ∧ (0 : Fin 2 →₀ ℕ) ≠ e₀ + e₁ ∧
      e₀ ≠ e₁ ∧ e₀ ≠ e₀ + e₁ ∧ e₁ ≠ e₀ + e₁ := by
    simp only [e₀, e₁, ne_eq, Finsupp.ext_iff, Fin.forall_fin_two]
    simp
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hne
  rw [Finset.sum_subset (s₂ := {0, e₀, e₁, e₀ + e₁}) (fun ν hν ↦ ?_) fun ν _ hν ↦ by
    rw [notMem_support_iff.1 hν, hf]]
  · rw [Finset.sum_insert (by simp [h01, h02, h03]), Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton, hcoeff, hcoeff, hcoeff, hcoeff]
    simp only [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm,
      h13.symm, h23.symm, ite_true, ite_false, add_zero, zero_add, add_assoc]
  · rw [mem_support_iff, hcoeff] at hν
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! h
    simp [h.1, h.2.1, h.2.2.1, h.2.2.2] at hν

/-! ### The definitions -/

/-- The torus point of the zero angles is `(1, 1, 1)`. -/
example : torusPoint (0 : Fin 3 → ℝ) = fun _ ↦ 1 := torusPoint_zero

/-- The angle `1/2` gives the coordinate `-1`. -/
example {σ : Type*} {t : σ → ℝ} {i : σ} (h : t i = 1 / 2) : torusPoint t i = -1 := by
  rw [torusPoint_apply, h]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

/-- The angle `1/4` gives the coordinate `i`. -/
example {σ : Type*} {t : σ → ℝ} {i : σ} (h : t i = 1 / 4) : torusPoint t i = Complex.I := by
  rw [torusPoint_apply, h]
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

/-- `m(2) = log 2` in any number of variables. -/
example {σ : Type*} [Fintype σ] : logMahlerMeasure (2 : MvPolynomial σ ℂ) = Real.log 2 := by
  rw [← map_ofNat C 2, logMahlerMeasure_C]
  norm_num

/-- `m(xᵢ) = 0` in any number of variables. -/
example {σ : Type*} [Fintype σ] (i : σ) : logMahlerMeasure (X i : MvPolynomial σ ℂ) = 0 :=
  logMahlerMeasure_X i

/-- `m(0) = 0` in any number of variables. -/
example {σ : Type*} [Fintype σ] : logMahlerMeasure (0 : MvPolynomial σ ℂ) = 0 :=
  logMahlerMeasure_zero

/-- `M(1) = 1` in any number of variables. -/
example {σ : Type*} [Fintype σ] : mahlerMeasure (1 : MvPolynomial σ ℂ) = 1 := mahlerMeasure_one

/-- `M(2) = 2` in any number of variables. -/
example {σ : Type*} [Fintype σ] : mahlerMeasure (2 : MvPolynomial σ ℂ) = 2 := by
  rw [← map_ofNat C 2, mahlerMeasure_C]
  norm_num

/-- `M(0) = 0`, although `e^{m(0)} = 1`: the formula `M = e^m` needs `P ≠ 0`. -/
example {σ : Type*} [Fintype σ] :
    mahlerMeasure (0 : MvPolynomial σ ℂ) = 0 ∧
      Real.exp (logMahlerMeasure (0 : MvPolynomial σ ℂ)) = 1 := by
  simp

/-- The zero set of `0` on the torus is not null: the null-set theorem needs `P ≠ 0`. -/
example {σ : Type*} [Fintype σ] :
    volume {t : σ → ℝ | eval (torusPoint t) (0 : MvPolynomial σ ℂ) = 0} ≠ 0 := by
  simpa using isOpen_univ.measure_ne_zero volume Set.univ_nonempty

/-- With no variables, `m(c) = log ‖c‖`. -/
example {σ : Type*} [Fintype σ] [IsEmpty σ] (P : MvPolynomial σ ℂ) :
    logMahlerMeasure P = Real.log ‖P.coeff 0‖ := by
  rw [P.eq_C_of_isEmpty, logMahlerMeasure_C, coeff_C, ite_eq_left rfl]

/-- `x - y ≠ 0`. -/
private theorem X_sub_X_ne_zero : (X 0 - X 1 : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
  fun h ↦ by simpa using congrArg (fun P ↦ P.coeff (Finsupp.single 0 1)) h

/-- The zero set of `x - y` on the torus is a null set. -/
example :
    volume {t : Fin 2 → ℝ | eval (torusPoint t) (X 0 - X 1 : MvPolynomial (Fin 2) ℂ) = 0} = 0 :=
  volume_setOf_eval_torusPoint_eq_zero X_sub_X_ne_zero

/-- `m(x - y) = 0`. -/
theorem logMahlerMeasure_X_sub_X : logMahlerMeasure (X 0 - X 1 : MvPolynomial (Fin 2) ℂ) = 0 := by
  have h := logMahlerMeasure_X_zero_mul_add 1 (-X 0)
  rw [logMahlerMeasure_X_none_mul_add_of_ge (by simp)] at h
  simpa [sub_eq_add_neg] using h

/-! ### Polynomials linear in `x` and the leading coefficient -/

/-- `m(y + (2 + y)x) = log 2 = m(2 + y)`: equality in the leading-coefficient bound. -/
example : logMahlerMeasure (X 1 + (2 + X 1) * X 0 : MvPolynomial (Fin 2) ℂ) = Real.log 2 ∧
    logMahlerMeasure (2 + X 1 : MvPolynomial (Fin 2) ℂ) = Real.log 2 := by
  refine ⟨?_, logMahlerMeasure_two_add_X 1⟩
  have h := logMahlerMeasure_X_zero_mul_add (2 + X 0) (X 0)
  rw [logMahlerMeasure_X_none_mul_add_of_ge fun t ↦ ?_, logMahlerMeasure_two_add_X] at h
  · convert h using 2
    simp only [map_add, map_ofNat, rename_X, Fin.succ_zero_eq_one]
    ring
  · -- `‖2 + y‖ ≥ 2 - ‖y‖ = 1` on the circle.
    have := norm_sub_norm_le (2 : ℂ) (-torusPoint t 0)
    simp only [sub_neg_eq_add, norm_neg, norm_torusPoint_apply] at this
    simp only [eval_X, map_add, map_ofNat, norm_torusPoint_apply]
    norm_num at this
    linarith

/-- `m(xy - 3) = log 3`, at least the measure `m(y) = 0` of the leading coefficient `y`. -/
example : logMahlerMeasure (X 0 * X 1 - 3 : MvPolynomial (Fin 2) ℂ) = Real.log 3 ∧
    logMahlerMeasure (X 1 : MvPolynomial (Fin 2) ℂ) = 0 := by
  refine ⟨?_, logMahlerMeasure_X 1⟩
  have h := logMahlerMeasure_X_zero_mul_add (X 0) (C (-3))
  rw [logMahlerMeasure_X_none_mul_add_of_le fun t ↦ ?_, logMahlerMeasure_C] at h
  · simpa [sub_eq_add_neg, ← map_ofNat C 3] using h
  · simp

/-- `M(1 + 3x + x²) = (3 + √5)/2`: the roots are `(-3 ± √5)/2`. -/
theorem mahlerMeasure_one_add_three_mul_X_add_X_sq :
    mahlerMeasure (1 + 3 * X 0 + X 0 ^ 2 : MvPolynomial (Fin 2) ℂ) = (3 + Real.sqrt 5) / 2 := by
  set a : ℝ := (3 + Real.sqrt 5) / 2
  set b : ℝ := (3 - Real.sqrt 5) / 2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hab : (1 + 3 * X 0 + X 0 ^ 2 : MvPolynomial (Fin 2) ℂ) =
      (C 1 * X 0 + C (a : ℂ)) * (C 1 * X 0 + C (b : ℂ)) := by
    have hs : (a : ℂ) + b = 3 := by
      simp only [a, b]
      push_cast
      ring
    have hp : (a : ℂ) * b = 1 := by
      simp only [a, b]
      push_cast
      ring_nf
      rw [← Complex.ofReal_pow, h5]
      norm_num
    calc (1 + 3 * X 0 + X 0 ^ 2 : MvPolynomial (Fin 2) ℂ)
        = X 0 ^ 2 + C ((a : ℂ) + b) * X 0 + C ((a : ℂ) * b) := by
          rw [hs, hp, map_one, map_ofNat]
          ring
      _ = _ := by
          rw [map_add, map_mul, map_one]
          ring
  rw [hab, mahlerMeasure_mul, mahlerMeasure_C_mul_X_add_C, mahlerMeasure_C_mul_X_add_C]
  simp only [norm_one, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (by positivity), abs_of_pos (by simp only [b]; linarith),
    max_eq_right (by simp only [a]; nlinarith [Real.sqrt_nonneg 5]),
    max_eq_left (by simp only [b]; nlinarith [Real.sqrt_nonneg 5]), mul_one]

/-- The leading-coefficient bound fails for the middle coefficient `3` of `1 + 3x + x²`:
`m(1 + 3x + x²) < log 3 = m(3)`. -/
example : logMahlerMeasure (1 + 3 * X 0 + X 0 ^ 2 : MvPolynomial (Fin 2) ℂ) <
    logMahlerMeasure (C 3 : MvPolynomial (Fin 2) ℂ) := by
  rw [logMahlerMeasure_eq_log_mahlerMeasure, mahlerMeasure_one_add_three_mul_X_add_X_sq,
    logMahlerMeasure_C]
  have h5' : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact Real.log_lt_log (by positivity) (by norm_num; linarith)

/-- `m(2 + xy) = log 2`. -/
example : logMahlerMeasure (2 + X 0 * X 1 : MvPolynomial (Fin 2) ℂ) = Real.log 2 := by
  have h := logMahlerMeasure_X_zero_mul_add (X 0) (C 2)
  rw [logMahlerMeasure_X_none_mul_add_of_le fun t ↦ ?_, logMahlerMeasure_C] at h
  · convert h using 2
    · simp [add_comm, ← map_ofNat C 2]
    · norm_num
  · simp

/-- `m(3 + x + y + 2xy) = log 3`: on the circle `‖1 + 2y‖ ≤ ‖3 + y‖`. -/
example : logMahlerMeasure (3 + X 0 + X 1 + 2 * X 0 * X 1 : MvPolynomial (Fin 2) ℂ) =
    Real.log 3 := by
  have h := logMahlerMeasure_X_zero_mul_add (1 + 2 * X 0) (3 + X 0)
  rw [logMahlerMeasure_X_none_mul_add_of_le fun t ↦ ?_,
    show (3 + X 0 : MvPolynomial (Fin 1) ℂ) = C 1 * X 0 + C 3 by simp [add_comm, ← map_ofNat C 3],
    logMahlerMeasure_C_mul_X_add_C] at h
  · convert h using 2
    · simp only [map_add, map_mul, map_one, map_ofNat, rename_X, Fin.succ_zero_eq_one]
      ring
    · norm_num
  · -- With `y = u + iv`, `‖3 + y‖² - ‖1 + 2y‖² = 5 + 2u ≥ 3`.
    set y := torusPoint t 0
    have hy : y.re * y.re + y.im * y.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, norm_torusPoint_apply, one_pow]
    simp only [eval_X, map_add, map_mul, map_one, map_ofNat]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    have hre : -1 ≤ y.re := (abs_le.1 ((Complex.abs_re_le_norm y).trans_eq
      (norm_torusPoint_apply t 0))).1
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
      add_zero, zero_add]
    nlinarith

/-! ### Multiplicativity -/

/-- `1 + x + y ≠ 0`. -/
private theorem one_add_X_add_X_ne_zero : (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
  fun h ↦ by simpa using congrArg (eval 0) h

/-- `m((1 + x + y)(2 + x)) = m(1 + x + y) + log 2`. -/
example : logMahlerMeasure ((1 + X 0 + X 1) * (2 + X 0) : MvPolynomial (Fin 2) ℂ) =
    logMahlerMeasure (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ) + Real.log 2 := by
  rw [logMahlerMeasure_mul_eq_add_logMahlerMeasure (mul_ne_zero one_add_X_add_X_ne_zero
    fun h ↦ by simpa [← map_ofNat C 2] using congrArg (eval 0) h), logMahlerMeasure_two_add_X]

/-- In one variable, `m(x - 2) = log 2`. -/
example : logMahlerMeasure (X 0 - 2 : MvPolynomial (Fin 1) ℂ) = Real.log 2 := by
  rw [show (X 0 - 2 : MvPolynomial (Fin 1) ℂ) = C 1 * X 0 + C (-2) by
    simp [sub_eq_add_neg, ← map_ofNat C 2], logMahlerMeasure_C_mul_X_add_C]
  norm_num

/-- Additivity of `m` needs `PQ ≠ 0`: `m(0 · 2) = 0`, while `m(0) + m(2) = log 2 ≠ 0`. -/
example : logMahlerMeasure (0 * 2 : MvPolynomial (Fin 2) ℂ) = 0 ∧
    logMahlerMeasure (0 : MvPolynomial (Fin 2) ℂ) + logMahlerMeasure (2 : MvPolynomial (Fin 2) ℂ) =
      Real.log 2 ∧ Real.log 2 ≠ 0 := by
  refine ⟨by simp, ?_, by positivity⟩
  rw [logMahlerMeasure_zero, zero_add, ← map_ofNat C 2, logMahlerMeasure_C]
  norm_num

/-! ### Changes of variables -/

/-- `m(1 + x² + y³) = m(1 + x + y)`. -/
example : logMahlerMeasure (1 + X 0 ^ 2 + X 1 ^ 3 : MvPolynomial (Fin 2) ℂ) =
    logMahlerMeasure (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ) := by
  have h := logMahlerMeasure_aeval_X_pow (a := ![2, 3]) (fun i ↦ by fin_cases i <;> simp)
    (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ)
  simpa using h

/-- Adjoining a variable `z` does not change `m(1 + x + y)`. -/
example : logMahlerMeasure (1 + X 0 + X 1 : MvPolynomial (Fin 3) ℂ) =
    logMahlerMeasure (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ) := by
  have h := logMahlerMeasure_rename (Fin.castSucc_injective 2)
    (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ)
  simpa using h

/-- The length and the sum of the squared norms of the coefficients of `1 + x + y`. -/
private theorem sum_support_one_add_X_add_X (f : ℂ → ℝ) :
    ∑ ν ∈ (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ).support,
      f ((1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ).coeff ν) = 3 * f 1 := by
  -- Only the values of `f` at nonzero coefficients matter, so `f` may be taken to vanish at `0`.
  have h := sum_support_bilinear 1 1 1 0 (fun z ↦ if z = 0 then 0 else f z) (ite_eq_left rfl)
  simp only [map_one, one_mul, map_zero, zero_mul, add_zero, one_ne_zero, ite_true,
    ite_false] at h
  refine (Finset.sum_congr rfl fun ν hν ↦ ?_).trans (h.trans (by ring))
  exact (ite_eq_right (mem_support_iff.1 hν)).symm

/-- **Landau's inequality** for `1 + x + y`: `M(1 + x + y) ≤ √3`. -/
theorem mahlerMeasure_one_add_X_add_X_le :
    mahlerMeasure (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ) ≤ Real.sqrt 3 :=
  (mahlerMeasure_le_sqrt_sum_sq_norm_coeff _).trans_eq <| by
    rw [sum_support_one_add_X_add_X (‖·‖ ^ 2)]
    norm_num

/-- `m(1 + x + y) < log 2`. -/
theorem logMahlerMeasure_one_add_X_add_X_lt :
    logMahlerMeasure (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ) < Real.log 2 := by
  rw [logMahlerMeasure_eq_log_mahlerMeasure]
  refine Real.log_lt_log (mahlerMeasure_pos_of_ne_zero one_add_X_add_X_ne_zero)
    (mahlerMeasure_one_add_X_add_X_le.trans_lt ?_)
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The renaming `x, y ↦ x` is not injective: it carries `1 + x + y` to `1 + 2x`, of measure
`log 2 ≠ m(1 + x + y)`. -/
example : rename (fun _ ↦ 0) (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ) = 1 + 2 * X 0 ∧
    logMahlerMeasure (1 + 2 * X 0 : MvPolynomial (Fin 2) ℂ) = Real.log 2 ∧
    logMahlerMeasure (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ) ≠ Real.log 2 := by
  refine ⟨by simp only [map_add, map_one, rename_X]; ring, ?_,
    logMahlerMeasure_one_add_X_add_X_lt.ne⟩
  rw [show (1 + 2 * X 0 : MvPolynomial (Fin 2) ℂ) = C 2 * X 0 + C 1 by
    simp [add_comm, ← map_ofNat C 2], logMahlerMeasure_C_mul_X_add_C]
  norm_num

/-- The exponent `0` for `x` carries `1 + x + y` to `2 + y`, of measure `log 2 ≠ m(1 + x + y)`. -/
example : aeval (fun i ↦ (X i : MvPolynomial (Fin 2) ℂ) ^ ![0, 1] i)
      (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ) = 2 + X 1 ∧
    logMahlerMeasure (2 + X 1 : MvPolynomial (Fin 2) ℂ) = Real.log 2 ∧
    logMahlerMeasure (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ) ≠ Real.log 2 :=
  ⟨by simp; ring, logMahlerMeasure_two_add_X 1, logMahlerMeasure_one_add_X_add_X_lt.ne⟩

/-! ### Coefficient bounds -/

/-- `M((1 + x)²(1 + y)) = 1`. -/
private theorem mahlerMeasure_one_add_X_sq_mul :
    mahlerMeasure ((1 + X 0) ^ 2 * (1 + X 1) : MvPolynomial (Fin 2) ℂ) = 1 := by
  rw [mahlerMeasure_mul, mahlerMeasure_pow, mahlerMeasure_one_add_X, mahlerMeasure_one_add_X,
    one_pow, one_mul]

/-- The degrees of `(1 + x)²(1 + y)` in `x` and `y` are at most `2` and `1`. -/
private theorem degreeOf_one_add_X_sq_mul_le :
    ((1 + X 0) ^ 2 * (1 + X 1) : MvPolynomial (Fin 2) ℂ).degreeOf 0 ≤ 2 ∧
      ((1 + X 0) ^ 2 * (1 + X 1) : MvPolynomial (Fin 2) ℂ).degreeOf 1 ≤ 1 := by
  have h (i j : Fin 2) : (1 + X j : MvPolynomial (Fin 2) ℂ).degreeOf i ≤ if i = j then 1 else 0 :=
    (degreeOf_add_le _ _ _).trans (max_le (by rw [← C_1, degreeOf_C]; exact Nat.zero_le _)
      (by rw [degreeOf_X]))
  have h00 : (1 + X 0 : MvPolynomial (Fin 2) ℂ).degreeOf 0 ≤ 1 := by simpa using h 0 0
  have h01 : (1 + X 1 : MvPolynomial (Fin 2) ℂ).degreeOf 0 ≤ 0 := by simpa using h 0 1
  have h10 : (1 + X 0 : MvPolynomial (Fin 2) ℂ).degreeOf 1 ≤ 0 := by simpa using h 1 0
  have h11 : (1 + X 1 : MvPolynomial (Fin 2) ℂ).degreeOf 1 ≤ 1 := by simpa using h 1 1
  have p0 := degreeOf_pow_le 0 (1 + X 0 : MvPolynomial (Fin 2) ℂ) 2
  have p1 := degreeOf_pow_le 1 (1 + X 0 : MvPolynomial (Fin 2) ℂ) 2
  have m0 := degreeOf_mul_le 0 ((1 + X 0) ^ 2 : MvPolynomial (Fin 2) ℂ) (1 + X 1)
  have m1 := degreeOf_mul_le 1 ((1 + X 0) ^ 2 : MvPolynomial (Fin 2) ℂ) (1 + X 1)
  constructor <;> nlinarith

/-- The coefficient `2` of `x` in `(1 + x)²(1 + y)` attains the coefficient bound
`(2 choose 1)(1 choose 0) M`. -/
example : ‖((1 + X 0) ^ 2 * (1 + X 1) : MvPolynomial (Fin 2) ℂ).coeff (Finsupp.single 0 1)‖ = 2 ∧
    ‖((1 + X 0) ^ 2 * (1 + X 1) : MvPolynomial (Fin 2) ℂ).coeff (Finsupp.single 0 1)‖ =
      (∏ i, ((((1 + X 0) ^ 2 * (1 + X 1) : MvPolynomial (Fin 2) ℂ).degreeOf i).choose
        (Finsupp.single 0 1 i) : ℝ)) *
        mahlerMeasure ((1 + X 0) ^ 2 * (1 + X 1) : MvPolynomial (Fin 2) ℂ) := by
  have hc : ‖((1 + X 0) ^ 2 * (1 + X 1) : MvPolynomial (Fin 2) ℂ).coeff (Finsupp.single 0 1)‖ =
      2 := by
    simp [add_pow_two, mul_add, add_mul, coeff_X, coeff_one, coeff_mul_X', coeff_X_pow,
      Finsupp.single_eq_single_iff]
  refine ⟨hc, le_antisymm (norm_coeff_le_prod_choose_mul_mahlerMeasure _ _) ?_⟩
  rw [mahlerMeasure_one_add_X_sq_mul, mul_one, hc, Fin.prod_univ_two]
  simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, mul_one]
  exact_mod_cast degreeOf_one_add_X_sq_mul_le.1

/-- The length `L = 8` of `(1 + x)²(1 + y)` attains the bound `2^(2 + 1) M`. -/
example : ∑ ν ∈ ((1 + X 0) ^ 2 * (1 + X 1) : MvPolynomial (Fin 2) ℂ).support,
      ‖((1 + X 0) ^ 2 * (1 + X 1) : MvPolynomial (Fin 2) ℂ).coeff ν‖ = 8 ∧
    ∑ ν ∈ ((1 + X 0) ^ 2 * (1 + X 1) : MvPolynomial (Fin 2) ℂ).support,
      ‖((1 + X 0) ^ 2 * (1 + X 1) : MvPolynomial (Fin 2) ℂ).coeff ν‖ =
      2 ^ (∑ i, ((1 + X 0) ^ 2 * (1 + X 1) : MvPolynomial (Fin 2) ℂ).degreeOf i) *
        mahlerMeasure ((1 + X 0) ^ 2 * (1 + X 1) : MvPolynomial (Fin 2) ℂ) := by
  obtain ⟨hd₀, hd₁⟩ := degreeOf_one_add_X_sq_mul_le
  set P : MvPolynomial (Fin 2) ℂ := (1 + X 0) ^ 2 * (1 + X 1)
  -- `8 = ‖P(1, 1)‖ ≤ L(P) ≤ 2^(d₀ + d₁) M(P) ≤ 2³`.
  have h8 : 8 ≤ ∑ ν ∈ P.support, ‖P.coeff ν‖ := by
    refine le_of_eq_of_le ?_ (norm_eval_torusPoint_le P 0)
    simp only [P, torusPoint_zero, map_mul, map_pow, map_add, map_one, eval_X, Pi.one_apply]
    norm_num
  have hd : 2 ^ (∑ i, P.degreeOf i) * mahlerMeasure P ≤ 8 := by
    rw [mahlerMeasure_one_add_X_sq_mul, mul_one, Fin.sum_univ_two]
    calc (2 : ℝ) ^ (P.degreeOf 0 + P.degreeOf 1) ≤ 2 ^ 3 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 8 := by norm_num
  have hL := (mahlerMeasure_le_sum_norm_coeff_le P).2
  exact ⟨le_antisymm (hL.trans hd) h8, le_antisymm hL (hd.trans h8)⟩

/-- The binomial factors are needed: `(1 + x)²` has the coefficient `2` of `x`, larger than its
Mahler measure `1`. -/
example : mahlerMeasure ((1 + X 0) ^ 2 : MvPolynomial (Fin 2) ℂ) = 1 ∧
    ‖((1 + X 0) ^ 2 : MvPolynomial (Fin 2) ℂ).coeff (Finsupp.single 0 1)‖ = 2 := by
  refine ⟨by rw [mahlerMeasure_pow, mahlerMeasure_one_add_X, one_pow], ?_⟩
  simp [add_pow_two, two_mul, coeff_X, coeff_one, coeff_X_pow, Finsupp.single_eq_single_iff]
  norm_num

/-- For `1 + x + y`: `M ≤ √3`, `L = 3 ≤ 2² M`. -/
example : mahlerMeasure (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ) ≤ Real.sqrt 3 ∧
    ∑ ν ∈ (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ).support,
      ‖(1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ).coeff ν‖ = 3 ∧
    3 ≤ 2 ^ 2 * mahlerMeasure (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ) := by
  have hL : ∑ ν ∈ (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ).support,
      ‖(1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ).coeff ν‖ = 3 := by
    rw [sum_support_one_add_X_add_X (‖·‖), norm_one, mul_one]
  have h1 : 1 ≤ mahlerMeasure (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ) := by
    have h := one_le_mahlerMeasure_map_int (σ := Fin 2) (P := 1 + X 0 + X 1)
      fun h ↦ by simpa using congrArg (eval 0) h
    rwa [map_add, map_add, map_one, map_X, map_X] at h
  exact ⟨mahlerMeasure_one_add_X_add_X_le, hL, by linarith⟩

/-- The coefficients of `1 + x + y - xy`. -/
private theorem sum_support_one_add_X_add_X_sub (f : ℂ → ℝ) (hf : f (-1) = f 1) :
    ∑ ν ∈ (1 + X 0 + X 1 - X 0 * X 1 : MvPolynomial (Fin 2) ℂ).support,
      f ((1 + X 0 + X 1 - X 0 * X 1 : MvPolynomial (Fin 2) ℂ).coeff ν) = 4 * f 1 := by
  -- Only the values of `f` at nonzero coefficients matter, so `f` may be taken to vanish at `0`.
  have h := sum_support_bilinear 1 1 1 (-1) (fun z ↦ if z = 0 then 0 else f z) (ite_eq_left rfl)
  simp only [map_one, one_mul, map_neg, neg_one_mul, ← sub_eq_add_neg, one_ne_zero,
    neg_eq_zero, ite_false, hf] at h
  refine (Finset.sum_congr rfl fun ν hν ↦ ?_).trans (h.trans (by ring))
  exact (ite_eq_right (mem_support_iff.1 hν)).symm

/-- For `1 + x + y - xy`: `M ≤ ‖P‖₂ = 2 ≤ L = 4`. -/
example : mahlerMeasure (1 + X 0 + X 1 - X 0 * X 1 : MvPolynomial (Fin 2) ℂ) ≤ 2 ∧
    ∑ ν ∈ (1 + X 0 + X 1 - X 0 * X 1 : MvPolynomial (Fin 2) ℂ).support,
      ‖(1 + X 0 + X 1 - X 0 * X 1 : MvPolynomial (Fin 2) ℂ).coeff ν‖ = 4 := by
  constructor
  · refine (mahlerMeasure_le_sqrt_sum_sq_norm_coeff _).trans_eq ?_
    rw [sum_support_one_add_X_add_X_sub (‖·‖ ^ 2) (by simp), norm_one, one_pow,
      mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [sum_support_one_add_X_add_X_sub (‖·‖) (by simp), norm_one, mul_one]

/-! ### Integer polynomials -/

/-- `m(1 + x + y) ≥ 0`. -/
example : 0 ≤ logMahlerMeasure (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ) := by
  have h := logMahlerMeasure_map_int_nonneg (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℤ)
  rwa [map_add, map_add, map_one, map_X, map_X] at h

/-- `M(x - y) = 1`: equality in the bound `M(P) ≥ 1` for integer `P ≠ 0`. -/
example : mahlerMeasure (X 0 - X 1 : MvPolynomial (Fin 2) ℂ) = 1 := by
  rw [mahlerMeasure_of_ne_zero X_sub_X_ne_zero, logMahlerMeasure_X_sub_X, Real.exp_zero]

/-- `m(1 + x + y - xy) ≥ 0`. -/
example : 0 ≤ logMahlerMeasure (1 + X 0 + X 1 - X 0 * X 1 : MvPolynomial (Fin 2) ℂ) := by
  have h := logMahlerMeasure_map_int_nonneg (1 + X 0 + X 1 - X 0 * X 1 : MvPolynomial (Fin 2) ℤ)
  rwa [map_sub, map_add, map_add, map_one, map_mul, map_X, map_X] at h

/-- The polynomial `1/2 + x/4` is not integral, and `m(1/2 + x/4) = log (1/2) < 0`. -/
example : logMahlerMeasure (C (1 / 2) + C (1 / 4) * X 0 : MvPolynomial (Fin 2) ℂ) =
      Real.log (1 / 2) ∧ Real.log (1 / 2) < 0 := by
  refine ⟨?_, Real.log_neg (by norm_num) (by norm_num)⟩
  rw [add_comm, logMahlerMeasure_C_mul_X_add_C]
  norm_num

end TauCeti.Examples.MvPolynomialMahlerMeasure
