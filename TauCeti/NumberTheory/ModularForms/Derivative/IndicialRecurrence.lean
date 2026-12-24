/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95@gmail.com
-/
module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.E2.QExpansion
public import TauCeti.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.PowerSeries.Derivative

import Mathlib.Tactic

/-!
# Formal indicial recurrences for iterated Serre-type operators

This file isolates the triangular coefficient calculation for iterated Serre operators. Solutions
are sought in Frobenius form `q^α · f`, with `f ∈ ℂ⟦X⟧`; consequently, `serreStep` and `operator`
are the `q^α`-conjugated operators acting on `f`. The intended Serre series is `E₂`, although the
formal recurrence is stated for any series with constant coefficient one. Modular differential
operators are the intended special case: `e = formalE2` and each coefficient `b j` is modular
of weight `2 * (s - j)`. The recurrence itself does not impose these modularity conditions.

The main results decompose every operator coefficient into its indicial diagonal term and an
explicit lower-coefficient residual, characterize resonant coefficient equations, and construct
the unique formal solution with prescribed constant coefficient, assuming the index-zero
indicial condition and nonresonance at every positive index. Without the nonresonance
assumption, a formal solution of the equation, or of its inhomogeneous form `operator f = h`, is
determined by its coefficients at the resonant indices, and values prescribed there extend to a
formal solution exactly when, at every resonant index, the operator residual equals the
coefficient of `h`; this is the finite obstruction to extending the coefficients through that
index. No convergence or automorphy conclusion is drawn from the recurrence, and
logarithmic solutions are not considered.
-/

public noncomputable section

open scoped ArithmeticFunction.sigma BigOperators

namespace TauCeti
namespace FormalSerre

open PowerSeries

/-- The weight used by the `j`th Serre step, viewed as a complex scalar and divided by `12`. -/
def serreStepWeight (k : ℤ) (j : ℕ) : ℂ := ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12

theorem serreStepWeight_def (k : ℤ) (j : ℕ) :
    serreStepWeight k j = ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12 := by
  rw [serreStepWeight]

/-- The diagonal coefficient of the `j`th Serre step at coefficient number `n`. -/
def serreDiagonal (k : ℤ) (α : ℂ) (j n : ℕ) : ℂ := α + n - serreStepWeight k j

theorem serreDiagonal_def (k : ℤ) (α : ℂ) (j n : ℕ) :
    serreDiagonal k α j n = α + n - serreStepWeight k j := by
  rw [serreDiagonal]

/-- The `q^α`-conjugated formal operator `α + q d/dq - (w/12)e` at weight `w`. -/
noncomputable def serreStep (w : ℤ) (α : ℂ) (e f : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  C α * f + X * PowerSeries.derivative f - C ((w : ℂ) / 12) * (e * f)

/-- The formal Serre step as an explicit series expression, without a premise on `e`. -/
theorem serreStep_def (w : ℤ) (α : ℂ) (e f : ℂ⟦X⟧) :
    serreStep w α e f =
      C α * f + X * PowerSeries.derivative f - C ((w : ℂ) / 12) * (e * f) := by
  rw [serreStep]

/-- Coefficient formula for one formal Serre step. -/
theorem coeff_serreStep (w : ℤ) (α : ℂ) (e f : ℂ⟦X⟧) (he : coeff 0 e = 1) (n : ℕ) :
    coeff n (serreStep w α e f) =
      (α + n - (w : ℂ) / 12) * coeff n f -
        (w : ℂ) / 12 * lowerConvolution e (fun m ↦ coeff m f) n := by
  rw [serreStep, map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_X_mul_derivative,
    coeff_mul_eq_coeff_zero_mul_add_lowerConvolution, he]
  simp only [one_mul]
  ring

/-- The iterated formal Serre operator, with the weight raised by `2` after every step. -/
noncomputable def serreIterate (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) : ℕ → ℂ⟦X⟧ → ℂ⟦X⟧
  | 0, f => f
  | j + 1, f => serreStep (k + 2 * (j : ℤ)) α e (serreIterate k α e j f)

@[simp]
theorem serreIterate_zero (k : ℤ) (α : ℂ) (e f : ℂ⟦X⟧) : serreIterate k α e 0 f = f := by
  rw [serreIterate]

@[simp]
theorem serreIterate_succ (k : ℤ) (α : ℂ) (e f : ℂ⟦X⟧) (j : ℕ) :
    serreIterate k α e (j + 1) f =
      serreStep (k + 2 * (j : ℤ)) α e (serreIterate k α e j f) := by
  rw [serreIterate]

/-- The product of the diagonal factors in the first `j` Serre steps. -/
def indicialFactor (k : ℤ) : ℕ → ℂ → ℂ
  | 0, _ => 1
  | j + 1, z => (z - serreStepWeight k j) * indicialFactor k j z

@[simp]
theorem indicialFactor_zero (k : ℤ) (z : ℂ) : indicialFactor k 0 z = 1 := by
  rw [indicialFactor]

@[simp]
theorem indicialFactor_succ (k : ℤ) (j : ℕ) (z : ℂ) :
    indicialFactor k (j + 1) z = (z - serreStepWeight k j) * indicialFactor k j z := by
  rw [indicialFactor]

/-- The explicit finite-convolution residual for the `j`fold iterated Serre operator. -/
def iterateResidual (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) : ℕ → ℕ → (ℕ → ℂ) → ℂ
  | 0, _, _ => 0
  | j + 1, n, c =>
      serreDiagonal k α j n * iterateResidual k α e j n c - serreStepWeight k j *
        lowerConvolution e (fun m ↦
          indicialFactor k j (α + m) * c m + iterateResidual k α e j m c) n

@[simp]
theorem iterateResidual_order_zero (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (n : ℕ) (c : ℕ → ℂ) :
    iterateResidual k α e 0 n c = 0 := by
  rw [iterateResidual]

@[simp]
theorem iterateResidual_order_succ (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (j n : ℕ)
    (c : ℕ → ℂ) :
    iterateResidual k α e (j + 1) n c =
      serreDiagonal k α j n * iterateResidual k α e j n c - serreStepWeight k j *
        lowerConvolution e (fun m ↦
          indicialFactor k j (α + m) * c m + iterateResidual k α e j m c) n := by
  rw [iterateResidual]

/-- An iterate residual depends only on coefficients below its current index. -/
theorem iterateResidual_congr {k : ℤ} {α : ℂ} {e : ℂ⟦X⟧} {j n : ℕ} {c d : ℕ → ℂ}
    (h : ∀ m < n, c m = d m) :
    iterateResidual k α e j n c = iterateResidual k α e j n d := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
      have hconv : lowerConvolution e (fun m ↦
          indicialFactor k j (α + m) * c m + iterateResidual k α e j m c) n =
          lowerConvolution e (fun m ↦
            indicialFactor k j (α + m) * d m + iterateResidual k α e j m d) n := by
        apply lowerConvolution_congr
        intro m hm
        rw [h m hm, ih]
        intro r hr
        exact h r (hr.trans hm)
      rw [iterateResidual, iterateResidual, ih h, hconv]

/-- Every iterate residual vanishes at coefficient zero. -/
@[simp]
theorem iterateResidual_zero (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (j : ℕ) (c : ℕ → ℂ) :
    iterateResidual k α e j 0 c = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [iterateResidual, ih]

/-- Coefficient formula for a weight-indexed iterate of the formal Serre operator. -/
theorem coeff_serreIterate (k : ℤ) (α : ℂ) (e f : ℂ⟦X⟧) (he : coeff 0 e = 1)
    (j n : ℕ) :
    coeff n (serreIterate k α e j f) =
      indicialFactor k j (α + n) * coeff n f +
        iterateResidual k α e j n (fun m ↦ coeff m f) := by
  induction j generalizing n with
  | zero => simp [serreIterate, indicialFactor, iterateResidual]
  | succ j ih =>
      rw [serreIterate, coeff_serreStep _ _ _ _ he, ih n]
      have hconv := lowerConvolution_congr (a := e) (n := n)
        (c := fun m ↦ coeff m (serreIterate k α e j f))
        (d := fun m ↦ indicialFactor k j (α + m) * coeff m f +
          iterateResidual k α e j m (fun r ↦ coeff r f))
        (fun m _ ↦ ih m)
      rw [hconv, iterateResidual, indicialFactor]
      simp only [serreDiagonal, serreStepWeight]
      ring

/-- The `q^α`-conjugate of a monic formal Serre-type operator of order `s`, with arbitrary
formal coefficients `b`. The modular case takes `e = formalE2` and each `b j` modular of
weight `2 * (s - j)`; these are not hypotheses of this formal definition. -/
noncomputable def operator (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (f : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  serreIterate k α e s f + ∑ j : Fin s, b j * serreIterate k α e j f

/-- The formal operator as an explicit series expression, without a premise on `e`. -/
theorem operator_def (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (f : ℂ⟦X⟧) :
    operator k α e s b f =
      serreIterate k α e s f + ∑ j : Fin s, b j * serreIterate k α e j f := by
  rw [operator]

/-- The indicial polynomial, evaluated at `z`. -/
def indicialPolynomialEval (k : ℤ) (s : ℕ) (b : Fin s → ℂ⟦X⟧) (z : ℂ) : ℂ :=
  indicialFactor k s z + ∑ j : Fin s, coeff 0 (b j) * indicialFactor k j z

theorem indicialPolynomialEval_def (k : ℤ) (s : ℕ) (b : Fin s → ℂ⟦X⟧) (z : ℂ) :
    indicialPolynomialEval k s b z =
      indicialFactor k s z + ∑ j : Fin s, coeff 0 (b j) * indicialFactor k j z := by
  rw [indicialPolynomialEval]

/-- The explicit residual of the full operator. Every convolution is finite. -/
def operatorResidual (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (n : ℕ) (c : ℕ → ℂ) : ℂ :=
  iterateResidual k α e s n c + ∑ j : Fin s,
    (coeff 0 (b j) * iterateResidual k α e j n c +
      lowerConvolution (b j) (fun m ↦
        indicialFactor k j (α + m) * c m + iterateResidual k α e j m c) n)

theorem operatorResidual_def (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (n : ℕ) (c : ℕ → ℂ) :
    operatorResidual k α e s b n c =
      iterateResidual k α e s n c + ∑ j : Fin s,
        (coeff 0 (b j) * iterateResidual k α e j n c +
          lowerConvolution (b j) (fun m ↦
            indicialFactor k j (α + m) * c m + iterateResidual k α e j m c) n) := by
  rw [operatorResidual]

/-- The full operator residual depends only on coefficients below its current index. -/
theorem operatorResidual_congr {k : ℤ} {α : ℂ} {e : ℂ⟦X⟧} {s : ℕ}
    {b : Fin s → ℂ⟦X⟧} {n : ℕ} {c d : ℕ → ℂ} (h : ∀ m < n, c m = d m) :
    operatorResidual k α e s b n c = operatorResidual k α e s b n d := by
  rw [operatorResidual, operatorResidual, iterateResidual_congr h]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hiter := iterateResidual_congr (k := k) (α := α) (e := e) (j := (j : ℕ)) h
  have hconv : lowerConvolution (b j) (fun m ↦
      indicialFactor k j (α + m) * c m + iterateResidual k α e j m c) n =
      lowerConvolution (b j) (fun m ↦
        indicialFactor k j (α + m) * d m + iterateResidual k α e j m d) n := by
    apply lowerConvolution_congr
    intro m hm
    rw [h m hm, iterateResidual_congr]
    intro r hr
    exact h r (hr.trans hm)
  rw [hiter, hconv]

/-- The full operator residual vanishes at coefficient zero. -/
@[simp]
theorem operatorResidual_zero (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (c : ℕ → ℂ) : operatorResidual k α e s b 0 c = 0 := by
  simp [operatorResidual]

/-- Every operator coefficient is its indicial diagonal term plus the explicit lower residual. -/
theorem coeff_operator (k : ℤ) (α : ℂ) (e f : ℂ⟦X⟧) (he : coeff 0 e = 1)
    (s : ℕ) (b : Fin s → ℂ⟦X⟧) (n : ℕ) :
    coeff n (operator k α e s b f) =
      indicialPolynomialEval k s b (α + n) * coeff n f +
        operatorResidual k α e s b n (fun m ↦ coeff m f) := by
  rw [operator, map_add, map_sum, coeff_serreIterate k α e f he s n]
  simp_rw [coeff_mul_eq_coeff_zero_mul_add_lowerConvolution, coeff_serreIterate k α e f he]
  have hsum : (∑ j : Fin s,
      (coeff 0 (b j) *
          (indicialFactor k j (α + n) * coeff n f +
            iterateResidual k α e j n (fun m ↦ coeff m f)) +
        lowerConvolution (b j) (fun m ↦
          indicialFactor k j (α + m) * coeff m f +
            iterateResidual k α e j m (fun r ↦ coeff r f)) n)) =
      (∑ j : Fin s, coeff 0 (b j) * indicialFactor k j (α + n) * coeff n f) +
        ∑ j : Fin s, (coeff 0 (b j) * iterateResidual k α e j n (fun m ↦ coeff m f) +
          lowerConvolution (b j) (fun m ↦
            indicialFactor k j (α + m) * coeff m f +
              iterateResidual k α e j m (fun r ↦ coeff r f)) n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  simp only [indicialPolynomialEval, operatorResidual]
  rw [add_mul, Finset.sum_mul]
  ring

/-- At index zero only the indicial diagonal term remains. -/
theorem coeff_zero_operator (k : ℤ) (α : ℂ) (e f : ℂ⟦X⟧) (he : coeff 0 e = 1)
    (s : ℕ) (b : Fin s → ℂ⟦X⟧) :
    coeff 0 (operator k α e s b f) = indicialPolynomialEval k s b α * coeff 0 f := by
  simpa using coeff_operator k α e f he s b 0

/-- A formal solution with nonzero constant coefficient has an indicial root at `α`. -/
theorem indicialPolynomialEval_eq_zero_of_solution (k : ℤ) (α : ℂ) (e f : ℂ⟦X⟧)
    (he : coeff 0 e = 1) (s : ℕ) (b : Fin s → ℂ⟦X⟧)
    (hf : operator k α e s b f = 0) (hc : coeff 0 f ≠ 0) :
    indicialPolynomialEval k s b α = 0 := by
  have h := congrArg (coeff 0) hf
  rw [coeff_zero_operator k α e f he s b] at h
  simp only [map_zero] at h
  exact (mul_eq_zero.mp h).resolve_right hc

/-- At a resonant index, the coefficient equation is exactly residual vanishing. -/
theorem coeff_operator_eq_zero_iff_of_indicialPolynomialEval_eq_zero
    (k : ℤ) (α : ℂ) (e f : ℂ⟦X⟧)
    (he : coeff 0 e = 1) (s : ℕ) (b : Fin s → ℂ⟦X⟧) (n : ℕ)
    (hres : indicialPolynomialEval k s b (α + n) = 0) :
    coeff n (operator k α e s b f) = 0 ↔
      operatorResidual k α e s b n (fun m ↦ coeff m f) = 0 := by
  rw [coeff_operator k α e f he s b n, hres, zero_mul, zero_add]

/-- At a resonant index, the current equation is independent of the current and higher inputs. -/
theorem coeff_operator_congr_of_indicialPolynomialEval_eq_zero
    (k : ℤ) (α : ℂ) (e f g : ℂ⟦X⟧)
    (he : coeff 0 e = 1) (s : ℕ) (b : Fin s → ℂ⟦X⟧) (n : ℕ)
    (hres : indicialPolynomialEval k s b (α + n) = 0)
    (hfg : ∀ m < n, coeff m f = coeff m g) :
    coeff n (operator k α e s b f) = coeff n (operator k α e s b g) := by
  rw [coeff_operator k α e f he s b n, coeff_operator k α e g he s b n,
    hres, zero_mul, zero_mul, zero_add, zero_add]
  exact operatorResidual_congr hfg

/-- The recursively normalized coefficient sequence in the nonresonant case. -/
noncomputable def solutionCoeff (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (c₀ : ℂ) : ℕ → ℂ
  | 0 => c₀
  | n + 1 =>
      -operatorResidual k α e s b (n + 1) (fun m ↦
          if _h : m < n + 1 then solutionCoeff k α e s b c₀ m else 0) /
        indicialPolynomialEval k s b (α + (n + 1 : ℕ))
termination_by n => n
decreasing_by omega

@[simp]
theorem solutionCoeff_zero (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (c₀ : ℂ) : solutionCoeff k α e s b c₀ 0 = c₀ := by
  rw [solutionCoeff]

/-- The positive-index recurrence, with no implementation-level truncation in its statement. -/
theorem solutionCoeff_succ (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (c₀ : ℂ) (n : ℕ) :
    solutionCoeff k α e s b c₀ (n + 1) =
      -operatorResidual k α e s b (n + 1) (solutionCoeff k α e s b c₀) /
        indicialPolynomialEval k s b (α + (n + 1 : ℕ)) := by
  rw [solutionCoeff]
  congr 2
  apply operatorResidual_congr
  intro m hm
  simp [hm]

/-- The formal power series assembled from `solutionCoeff`. -/
noncomputable def formalSolution (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (c₀ : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk (solutionCoeff k α e s b c₀)

/-- The coefficients of `formalSolution` are the recursively constructed coefficients. -/
@[simp]
theorem coeff_formalSolution (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (c₀ : ℂ) (n : ℕ) :
    coeff n (formalSolution k α e s b c₀) = solutionCoeff k α e s b c₀ n := by
  simp [formalSolution]

/-- The normalized formal solution has its prescribed constant coefficient. -/
theorem coeff_zero_formalSolution (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (c₀ : ℂ) : coeff 0 (formalSolution k α e s b c₀) = c₀ := by
  simp only [coeff_formalSolution, solutionCoeff_zero]

/-- At every positive index, the recursively constructed coefficient satisfies its triangular
coefficient equation. -/
theorem indicialPolynomialEval_mul_solutionCoeff_add_operatorResidual_eq_zero
    (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (c₀ : ℂ) (n : ℕ)
    (hn : indicialPolynomialEval k s b (α + (n + 1 : ℕ)) ≠ 0) :
    indicialPolynomialEval k s b (α + (n + 1 : ℕ)) *
        solutionCoeff k α e s b c₀ (n + 1) +
      operatorResidual k α e s b (n + 1) (solutionCoeff k α e s b c₀) = 0 := by
  rw [solutionCoeff_succ]
  field_simp [hn]
  ring

/-- If `α` is an indicial root or `c₀ = 0`, and every positive index is nonresonant,
the recursively constructed series solves the formal equation. -/
theorem operator_formalSolution_eq_zero (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧)
    (he : coeff 0 e = 1) (s : ℕ) (b : Fin s → ℂ⟦X⟧) (c₀ : ℂ)
    (h₀ : indicialPolynomialEval k s b α * c₀ = 0)
    (hn : ∀ n : ℕ, 0 < n → indicialPolynomialEval k s b (α + n) ≠ 0) :
    operator k α e s b (formalSolution k α e s b c₀) = 0 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_operator k α e _ he s b n, coeff_formalSolution]
  simp_rw [coeff_formalSolution]
  simp only [map_zero]
  cases n with
  | zero =>
      simpa only [solutionCoeff_zero, operatorResidual_zero, Nat.cast_zero, add_zero] using h₀
  | succ n =>
      exact indicialPolynomialEval_mul_solutionCoeff_add_operatorResidual_eq_zero
        k α e s b c₀ n (hn (n + 1) (by omega))

/-- A formal solution with the prescribed constant coefficient is the recursively
constructed one. -/
theorem formalSolution_unique (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧)
    (he : coeff 0 e = 1) (s : ℕ) (b : Fin s → ℂ⟦X⟧) (c₀ : ℂ)
    (hn : ∀ n : ℕ, 0 < n → indicialPolynomialEval k s b (α + n) ≠ 0)
    {f : ℂ⟦X⟧} (hf₀ : coeff 0 f = c₀) (hf : operator k α e s b f = 0) :
    f = formalSolution k α e s b c₀ := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simpa only [coeff_zero_formalSolution] using hf₀
      | succ n =>
          have hfcoeff := congrArg (coeff (n + 1)) hf
          rw [coeff_operator k α e f he s b (n + 1)] at hfcoeff
          simp only [map_zero] at hfcoeff
          have hres := operatorResidual_congr (k := k) (α := α) (e := e) (s := s) (b := b)
            (n := n + 1) (c := fun m ↦ coeff m f)
            (d := solutionCoeff k α e s b c₀) (fun m hm ↦ by
              rw [← coeff_formalSolution]
              exact ih m hm)
          rw [hres] at hfcoeff
          have hI := hn (n + 1) (by omega)
          have hscoeff := indicialPolynomialEval_mul_solutionCoeff_add_operatorResidual_eq_zero
            k α e s b c₀ n hI
          rw [coeff_formalSolution]
          apply (mul_left_cancel₀ hI)
          linear_combination hfcoeff - hscoeff

/-- Existence and uniqueness of a formal solution with prescribed constant coefficient `c₀`,
assuming `indicialPolynomialEval k s b α * c₀ = 0` and nonresonance at every positive index. -/
theorem existsUnique_formalSolution (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧)
    (he : coeff 0 e = 1) (s : ℕ) (b : Fin s → ℂ⟦X⟧) (c₀ : ℂ)
    (h₀ : indicialPolynomialEval k s b α * c₀ = 0)
    (hn : ∀ n : ℕ, 0 < n → indicialPolynomialEval k s b (α + n) ≠ 0) :
    ∃! f : ℂ⟦X⟧, coeff 0 f = c₀ ∧ operator k α e s b f = 0 := by
  refine ⟨formalSolution k α e s b c₀, ?_, ?_⟩
  · exact ⟨coeff_zero_formalSolution k α e s b c₀,
      operator_formalSolution_eq_zero k α e he s b c₀ h₀ hn⟩
  · intro f hf
    exact formalSolution_unique k α e he s b c₀ hn hf.1 hf.2

/-! ### Resonant indices -/

/-- The Serre iterates send the zero series to zero. -/
private theorem serreIterate_zero_series (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (j : ℕ) :
    serreIterate k α e j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [ih, serreStep]

/-- The formal operator sends the zero series to zero. -/
@[simp]
theorem operator_zero_series (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ) (b : Fin s → ℂ⟦X⟧) :
    operator k α e s b 0 = 0 := by
  simp [operator, serreIterate_zero_series]

/-- The operator residual of the zero coefficient sequence vanishes. -/
theorem operatorResidual_zero_seq (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (he : coeff 0 e = 1) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (n : ℕ) : operatorResidual k α e s b n (fun _ ↦ 0) = 0 := by
  have h := coeff_operator k α e 0 he s b n
  simpa using h.symm

/-- The coefficients of the formal solutions of `operator k α e s b f = h` through resonant
indices. At an index `n` where `indicialPolynomialEval k s b (α + n)` vanishes the coefficient is
the prescribed value `t n`; at every other index it is forced by the triangular recurrence. -/
noncomputable def resonantSolutionCoeff (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (h : ℂ⟦X⟧) (t : ℕ → ℂ) (n : ℕ) : ℂ :=
  if indicialPolynomialEval k s b (α + n) = 0 then t n else
    (coeff n h - operatorResidual k α e s b n (fun m ↦
        if _h : m < n then resonantSolutionCoeff k α e s b h t m else 0)) /
      indicialPolynomialEval k s b (α + n)
termination_by n
decreasing_by omega

/-- The recurrence defining `resonantSolutionCoeff`, with no truncation in its statement. -/
theorem resonantSolutionCoeff_eq (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (h : ℂ⟦X⟧) (t : ℕ → ℂ) (n : ℕ) :
    resonantSolutionCoeff k α e s b h t n =
      if indicialPolynomialEval k s b (α + n) = 0 then t n else
        (coeff n h - operatorResidual k α e s b n (resonantSolutionCoeff k α e s b h t)) /
          indicialPolynomialEval k s b (α + n) := by
  rw [resonantSolutionCoeff]
  split_ifs with hn
  · rfl
  · congr 2
    apply operatorResidual_congr
    intro m hm
    simp [hm]

/-- **The resonance obstructions.** The series built from `resonantSolutionCoeff` solves
`operator k α e s b f = h` exactly when, at every resonant index `n`, the operator residual of its
lower coefficients equals the coefficient of `h`. At a nonresonant index the equation holds by
construction. -/
theorem operator_mk_resonantSolutionCoeff_eq_iff (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧)
    (he : coeff 0 e = 1) (s : ℕ) (b : Fin s → ℂ⟦X⟧) (h : ℂ⟦X⟧) (t : ℕ → ℂ) :
    operator k α e s b (PowerSeries.mk (resonantSolutionCoeff k α e s b h t)) = h ↔
      ∀ n : ℕ, indicialPolynomialEval k s b (α + n) = 0 →
        operatorResidual k α e s b n (resonantSolutionCoeff k α e s b h t) = coeff n h := by
  have hcoeff : ∀ n : ℕ,
      coeff n (operator k α e s b (PowerSeries.mk (resonantSolutionCoeff k α e s b h t))) =
        indicialPolynomialEval k s b (α + n) * resonantSolutionCoeff k α e s b h t n +
          operatorResidual k α e s b n (resonantSolutionCoeff k α e s b h t) := by
    intro n
    simp only [coeff_operator k α e _ he s b n, coeff_mk]
  constructor
  · intro hop n hn
    have hn' := hcoeff n
    rw [hop, hn, zero_mul, zero_add] at hn'
    exact hn'.symm
  · intro hobs
    ext n
    rw [hcoeff n]
    by_cases hn : indicialPolynomialEval k s b (α + n) = 0
    · rw [hn, zero_mul, zero_add, hobs n hn]
    · rw [resonantSolutionCoeff_eq]
      simp only [hn, ↓reduceIte]
      field_simp
      ring

/-- **Uniqueness through resonant indices.** A formal solution of `operator k α e s b f = h` is
determined by its coefficients at the resonant indices: if it takes the values `t n` there, it is
the series built from `resonantSolutionCoeff`. -/
theorem eq_mk_resonantSolutionCoeff (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (he : coeff 0 e = 1) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (h : ℂ⟦X⟧) (t : ℕ → ℂ) {f : ℂ⟦X⟧} (hf : operator k α e s b f = h)
    (ht : ∀ n : ℕ, indicialPolynomialEval k s b (α + n) = 0 → coeff n f = t n) :
    f = PowerSeries.mk (resonantSolutionCoeff k α e s b h t) := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [coeff_mk, resonantSolutionCoeff_eq]
    by_cases hn : indicialPolynomialEval k s b (α + n) = 0
    · simp only [hn, ↓reduceIte]
      exact ht n hn
    · simp only [hn, ↓reduceIte]
      have hfn := congrArg (coeff n) hf
      rw [coeff_operator k α e f he s b n,
        operatorResidual_congr (d := resonantSolutionCoeff k α e s b h t)
          fun m hm ↦ by rw [ih m hm, coeff_mk]] at hfn
      field_simp
      linear_combination hfn

/-- **Formal solutions through resonant indices.** If every resonance obstruction of the
coefficients built from the prescribed values `t` vanishes, there is exactly one formal solution
of `operator k α e s b f = h` taking the values `t n` at the resonant indices. -/
theorem existsUnique_resonant_formalSolution (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧)
    (he : coeff 0 e = 1) (s : ℕ) (b : Fin s → ℂ⟦X⟧) (h : ℂ⟦X⟧) (t : ℕ → ℂ)
    (hobs : ∀ n : ℕ, indicialPolynomialEval k s b (α + n) = 0 →
      operatorResidual k α e s b n (resonantSolutionCoeff k α e s b h t) = coeff n h) :
    ∃! f : ℂ⟦X⟧, (∀ n : ℕ, indicialPolynomialEval k s b (α + n) = 0 → coeff n f = t n) ∧
      operator k α e s b f = h := by
  refine ⟨PowerSeries.mk (resonantSolutionCoeff k α e s b h t), ⟨fun n hn ↦ ?_,
    (operator_mk_resonantSolutionCoeff_eq_iff k α e he s b h t).mpr hobs⟩,
    fun f hf ↦ eq_mk_resonantSolutionCoeff k α e he s b h t hf.2 hf.1⟩
  rw [coeff_mk, resonantSolutionCoeff_eq]
  simp [hn]

/-- With order one and zero lower term, the indicial polynomial is `z - k / 12`. -/
theorem indicialPolynomialEval_one_zero (k : ℤ) (z : ℂ) :
    indicialPolynomialEval k 1 (fun _ ↦ 0) z = z - (k : ℂ) / 12 := by
  simp [indicialPolynomialEval, indicialFactor, serreStepWeight]

/-- At the indicial root `k / 12`, the order-one formal `E₂` equation has one normalized
solution for every prescribed constant term. -/
theorem existsUnique_orderOne_indicialRoot (k : ℤ) (c₀ : ℂ) :
    ∃! f : ℂ⟦X⟧, coeff 0 f = c₀ ∧
      operator k ((k : ℂ) / 12) formalE2 1 (fun _ ↦ 0) f = 0 := by
  apply existsUnique_formalSolution k ((k : ℂ) / 12) formalE2 coeff_zero_formalE2
    1 (fun _ ↦ 0) c₀
  · simp [indicialPolynomialEval_one_zero]
  · intro n hn
    rw [indicialPolynomialEval_one_zero]
    have hnℂ : (n : ℂ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hn
    simpa only [add_sub_cancel_left] using hnℂ

end FormalSerre
end TauCeti
