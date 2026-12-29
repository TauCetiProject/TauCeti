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
import TauCeti.Data.Nat.Recursion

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

## References

* NIST Digital Library of Mathematical Functions, §2.7(i), equations (2.7.4)–(2.7.6),
  <https://dlmf.nist.gov/2.7.i>: the classical second-order Frobenius recurrence and resonance.
* T. Gannon, *The theory of vector-valued modular forms for the modular group*, arXiv:1310.4458,
  §2.4, equations (15)–(16), pp. 7–8: modular derivatives and differential operators.

The higher-order formal coefficient identities and resonance statements are proved directly
here. These references do not supply convergence, automorphy or logarithmic solutions for the
arbitrary formal operator of this file.
-/

public noncomputable section

open scoped ArithmeticFunction.sigma BigOperators

namespace TauCeti
namespace FormalSerre

open _root_.PowerSeries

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

/-- The formal Serre step sends the zero series to zero for any coefficient series. -/
@[simp]
theorem serreStep_zero_series (w : ℤ) (α : ℂ) (e : ℂ⟦X⟧) : serreStep w α e 0 = 0 := by
  simp [serreStep]

/-- Coefficient formula for one formal Serre step. -/
theorem coeff_serreStep (w : ℤ) (α : ℂ) (e f : ℂ⟦X⟧) (he : coeff 0 e = 1) (n : ℕ) :
    coeff n (serreStep w α e f) =
      (α + n - (w : ℂ) / 12) * coeff n f -
        (w : ℂ) / 12 * lowerConvolution e (fun m ↦ coeff m f) n := by
  rw [serreStep, map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_X_mul_derivative,
    coeff_mul_eq_coeff_zero_mul_add_lowerConvolution, he]
  simp only [one_mul]
  ring

/-- The coefficients of a formal Serre step for any series `e`: `(n + α) fₙ` minus `w / 12` times
the `n`-th coefficient of `e * f`. -/
theorem coeff_serreStep_eq_sub_coeff_mul (w : ℤ) (α : ℂ) (e f : ℂ⟦X⟧) (n : ℕ) :
    coeff n (serreStep w α e f) =
      ((n : ℂ) + α) * coeff n f - (w : ℂ) * 12⁻¹ * coeff n (e * f) := by
  rw [serreStep_def, map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_X_mul_derivative]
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

/-- The Serre iterates send the zero series to zero. -/
@[simp]
theorem serreIterate_zero_series (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (j : ℕ) :
    serreIterate k α e j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [ih]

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

/-- Iteration residuals vanish on the zero coefficient sequence, for every `e`. -/
@[simp]
theorem iterateResidual_zero_seq (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (j n : ℕ) :
    iterateResidual k α e j n (fun _ ↦ 0) = 0 := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => simp [iterateResidual, ih, lowerConvolution_eq_sum]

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

/-- The formal operator sends the zero series to zero. -/
@[simp]
theorem operator_zero_series (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ) (b : Fin s → ℂ⟦X⟧) :
    operator k α e s b 0 = 0 := by
  simp [operator, serreIterate_zero_series]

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

/-- The operator residual of the zero coefficient sequence vanishes for every `e`. -/
@[simp]
theorem operatorResidual_zero_seq (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (n : ℕ) : operatorResidual k α e s b n (fun _ ↦ 0) = 0 := by
  simp [operatorResidual, lowerConvolution_eq_sum]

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

/-! ### Resonant indices -/

/-- The triangular condition that defines the candidate coefficients of
`operator k α e s b f = h`: at a resonant index the entry is the prescribed value `t n`, and at
every other index it is the coefficient equation, whose residual uses only the lower entries. -/
private def ResonantCondition (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ) (b : Fin s → ℂ⟦X⟧)
    (h : ℂ⟦X⟧) (t : ℕ → ℂ) (n : ℕ) (c : ℕ → ℂ) (x : ℂ) : Prop :=
  if indicialPolynomialEval k s b (α + n) = 0 then x = t n
  else indicialPolynomialEval k s b (α + n) * x + operatorResidual k α e s b n c = coeff n h

/-- Exactly one sequence satisfies the triangular condition at every index: the condition at `n`
uses only the entries below `n`, and is a prescribed value or a one-step field solve. -/
private theorem existsUnique_resonantCondition (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (h : ℂ⟦X⟧) (t : ℕ → ℂ) :
    ∃! c : ℕ → ℂ, ∀ n : ℕ, ResonantCondition k α e s b h t n c (c n) := by
  refine Nat.existsUnique_forall_of_existsUnique _ (fun n c d x hcd ↦ ?_) (fun n c _ ↦ ?_)
  · unfold ResonantCondition
    split_ifs
    · exact Iff.rfl
    · rw [operatorResidual_congr hcd]
  · unfold ResonantCondition
    split_ifs with hn
    · exact existsUnique_eq
    · refine ⟨(coeff n h - operatorResidual k α e s b n c) /
        indicialPolynomialEval k s b (α + n), by field_simp; ring, fun y hy ↦ ?_⟩
      rw [eq_div_iff hn]
      linear_combination hy

/-- Candidate coefficients for the formal equation `operator k α e s b f = h`. At a resonant index
`n`, where `indicialPolynomialEval k s b (α + n) = 0`, the candidate takes the prescribed value
`t n`. At every other index the triangular recurrence determines it. When `coeff 0 e = 1`, the
resulting series solves the equation exactly when the operator residual equals the coefficient of
`h` at every resonant index. -/
noncomputable def resonantSolutionCoeff (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (h : ℂ⟦X⟧) (t : ℕ → ℂ) (n : ℕ) : ℂ :=
  (existsUnique_resonantCondition k α e s b h t).choose n

private theorem resonantSolutionCoeff_spec (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (h : ℂ⟦X⟧) (t : ℕ → ℂ) (n : ℕ) :
    ResonantCondition k α e s b h t n (resonantSolutionCoeff k α e s b h t)
      (resonantSolutionCoeff k α e s b h t n) :=
  (existsUnique_resonantCondition k α e s b h t).choose_spec.1 n

/-- At a resonant index the coefficient is the prescribed value. -/
@[simp]
theorem resonantSolutionCoeff_of_eq_zero (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (h : ℂ⟦X⟧) (t : ℕ → ℂ) (n : ℕ)
    (hn : indicialPolynomialEval k s b (α + n) = 0) :
    resonantSolutionCoeff k α e s b h t n = t n := by
  have hspec := resonantSolutionCoeff_spec k α e s b h t n
  unfold ResonantCondition at hspec
  split_ifs at hspec
  exact hspec

/-- At a nonresonant index the candidate satisfies the coefficient equation. -/
theorem indicialPolynomialEval_mul_resonantSolutionCoeff_add_operatorResidual
    (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ) (b : Fin s → ℂ⟦X⟧) (h : ℂ⟦X⟧) (t : ℕ → ℂ) (n : ℕ)
    (hn : indicialPolynomialEval k s b (α + n) ≠ 0) :
    indicialPolynomialEval k s b (α + n) * resonantSolutionCoeff k α e s b h t n +
        operatorResidual k α e s b n (resonantSolutionCoeff k α e s b h t) = coeff n h := by
  have hspec := resonantSolutionCoeff_spec k α e s b h t n
  unfold ResonantCondition at hspec
  split_ifs at hspec with h'
  · exact absurd h' hn
  · exact hspec

/-- At a nonresonant index the coefficient is forced by the lower-data recurrence. -/
theorem resonantSolutionCoeff_of_ne_zero (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (h : ℂ⟦X⟧) (t : ℕ → ℂ) (n : ℕ)
    (hn : indicialPolynomialEval k s b (α + n) ≠ 0) :
    resonantSolutionCoeff k α e s b h t n =
      (coeff n h - operatorResidual k α e s b n (resonantSolutionCoeff k α e s b h t)) /
        indicialPolynomialEval k s b (α + n) := by
  rw [eq_div_iff hn]
  linear_combination
    indicialPolynomialEval_mul_resonantSolutionCoeff_add_operatorResidual k α e s b h t n hn

/-- The recurrence defining `resonantSolutionCoeff`, with no truncation in its statement. -/
theorem resonantSolutionCoeff_eq (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (h : ℂ⟦X⟧) (t : ℕ → ℂ) (n : ℕ) :
    resonantSolutionCoeff k α e s b h t n =
      if indicialPolynomialEval k s b (α + n) = 0 then t n else
        (coeff n h - operatorResidual k α e s b n (resonantSolutionCoeff k α e s b h t)) /
          indicialPolynomialEval k s b (α + n) := by
  split_ifs with hn
  · exact resonantSolutionCoeff_of_eq_zero k α e s b h t n hn
  · exact resonantSolutionCoeff_of_ne_zero k α e s b h t n hn

/-- **The resonance obstructions.** If `coeff 0 e = 1`, the series built from
`resonantSolutionCoeff` solves `operator k α e s b f = h` exactly when, at every resonant index `n`,
the operator residual of its lower coefficients equals the coefficient of `h`. At a nonresonant
index the equation holds by construction. -/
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
    · exact indicialPolynomialEval_mul_resonantSolutionCoeff_add_operatorResidual
        k α e s b h t n hn

/-- **Uniqueness through resonant indices.** If `coeff 0 e = 1`, a formal solution of
`operator k α e s b f = h` is determined by its coefficients at the resonant indices: if it takes
the values `t n` there, it is the series built from `resonantSolutionCoeff`. -/
theorem eq_mk_resonantSolutionCoeff (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (he : coeff 0 e = 1) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (h : ℂ⟦X⟧) (t : ℕ → ℂ) {f : ℂ⟦X⟧} (hf : operator k α e s b f = h)
    (ht : ∀ n : ℕ, indicialPolynomialEval k s b (α + n) = 0 → coeff n f = t n) :
    f = PowerSeries.mk (resonantSolutionCoeff k α e s b h t) := by
  have hcond : ∀ n : ℕ, ResonantCondition k α e s b h t n (fun m ↦ coeff m f) (coeff n f) := by
    intro n
    rw [ResonantCondition]
    split_ifs with hn
    · exact ht n hn
    · rw [← coeff_operator k α e f he s b n, hf]
  have := (existsUnique_resonantCondition k α e s b h t).choose_spec.2 _ hcond
  ext n
  rw [coeff_mk]
  exact congrFun this n

/-- **Formal solutions through resonant indices.** If `coeff 0 e = 1` and every resonance
obstruction of the coefficients built from the prescribed values `t` vanishes, there is exactly one
formal solution of `operator k α e s b f = h` taking the values `t n` at the resonant indices. -/
theorem existsUnique_resonant_formalSolution (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧)
    (he : coeff 0 e = 1) (s : ℕ) (b : Fin s → ℂ⟦X⟧) (h : ℂ⟦X⟧) (t : ℕ → ℂ)
    (hobs : ∀ n : ℕ, indicialPolynomialEval k s b (α + n) = 0 →
      operatorResidual k α e s b n (resonantSolutionCoeff k α e s b h t) = coeff n h) :
    ∃! f : ℂ⟦X⟧, (∀ n : ℕ, indicialPolynomialEval k s b (α + n) = 0 → coeff n f = t n) ∧
      operator k α e s b f = h := by
  refine ⟨PowerSeries.mk (resonantSolutionCoeff k α e s b h t), ⟨fun n hn ↦ ?_,
    (operator_mk_resonantSolutionCoeff_eq_iff k α e he s b h t).mpr hobs⟩,
    fun f hf ↦ eq_mk_resonantSolutionCoeff k α e he s b h t hf.2 hf.1⟩
  rw [coeff_mk, resonantSolutionCoeff_of_eq_zero k α e s b h t n hn]

/-- Existence and uniqueness of a formal solution of `operator k α e s b f = 0` with
prescribed constant coefficient `c₀`, assuming `coeff 0 e = 1`,
`indicialPolynomialEval k s b α * c₀ = 0`, and nonresonance at every positive index. -/
theorem existsUnique_formalSolution (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧)
    (he : coeff 0 e = 1) (s : ℕ) (b : Fin s → ℂ⟦X⟧) (c₀ : ℂ)
    (h₀ : indicialPolynomialEval k s b α * c₀ = 0)
    (hn : ∀ n : ℕ, 0 < n → indicialPolynomialEval k s b (α + n) ≠ 0) :
    ∃! f : ℂ⟦X⟧, coeff 0 f = c₀ ∧ operator k α e s b f = 0 := by
  have hobs : ∀ n : ℕ, indicialPolynomialEval k s b (α + n) = 0 →
      operatorResidual k α e s b n (resonantSolutionCoeff k α e s b 0 (fun _ ↦ c₀)) =
        coeff n (0 : ℂ⟦X⟧) := by
    intro n hres
    by_cases hn0 : n = 0
    · subst n
      simp
    · exact False.elim (hn n (Nat.pos_of_ne_zero hn0) hres)
  obtain ⟨f, hf, huniq⟩ := existsUnique_resonant_formalSolution k α e he s b 0 (fun _ ↦ c₀) hobs
  have hiff : ∀ f : ℂ⟦X⟧,
      (∀ n : ℕ, indicialPolynomialEval k s b (α + n) = 0 → coeff n f = c₀) ∧
        operator k α e s b f = 0 ↔ coeff 0 f = c₀ ∧ operator k α e s b f = 0 := by
    intro f
    constructor
    · rintro ⟨ht, hf⟩
      refine ⟨?_, hf⟩
      by_cases hr : indicialPolynomialEval k s b α = 0
      · exact ht 0 (by simpa using hr)
      · have hc₀ := (mul_eq_zero.mp h₀).resolve_left hr
        have hf₀ : coeff 0 f = 0 := by_contra fun hc ↦
          hr (indicialPolynomialEval_eq_zero_of_solution k α e f he s b hf hc)
        exact hf₀.trans hc₀.symm
    · rintro ⟨hf₀, hf⟩
      refine ⟨?_, hf⟩
      intro n hr
      have hn0 : n = 0 := by
        by_contra h
        exact hn n (Nat.pos_of_ne_zero h) hr
      simpa [hn0] using hf₀
  exact ⟨f, (hiff f).mp hf, fun g hg ↦ huniq g ((hiff g).mpr hg)⟩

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
