/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Tactic

/-!
# Formal indicial recurrences for modular differential operators

This file isolates the triangular coefficient calculation for iterated Serre operators.  It is
purely formal: no convergence or automorphy conclusion is drawn from the recurrence.
-/

@[expose] public noncomputable section

open scoped ArithmeticFunction.sigma BigOperators

namespace TauCeti
namespace MLDE

open PowerSeries

/-- The weight used by the `j`th Serre step, viewed as a complex scalar and divided by `12`. -/
def weightFactor (k : ℤ) (j : ℕ) : ℂ := ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12

/-- The diagonal coefficient of the `j`th Serre step at coefficient number `n`. -/
def diagonal (k : ℤ) (α : ℂ) (j n : ℕ) : ℂ := α + n - weightFactor k j

/-- The finite part of the Cauchy product whose second coefficient has index strictly below `n`. -/
def lowerConvolution (a : ℂ⟦X⟧) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ (Finset.antidiagonal n).filter (fun p ↦ p.2 < n), coeff p.1 a * c p.2

/-- The lower convolution depends only on entries of the coefficient sequence below `n`. -/
theorem lowerConvolution_congr {a : ℂ⟦X⟧} {c d : ℕ → ℂ} {n : ℕ}
    (h : ∀ m < n, c m = d m) : lowerConvolution a c n = lowerConvolution a d n := by
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_filter] at hp
  rw [h p.2 hp.2]

/-- The lower convolution at index zero is empty. -/
@[simp]
theorem lowerConvolution_zero (a : ℂ⟦X⟧) (c : ℕ → ℂ) : lowerConvolution a c 0 = 0 := by
  simp [lowerConvolution]

/-- Split a Cauchy-product coefficient into its term containing `coeff n f` and lower terms. -/
theorem coeff_mul_eq_constant_mul_add_lowerConvolution (a f : ℂ⟦X⟧) (n : ℕ) :
    coeff n (a * f) = coeff 0 a * coeff n f + lowerConvolution a (fun m ↦ coeff m f) n := by
  rw [coeff_mul]
  let s := Finset.antidiagonal n
  have hsingle : s.filter (fun p ↦ ¬p.2 < n) = {(0, n)} := by
    ext p
    constructor
    · intro hp
      rw [Finset.mem_filter] at hp
      have hadd := Finset.mem_antidiagonal.mp hp.1
      simp only [Finset.mem_singleton]
      apply Prod.ext <;> omega
    · intro hp
      simp only [Finset.mem_singleton] at hp
      subst p
      simp [s]
  calc
    (∑ p ∈ s, coeff p.1 a * coeff p.2 f) =
        (∑ p ∈ s.filter (fun p ↦ p.2 < n), coeff p.1 a * coeff p.2 f) +
          ∑ p ∈ s.filter (fun p ↦ ¬p.2 < n), coeff p.1 a * coeff p.2 f := by
            symm
            exact Finset.sum_filter_add_sum_filter_not s (fun p ↦ p.2 < n)
              (fun p ↦ coeff p.1 a * coeff p.2 f)
    _ = coeff 0 a * coeff n f + lowerConvolution a (fun m ↦ coeff m f) n := by
      rw [hsingle]
      simp [lowerConvolution, s, add_comm]

/-- The formal operator `α + q d/dq - (w/12)e` at weight `w`. -/
noncomputable def serreStep (w : ℤ) (α : ℂ) (e f : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  C α * f + X * PowerSeries.derivative f - C ((w : ℂ) / 12) * (e * f)

/-- Multiplication by `X` after formal differentiation acts diagonally on coefficients. -/
theorem coeff_X_mul_derivative (f : ℂ⟦X⟧) (n : ℕ) :
    coeff n (X * PowerSeries.derivative f) = n * coeff n f := by
  cases n with
  | zero => simp
  | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative]
      norm_num
      ring

/-- Coefficient formula for one formal Serre step. -/
theorem coeff_serreStep (w : ℤ) (α : ℂ) (e f : ℂ⟦X⟧) (he : coeff 0 e = 1) (n : ℕ) :
    coeff n (serreStep w α e f) =
      (α + n - (w : ℂ) / 12) * coeff n f -
        (w : ℂ) / 12 * lowerConvolution e (fun m ↦ coeff m f) n := by
  rw [serreStep, map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_X_mul_derivative,
    coeff_mul_eq_constant_mul_add_lowerConvolution, he]
  simp only [one_mul]
  ring

/-- The iterated formal Serre operator, with the weight raised by `2` after every step. -/
noncomputable def serreIterate (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) : ℕ → ℂ⟦X⟧ → ℂ⟦X⟧
  | 0, f => f
  | j + 1, f => serreStep (k + 2 * (j : ℤ)) α e (serreIterate k α e j f)

/-- The product of the diagonal factors in the first `j` Serre steps. -/
def indicialFactor (k : ℤ) : ℕ → ℂ → ℂ
  | 0, _ => 1
  | j + 1, z => (z - weightFactor k j) * indicialFactor k j z

/-- The explicit finite-convolution residual for the `j`fold iterated Serre operator. -/
def iterateResidual (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) : ℕ → ℕ → (ℕ → ℂ) → ℂ
  | 0, _, _ => 0
  | j + 1, n, c =>
      diagonal k α j n * iterateResidual k α e j n c - weightFactor k j *
        lowerConvolution e (fun m ↦
          indicialFactor k j (α + m) * c m + iterateResidual k α e j m c) n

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
  induction j with
  | zero => simp [serreIterate, indicialFactor, iterateResidual]
  | succ j ih =>
      rw [serreIterate, coeff_serreStep _ _ _ _ he, ih]
      have hconv := lowerConvolution_congr (a := e) (n := n)
        (c := fun m ↦ coeff m (serreIterate k α e j f))
        (d := fun m ↦ indicialFactor k j (α + m) * coeff m f +
          iterateResidual k α e j m (fun r ↦ coeff r f))
        (fun m _ ↦ coeff_serreIterate k α e f he j m)
      rw [hconv, iterateResidual, indicialFactor]
      simp only [diagonal, weightFactor]
      ring

/-- A monic formal modular differential operator of order `s`. -/
noncomputable def operator (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (f : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  serreIterate k α e s f + ∑ j : Fin s, b j * serreIterate k α e j f

/-- The indicial polynomial, evaluated at `z`. -/
def indicialPolynomial (k : ℤ) (s : ℕ) (b : Fin s → ℂ⟦X⟧) (z : ℂ) : ℂ :=
  indicialFactor k s z + ∑ j : Fin s, coeff 0 (b j) * indicialFactor k j z

/-- The explicit residual of the full operator. Every convolution is finite. -/
def operatorResidual (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (n : ℕ) (c : ℕ → ℂ) : ℂ :=
  iterateResidual k α e s n c + ∑ j : Fin s,
    (coeff 0 (b j) * iterateResidual k α e j n c +
      lowerConvolution (b j) (fun m ↦
        indicialFactor k j (α + m) * c m + iterateResidual k α e j m c) n)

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
      indicialPolynomial k s b (α + n) * coeff n f +
        operatorResidual k α e s b n (fun m ↦ coeff m f) := by
  rw [operator, map_add, map_sum, coeff_serreIterate k α e f he s n]
  simp_rw [coeff_mul_eq_constant_mul_add_lowerConvolution,
    coeff_serreIterate k α e f he]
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
  simp only [indicialPolynomial, operatorResidual]
  rw [add_mul, Finset.sum_mul]
  ring

/-- At index zero only the indicial diagonal term remains. -/
theorem coeff_zero_operator (k : ℤ) (α : ℂ) (e f : ℂ⟦X⟧) (he : coeff 0 e = 1)
    (s : ℕ) (b : Fin s → ℂ⟦X⟧) :
    coeff 0 (operator k α e s b f) = indicialPolynomial k s b α * coeff 0 f := by
  simpa using coeff_operator k α e f he s b 0

/-- A formal solution with nonzero constant coefficient has an indicial root at `α`. -/
theorem indicialPolynomial_eq_zero_of_solution (k : ℤ) (α : ℂ) (e f : ℂ⟦X⟧)
    (he : coeff 0 e = 1) (s : ℕ) (b : Fin s → ℂ⟦X⟧)
    (hf : operator k α e s b f = 0) (hc : coeff 0 f ≠ 0) :
    indicialPolynomial k s b α = 0 := by
  have h := congrArg (coeff 0) hf
  rw [coeff_zero_operator k α e f he s b] at h
  simp only [map_zero] at h
  exact (mul_eq_zero.mp h).resolve_right hc

/-- At a resonant index, the coefficient equation is exactly residual vanishing. -/
theorem resonant_coefficient_iff (k : ℤ) (α : ℂ) (e f : ℂ⟦X⟧)
    (he : coeff 0 e = 1) (s : ℕ) (b : Fin s → ℂ⟦X⟧) (n : ℕ)
    (hres : indicialPolynomial k s b (α + n) = 0) :
    coeff n (operator k α e s b f) = 0 ↔
      operatorResidual k α e s b n (fun m ↦ coeff m f) = 0 := by
  rw [coeff_operator k α e f he s b n, hres, zero_mul, zero_add]

/-- At a resonant index, the current equation is independent of the current and higher inputs. -/
theorem resonant_coefficient_free (k : ℤ) (α : ℂ) (e f g : ℂ⟦X⟧)
    (he : coeff 0 e = 1) (s : ℕ) (b : Fin s → ℂ⟦X⟧) (n : ℕ)
    (hres : indicialPolynomial k s b (α + n) = 0)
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
        indicialPolynomial k s b (α + (n + 1 : ℕ))
termination_by n => n
decreasing_by omega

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
  simp [formalSolution, solutionCoeff]

/-- At every positive index, the recursively constructed coefficient satisfies its triangular
coefficient equation. -/
theorem solutionCoeff_succ_equation (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧) (s : ℕ)
    (b : Fin s → ℂ⟦X⟧) (c₀ : ℂ) (n : ℕ)
    (hn : indicialPolynomial k s b (α + (n + 1 : ℕ)) ≠ 0) :
    indicialPolynomial k s b (α + (n + 1 : ℕ)) *
        solutionCoeff k α e s b c₀ (n + 1) +
      operatorResidual k α e s b (n + 1) (solutionCoeff k α e s b c₀) = 0 := by
  let truncated : ℕ → ℂ := fun m ↦
    if h : m < n + 1 then solutionCoeff k α e s b c₀ m else 0
  have hres : operatorResidual k α e s b (n + 1) (solutionCoeff k α e s b c₀) =
      operatorResidual k α e s b (n + 1) truncated := by
    apply operatorResidual_congr
    intro m hm
    simp only [truncated, dite_eq_left hm]
  rw [hres, solutionCoeff]
  field_simp [hn]
  simp [truncated]

/-- The recursively constructed series solves the formal equation under nonresonance. -/
theorem operator_formalSolution_eq_zero (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧)
    (he : coeff 0 e = 1) (s : ℕ) (b : Fin s → ℂ⟦X⟧) (c₀ : ℂ)
    (h₀ : indicialPolynomial k s b α * c₀ = 0)
    (hn : ∀ n : ℕ, 0 < n → indicialPolynomial k s b (α + n) ≠ 0) :
    operator k α e s b (formalSolution k α e s b c₀) = 0 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_operator k α e _ he s b n, coeff_formalSolution]
  simp_rw [coeff_formalSolution]
  simp only [map_zero]
  cases n with
  | zero => simpa [solutionCoeff] using h₀
  | succ n =>
      exact solutionCoeff_succ_equation k α e s b c₀ n (hn (n + 1) (by omega))

/-- A formal solution with the prescribed constant coefficient is the recursively constructed one. -/
theorem formalSolution_unique (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧)
    (he : coeff 0 e = 1) (s : ℕ) (b : Fin s → ℂ⟦X⟧) (c₀ : ℂ)
    (hn : ∀ n : ℕ, 0 < n → indicialPolynomial k s b (α + n) ≠ 0)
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
          have hscoeff := solutionCoeff_succ_equation k α e s b c₀ n hI
          rw [coeff_formalSolution]
          apply (mul_left_cancel₀ hI)
          linear_combination hfcoeff - hscoeff

/-- Existence and uniqueness of a normalized formal solution when every positive index is
nonresonant. -/
theorem existsUnique_formalSolution (k : ℤ) (α : ℂ) (e : ℂ⟦X⟧)
    (he : coeff 0 e = 1) (s : ℕ) (b : Fin s → ℂ⟦X⟧) (c₀ : ℂ)
    (h₀ : indicialPolynomial k s b α * c₀ = 0)
    (hn : ∀ n : ℕ, 0 < n → indicialPolynomial k s b (α + n) ≠ 0) :
    ∃! f : ℂ⟦X⟧, coeff 0 f = c₀ ∧ operator k α e s b f = 0 := by
  refine ⟨formalSolution k α e s b c₀, ?_, ?_⟩
  · exact ⟨coeff_zero_formalSolution k α e s b c₀,
      operator_formalSolution_eq_zero k α e he s b c₀ h₀ hn⟩
  · intro f hf
    exact formalSolution_unique k α e he s b c₀ hn hf.1 hf.2

/-- The formal `E₂` series `1 - 24 ∑ σ₁(n)Xⁿ`. -/
noncomputable def formalE2 : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else -24 * (σ 1 n : ℂ)

/-- The constant coefficient of the formal `E₂` series is one. -/
@[simp]
theorem coeff_zero_formalE2 : coeff 0 formalE2 = 1 := by
  simp [formalE2]

/-- The formal series `formalE2` is the coefficient series of Mathlib's analytic `E2`. -/
theorem hasSum_formalE2 (z : UpperHalfPlane) :
    HasSum (fun n : ℕ ↦ coeff n formalE2 •
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) ^ n) (EisensteinSeries.E2 z) := by
  simpa [formalE2] using EisensteinSeries.hasSum_qExpansion_E2 (z := z)

/-- With order one and zero lower term, the indicial polynomial is `z - k / 12`. -/
theorem orderOne_indicialPolynomial (k : ℤ) (z : ℂ) :
    indicialPolynomial k 1 (fun _ ↦ 0) z = z - (k : ℂ) / 12 := by
  simp [indicialPolynomial, indicialFactor, weightFactor]

/-- Coefficient recurrence for the order-one operator built from the formal `E₂` series. -/
theorem orderOne_E2_coefficient (k : ℤ) (α : ℂ) (f : ℂ⟦X⟧) (n : ℕ) :
    coeff n (operator k α formalE2 1 (fun _ ↦ 0) f) =
      (α + n - (k : ℂ) / 12) * coeff n f +
        operatorResidual k α formalE2 1 (fun _ ↦ 0) n (fun m ↦ coeff m f) := by
  simpa [orderOne_indicialPolynomial] using
    coeff_operator k α formalE2 f coeff_zero_formalE2 1 (fun _ ↦ 0) n

/-- At the indicial root `k / 12`, the order-one formal `E₂` equation has one normalized
solution for every prescribed constant term. -/
theorem existsUnique_orderOne_indicialRoot (k : ℤ) (c₀ : ℂ) :
    ∃! f : ℂ⟦X⟧, coeff 0 f = c₀ ∧
      operator k ((k : ℂ) / 12) formalE2 1 (fun _ ↦ 0) f = 0 := by
  apply existsUnique_formalSolution k ((k : ℂ) / 12) formalE2 coeff_zero_formalE2
    1 (fun _ ↦ 0) c₀
  · simp [orderOne_indicialPolynomial]
  · intro n hn
    rw [orderOne_indicialPolynomial]
    have hnℂ : (n : ℂ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hn
    simpa only [add_sub_cancel_left] using hnℂ

/-- At weight zero the order-one equation has one normalized formal solution for every constant
term. This is a concrete nonresonant instance of `existsUnique_formalSolution`. -/
theorem existsUnique_orderOne_zeroWeight (c₀ : ℂ) :
    ∃! f : ℂ⟦X⟧, coeff 0 f = c₀ ∧ operator 0 0 formalE2 1 (fun _ ↦ 0) f = 0 := by
  simpa using existsUnique_orderOne_indicialRoot 0 c₀

/-- A two-term coefficient series exhibiting a failed resonant extension. -/
noncomputable def resonantSeries : ℂ⟦X⟧ := 1 + X

/-- The two-term resonant test series has constant coefficient one. -/
@[simp]
theorem coeff_zero_resonantSeries : coeff 0 resonantSeries = 1 := by
  simp [resonantSeries]

/-- At weight twelve and index one, resonance can have a nonzero residual and reject extension. -/
theorem resonant_residual_counterexample :
    indicialPolynomial 12 1 (fun _ ↦ 0) 1 = 0 ∧
      operatorResidual 12 0 resonantSeries 1 (fun _ ↦ 0) 1
        (fun n ↦ coeff n (1 : ℂ⟦X⟧)) = -1 := by
  have hroot : indicialPolynomial 12 1 (fun _ ↦ 0) (0 + (1 : ℕ)) = 0 := by
    norm_num [orderOne_indicialPolynomial]
  have hop : coeff 1 (operator 12 0 resonantSeries 1 (fun _ ↦ 0) (1 : ℂ⟦X⟧)) = -1 := by
    norm_num [operator, serreIterate, serreStep, resonantSeries, PowerSeries.derivative_one]
  have hcoeff := coeff_operator 12 0 resonantSeries (1 : ℂ⟦X⟧)
    coeff_zero_resonantSeries 1 (fun _ ↦ 0) 1
  rw [hroot, zero_mul, zero_add] at hcoeff
  exact ⟨by simpa using hroot, hcoeff ▸ hop⟩

end MLDE
end TauCeti
