/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
public import TauCeti.Algebra.BigOperators.Finset.Range
public import TauCeti.Algebra.BigOperators.Fin
public import TauCeti.Analysis.Complex.Periodic.Basic
public import TauCeti.Analysis.Contour.Argument.Principle
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic

/-!
# Darboux factorization of Serre differential operators

This file develops right factorization of a monic scalar Serre differential operator through a
nowhere-zero solution.  The first-order factor is the Serre derivative minus the logarithmic
Serre derivative of the chosen solution.  The quotient is constructed by a finite triangular
recursion, and the vanishing remainder follows from the original differential equation.

The global analytic exactness and extensional uniqueness results are in
`DarbouxFactorization.Analytic`.
-/

open Filter UpperHalfPlane ModularForm
open scoped Manifold MatrixGroups ModularForm Topology

namespace TauCeti

public noncomputable section

open Derivative

/-- One Serre-derivative transition, retaining the current weight as part of the state. Iteration
is provided by the native `Function.iterate`; this file does not introduce another
changing-weight iteration constructor. -/
def serreDerivativeState : ℂ × (ℍ → ℂ) → ℂ × (ℍ → ℂ) :=
  fun p => (p.1 + 2, serreDerivative p.1 p.2)
theorem serreDerivativeState_iterate_fst (k : ℂ) (f : ℍ → ℂ) : ∀ n,
    ((serreDerivativeState^[n]) (k, f)).1 = k + 2 * n
  | 0 => by simp
  | n + 1 => by
      rw [Function.iterate_succ_apply', serreDerivativeState,
        serreDerivativeState_iterate_fst k f n]
      push_cast; ring_nf

/-- A successor state's function component is one Serre derivative at the shifted weight. -/
theorem serreDerivativeState_iterate_succ_snd (k : ℂ) (f : ℍ → ℂ) (n : ℕ) :
    ((serreDerivativeState^[n + 1]) (k, f)).2 =
      serreDerivative (k + 2 * n) (((serreDerivativeState^[n]) (k, f)).2) := by
  rw [Function.iterate_succ_apply', serreDerivativeState,
    serreDerivativeState_iterate_fst]

/-- The native state iteration preserves holomorphy of its function component. -/
theorem serreDerivativeState_iterate_mdifferentiable (k : ℂ) {f : ℍ → ℂ} (hf : MDiff f) :
    ∀ n, MDiff (((serreDerivativeState^[n]) (k, f)).2)
  | 0 => by simpa using hf
  | n + 1 => by
      rw [Function.iterate_succ_apply', serreDerivativeState]
      exact serreDerivative_mdifferentiable _
        (serreDerivativeState_iterate_mdifferentiable k hf n)

/-- Iterated Serre differentiation intertwines the corresponding integral slash actions. -/
theorem iteratedSerreDerivative_slash_equivariant {k : ℤ} {f : ℍ → ℂ} (hf : MDiff f)
    (n : ℕ) {γ : SL(2, ℤ)} :
    ((serreDerivativeState^[n]) ((k : ℂ), f)).2 ∣[k + 2 * (n : ℤ)] γ =
      ((serreDerivativeState^[n]) ((k : ℂ), (f ∣[k] γ))).2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', serreDerivativeState,
        serreDerivativeState_iterate_fst, Function.iterate_succ_apply',
        serreDerivativeState, serreDerivativeState_iterate_fst]
      have hd := serreDerivative_slash_equivariant
        (k := k + 2 * (n : ℤ))
        (serreDerivativeState_iterate_mdifferentiable (k : ℂ) hf n) (γ := γ)
      have hd' :
          serreDerivative ((k : ℂ) + 2 * (n : ℂ))
              (((serreDerivativeState^[n]) ((k : ℂ), f)).2) ∣[k + 2 * (n : ℤ) + 2] γ =
            serreDerivative ((k : ℂ) + 2 * (n : ℂ))
              (((serreDerivativeState^[n]) ((k : ℂ), f)).2 ∣[k + 2 * (n : ℤ)] γ) := by
        simpa [Int.cast_add, Int.cast_mul] using hd
      have hweight : k + 2 * ((n + 1 : ℕ) : ℤ) = k + 2 * (n : ℤ) + 2 := by
        push_cast
        ring
      simpa only [hweight] using
        hd'.trans (congrArg (serreDerivative ((k : ℂ) + 2 * (n : ℂ))) ih)

/-- Iterated Serre differentiation is additive on holomorphic functions. -/
theorem iteratedSerreDerivative_add (k : ℂ) {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) :
    ∀ n, ((serreDerivativeState^[n]) (k, (f + g))).2 =
      ((serreDerivativeState^[n]) (k, f)).2 + ((serreDerivativeState^[n]) (k, g)).2
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply', serreDerivativeState,
        serreDerivativeState_iterate_fst, Function.iterate_succ_apply',
        serreDerivativeState, serreDerivativeState_iterate_fst,
        Function.iterate_succ_apply', serreDerivativeState,
        serreDerivativeState_iterate_fst, iteratedSerreDerivative_add k hf hg n]
      exact serreDerivative_add _
        (serreDerivativeState_iterate_mdifferentiable k hf n)
        (serreDerivativeState_iterate_mdifferentiable k hg n)

/-- Iterated Serre differentiation commutes with subtraction on holomorphic functions. -/
theorem iteratedSerreDerivative_sub (k : ℂ) {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) :
    ∀ n, ((serreDerivativeState^[n]) (k, (f - g))).2 =
      ((serreDerivativeState^[n]) (k, f)).2 - ((serreDerivativeState^[n]) (k, g)).2
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply', serreDerivativeState,
        serreDerivativeState_iterate_fst, Function.iterate_succ_apply',
        serreDerivativeState, serreDerivativeState_iterate_fst,
        Function.iterate_succ_apply', serreDerivativeState,
        serreDerivativeState_iterate_fst, iteratedSerreDerivative_sub k hf hg n]
      exact serreDerivative_sub _
        (serreDerivativeState_iterate_mdifferentiable k hf n)
        (serreDerivativeState_iterate_mdifferentiable k hg n)

/-- Iterated Serre differentiation commutes with scalar multiplication. -/
theorem iteratedSerreDerivative_smul (k c : ℂ) {f : ℍ → ℂ} (hf : MDiff f) :
    ∀ n, ((serreDerivativeState^[n]) (k, (c • f))).2 = c • ((serreDerivativeState^[n]) (k, f)).2
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply', serreDerivativeState,
        serreDerivativeState_iterate_fst, Function.iterate_succ_apply',
        serreDerivativeState, serreDerivativeState_iterate_fst,
        iteratedSerreDerivative_smul k c hf n]
      exact serreDerivative_smul _ _ (serreDerivativeState_iterate_mdifferentiable k hf n)

theorem serreDerivative_zero (k : ℂ) : serreDerivative k 0 = 0 := by
  funext z
  change D (fun _ : ℍ => (0 : ℂ)) z - k * 12⁻¹ * EisensteinSeries.E2 z * 0 = 0
  rw [normalizedDerivOfComplex_const]
  simp only [Pi.zero_apply, mul_zero, sub_zero]

/-- Serre differentiation commutes with a finite sum of holomorphic functions. -/
theorem serreDerivative_sum {ι : Type*} (k : ℂ) (s : Finset ι)
    (f : ι → ℍ → ℂ) (hf : ∀ i ∈ s, MDiff (f i)) :
    serreDerivative k (∑ i ∈ s, f i) = ∑ i ∈ s, serreDerivative k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, serreDerivative_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        serreDerivative_add k (hf a (Finset.mem_insert_self a s))]
      · rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
      · exact MDifferentiable.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)

/-- Iterated Serre differentiation commutes with a finite sum of holomorphic functions. -/
theorem iteratedSerreDerivative_sum {ι : Type*} (k : ℂ) (s : Finset ι)
    (f : ι → ℍ → ℂ) (hf : ∀ i ∈ s, MDiff (f i)) (n : ℕ) :
    ((serreDerivativeState^[n]) (k, (∑ i ∈ s, f i))).2 =
      ∑ i ∈ s, ((serreDerivativeState^[n]) (k, (f i))).2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply', serreDerivativeState,
            serreDerivativeState_iterate_fst, ih]
          exact serreDerivative_zero _
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        iteratedSerreDerivative_add k
          (hf a (Finset.mem_insert_self a s))
          (MDifferentiable.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)) n]
      rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- One Leibniz step for two iterated Serre jets, with their actual shifted weights. -/
theorem serreDerivative_iteratedSerreDerivative_mul (k₁ k₂ : ℂ) (n m : ℕ)
    {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) :
    serreDerivative ((k₁ + 2 * n) + (k₂ + 2 * m))
        (((serreDerivativeState^[n]) (k₁, f)).2 * ((serreDerivativeState^[m]) (k₂, g)).2) =
      ((serreDerivativeState^[(n + 1)]) (k₁, f)).2 * ((serreDerivativeState^[m]) (k₂, g)).2 +
        ((serreDerivativeState^[n]) (k₁, f)).2 * ((serreDerivativeState^[(m + 1)]) (k₂, g)).2 := by
  rw [serreDerivative_mul]
  · rw [Function.iterate_succ_apply', serreDerivativeState,
      serreDerivativeState_iterate_fst, Function.iterate_succ_apply',
      serreDerivativeState, serreDerivativeState_iterate_fst]
  · exact serreDerivativeState_iterate_mdifferentiable k₁ hf n
  · exact serreDerivativeState_iterate_mdifferentiable k₂ hg m

/-- Serre differentiation commutes with a natural multiple of a holomorphic function. -/
theorem serreDerivative_nsmul (k : ℂ) (c : ℕ) {f : ℍ → ℂ} (hf : MDiff f) :
    serreDerivative k (c • f) = c • serreDerivative k f := by
  calc
    serreDerivative k (c • f) = serreDerivative k ((c : ℂ) • f) := by
      rw [Nat.cast_smul_eq_nsmul]
    _ = (c : ℂ) • serreDerivative k f := serreDerivative_smul k c hf
    _ = c • serreDerivative k f := by rw [Nat.cast_smul_eq_nsmul]

/-- The full binomial Leibniz formula for iterated Serre derivatives.  The antidiagonal indexing
records that the two derivative orders add to `n`. -/
theorem iteratedSerreDerivative_mul (k₁ k₂ : ℂ) {f g : ℍ → ℂ}
    (hf : MDiff f) (hg : MDiff g) : ∀ n,
    ((serreDerivativeState^[n]) ((k₁ + k₂), (f * g))).2 =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose ij.1 •
        (((serreDerivativeState^[ij.1]) (k₁, f)).2 * ((serreDerivativeState^[ij.2]) (k₂, g)).2)
  | 0 => by
      simp
  | n + 1 => by
      rw [Function.iterate_succ_apply', serreDerivativeState,
        serreDerivativeState_iterate_fst, iteratedSerreDerivative_mul k₁ k₂ hf hg n,
        serreDerivative_sum]
      · simp only
        calc
          _ = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (
              n.choose ij.1 •
                  (((serreDerivativeState^[ij.1]) (k₁, f)).2 *
                    ((serreDerivativeState^[(ij.2 + 1)]) (k₂, g)).2) +
                n.choose ij.2 •
                  (((serreDerivativeState^[(ij.1 + 1)]) (k₁, f)).2 *
                    ((serreDerivativeState^[ij.2]) (k₂, g)).2)) := by
            apply Finset.sum_congr rfl
            intro ij hij
            have hn : ij.1 + ij.2 = n :=
              Finset.HasAntidiagonal.mem_antidiagonal.mp hij
            have hw : (k₁ + k₂) + 2 * n =
                (k₁ + 2 * ij.1) + (k₂ + 2 * ij.2) := by
              push_cast [← hn]
              ring
            have hprod : MDiff
                (((serreDerivativeState^[ij.1]) (k₁, f)).2 *
                  ((serreDerivativeState^[ij.2]) (k₂, g)).2) :=
              (serreDerivativeState_iterate_mdifferentiable k₁ hf ij.1).mul
                (serreDerivativeState_iterate_mdifferentiable k₂ hg ij.2)
            rw [hw, serreDerivative_nsmul _ _ hprod,
              serreDerivative_iteratedSerreDerivative_mul k₁ k₂ ij.1 ij.2 hf hg,
              nsmul_add, add_comm]
            congr 1
            exact congrArg (· •
              (((serreDerivativeState^[(ij.1 + 1)]) (k₁, f)).2 *
                ((serreDerivativeState^[ij.2]) (k₂, g)).2))
              (Nat.choose_symm_of_eq_add hn.symm)
          _ = (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
                n.choose ij.1 •
                  (((serreDerivativeState^[ij.1]) (k₁, f)).2 *
                    ((serreDerivativeState^[(ij.2 + 1)]) (k₂, g)).2)) +
              ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
                n.choose ij.2 •
                  (((serreDerivativeState^[(ij.1 + 1)]) (k₁, f)).2 *
                    ((serreDerivativeState^[ij.2]) (k₂, g)).2) := by
            rw [Finset.sum_add_distrib]
          _ = _ := (Finset.sum_antidiagonal_choose_succ_nsmul
            (M := ℍ → ℂ)
            (fun i j ↦ ((serreDerivativeState^[i]) (k₁, f)).2 *
              ((serreDerivativeState^[j]) (k₂, g)).2) n).symm
      · intro ij _
        rw [← Nat.cast_smul_eq_nsmul ℂ]
        exact ((serreDerivativeState_iterate_mdifferentiable k₁ hf ij.1).mul
          (serreDerivativeState_iterate_mdifferentiable k₂ hg ij.2)).const_smul _

/-- Range-indexed form of the full binomial Leibniz formula. -/
theorem iteratedSerreDerivative_mul_eq_sum_range (k₁ k₂ : ℂ) {f g : ℍ → ℂ}
    (hf : MDiff f) (hg : MDiff g) (n : ℕ) :
    ((serreDerivativeState^[n]) ((k₁ + k₂), (f * g))).2 =
      ∑ i ∈ Finset.range (n + 1), n.choose i •
        (((serreDerivativeState^[i]) (k₁, f)).2 *
          ((serreDerivativeState^[(n - i)]) (k₂, g)).2) := by
  rw [iteratedSerreDerivative_mul k₁ k₂ hf hg n]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ n.choose i •
      (((serreDerivativeState^[i]) (k₁, f)).2 * ((serreDerivativeState^[j]) (k₂, g)).2)) n

/-- Removing the first Serre derivative shifts the initial weight by two. -/
theorem iteratedSerreDerivative_serreDerivative (k : ℂ) (f : ℍ → ℂ) : ∀ n,
    ((serreDerivativeState^[n]) ((k + 2), (serreDerivative k f))).2 =
      ((serreDerivativeState^[(n + 1)]) (k, f)).2
  | 0 => by
      rw [Function.iterate_zero_apply, Function.iterate_succ_apply',
        serreDerivativeState, serreDerivativeState_iterate_fst, Function.iterate_zero_apply]
      simp only [Nat.cast_zero, mul_zero, add_zero]
  | n + 1 => by
      rw [Function.iterate_succ_apply', serreDerivativeState,
        serreDerivativeState_iterate_fst, Function.iterate_succ_apply',
        serreDerivativeState, serreDerivativeState_iterate_fst,
        iteratedSerreDerivative_serreDerivative k f n]
      congr 1
      push_cast; ring_nf

/-- A scalar Serre differential operator of order `s`, normalized to have leading coefficient
one.  Coefficient `j` multiplies the `j`-fold Serre derivative. -/
structure MonicSerreOperator (k : ℂ) (s : ℕ) where
  /-- The coefficient of each iterated Serre derivative. -/
  coeff : Fin (s + 1) → ℍ → ℂ
  /-- The coefficient of the highest derivative is one. -/
  monic : coeff (Fin.last s) = 1

namespace MonicSerreOperator

/-- Two monic Serre operators are equal when their coefficient families are equal. -/
@[ext]
theorem ext {k : ℂ} {s : ℕ} {L M : MonicSerreOperator k s} (h : L.coeff = M.coeff) : L = M := by
  cases L
  cases M
  simp_all

/-- The monic order-zero operator. -/
def identity (k : ℂ) : MonicSerreOperator k 0 where
  coeff := fun _ => 1
  monic := rfl

/-- Evaluate a monic Serre operator on an actual function. -/
def eval {k : ℂ} {s : ℕ} (L : MonicSerreOperator k s) (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ j : Fin (s + 1), L.coeff j * ((serreDerivativeState^[j]) (k, f)).2

/-- An operator with holomorphic coefficients evaluates holomorphic functions holomorphically. -/
theorem eval_mdifferentiable {k : ℂ} {s : ℕ} (L : MonicSerreOperator k s)
    (hL : ∀ j, MDiff (L.coeff j)) {f : ℍ → ℂ} (hf : MDiff f) : MDiff (L.eval f) := by
  exact MDifferentiable.sum fun j _ =>
    (hL j).mul (serreDerivativeState_iterate_mdifferentiable k hf j)

/-- Evaluation is additive on holomorphic functions. -/
theorem eval_add {k : ℂ} {s : ℕ} (L : MonicSerreOperator k s) {f g : ℍ → ℂ}
    (hf : MDiff f) (hg : MDiff g) : L.eval (f + g) = L.eval f + L.eval g := by
  rw [eval, eval, eval, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [iteratedSerreDerivative_add k hf hg j]
  exact mul_add _ _ _

/-- Evaluation commutes with complex scalar multiplication on holomorphic functions. -/
theorem eval_smul {k : ℂ} {s : ℕ} (L : MonicSerreOperator k s) (c : ℂ) {f : ℍ → ℂ}
    (hf : MDiff f) : L.eval (c • f) = c • L.eval f := by
  rw [eval, eval]
  simp_rw [iteratedSerreDerivative_smul k c hf]
  ext z
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.mul_apply]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_eq_mul]; ring

/-- Being a solution means that the actual evaluated function vanishes identically. -/
def IsSolution {k : ℂ} {s : ℕ} (L : MonicSerreOperator k s) (f : ℍ → ℂ) : Prop :=
  MDiff f ∧ L.eval f = 0

/-- The holomorphy component of an operator solution. -/
theorem IsSolution.mdifferentiable {k : ℂ} {s : ℕ} {L : MonicSerreOperator k s}
    {f : ℍ → ℂ} (hf : L.IsSolution f) : MDiff f := hf.1

/-- The differential-equation component of an operator solution. -/
theorem IsSolution.eval_eq_zero {k : ℂ} {s : ℕ} {L : MonicSerreOperator k s}
    {f : ℍ → ℂ} (hf : L.IsSolution f) : L.eval f = 0 := hf.2

/-- An operator whose coefficient of derivative order `j` has complementary modular weight
intertwines evaluation with the corresponding slash actions. -/
theorem eval_slash_equivariant {κ : ℂ} {k : ℤ} (hκ : κ = (k : ℂ)) {s : ℕ}
    (L : MonicSerreOperator κ s)
    {f : ℍ → ℂ} (hf : MDiff f) {γ : SL(2, ℤ)}
    (hL : ∀ j : Fin (s + 1),
      L.coeff j ∣[(2 * ((s - (j : ℕ) : ℕ) : ℤ))] γ = L.coeff j) :
    L.eval f ∣[k + 2 * (s : ℤ)] γ = L.eval (f ∣[k] γ) := by
  subst κ
  rw [eval, eval, SlashAction.sum_slash]
  apply Finset.sum_congr rfl
  intro j _
  have hj : (j : ℕ) ≤ s := Nat.le_of_lt_succ j.isLt
  have hw : k + 2 * (s : ℤ) =
      2 * ((s - (j : ℕ) : ℕ) : ℤ) + (k + 2 * (j : ℤ)) := by
    omega
  rw [hw, ModularForm.mul_slash_SL2, hL j,
    iteratedSerreDerivative_slash_equivariant hf]

/-- Coefficient covariance makes the actual holomorphic solution space stable under slash. -/
theorem IsSolution.slash {κ : ℂ} {k : ℤ} (hκ : κ = (k : ℂ)) {s : ℕ}
    {L : MonicSerreOperator κ s}
    {f : ℍ → ℂ} (hf : L.IsSolution f) {γ : SL(2, ℤ)}
    (hL : ∀ j : Fin (s + 1),
      L.coeff j ∣[(2 * ((s - (j : ℕ) : ℕ) : ℤ))] γ = L.coeff j) :
    L.IsSolution (f ∣[k] γ) := by
  refine ⟨hf.mdifferentiable.slash k γ, ?_⟩
  have heq := L.eval_slash_equivariant hκ hf.mdifferentiable hL
  rw [hf.eval_eq_zero, SlashAction.zero_slash] at heq
  exact heq.symm

/-- Construct a solution from holomorphy and the evaluated equation. -/
theorem isSolution_of {k : ℂ} {s : ℕ} {L : MonicSerreOperator k s} {f : ℍ → ℂ}
    (hf : MDiff f) (hLf : L.eval f = 0) : L.IsSolution f := ⟨hf, hLf⟩

/-- Pointwise expansion of an operator evaluation. -/
theorem eval_apply {k : ℂ} {s : ℕ} (L : MonicSerreOperator k s) (f : ℍ → ℂ) (τ : ℍ) :
    L.eval f τ = ∑ j : Fin (s + 1), L.coeff j τ * ((serreDerivativeState^[j]) (k, f)).2 τ := by
  rw [eval, Finset.sum_apply]
  rfl

/-- The order-zero monic operator is the identity operator. -/
theorem eval_orderZero {k : ℂ} (L : MonicSerreOperator k 0) (f : ℍ → ℂ) : L.eval f = f := by
  rw [eval]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change L.coeff 0 * f = f
  have h := L.monic
  change L.coeff 0 = 1 at h
  rw [h, one_mul]

/-- Explicit evaluation of an order-one monic operator. -/
theorem eval_orderOne {k : ℂ} (L : MonicSerreOperator k 1) (f : ℍ → ℂ) :
    L.eval f = L.coeff 0 * f + serreDerivative k f := by
  rw [eval, Fin.sum_univ_two]
  have hi0 : ((serreDerivativeState^[(↑(0 : Fin 2))]) (k, f)).2 = f := rfl
  have hi1 : ((serreDerivativeState^[(↑(1 : Fin 2))]) (k, f)).2 = serreDerivative k f := by
    change ((serreDerivativeState^[1]) (k, f)).2 = serreDerivative k f
    rw [Function.iterate_succ_apply', serreDerivativeState,
      serreDerivativeState_iterate_fst, Function.iterate_zero_apply]
    simp only [Nat.cast_zero, mul_zero, add_zero]
  have hm : L.coeff 1 = 1 := by simpa using L.monic
  rw [hi0, hi1, hm]
  simp only [one_mul]

end MonicSerreOperator

/-- The first-order right factor associated to a logarithmic Serre derivative `q`. -/
@[expose]
def serreFirstOrderFactor (k : ℂ) (q f : ℍ → ℂ) : ℍ → ℂ :=
  serreDerivative k f - q * f

/-- A first-order Serre factor with holomorphic coefficient preserves holomorphy. -/
theorem serreFirstOrderFactor_mdifferentiable (k : ℂ) {q f : ℍ → ℂ}
    (hq : MDiff q) (hf : MDiff f) : MDiff (serreFirstOrderFactor k q f) := by
  exact (serreDerivative_mdifferentiable k hf).sub (hq.mul hf)

/-- The first-order factor is complex linear on holomorphic functions. -/
theorem serreFirstOrderFactor_smul (k c : ℂ) {q f : ℍ → ℂ} (hf : MDiff f) :
    serreFirstOrderFactor k q (c • f) = c • serreFirstOrderFactor k q f := by
  rw [serreFirstOrderFactor, serreFirstOrderFactor, serreDerivative_smul k c hf]
  ext z
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The first-order Darboux arrow preserves subtraction on holomorphic functions. -/
theorem serreFirstOrderFactor_sub (k : ℂ) {q f g : ℍ → ℂ}
    (hf : MDiff f) (hg : MDiff g) :
    serreFirstOrderFactor k q (f - g) =
      serreFirstOrderFactor k q f - serreFirstOrderFactor k q g := by
  rw [serreFirstOrderFactor, serreFirstOrderFactor, serreFirstOrderFactor,
    serreDerivative_sub k hf hg]
  funext z; simp only [Pi.sub_apply, Pi.mul_apply]
  ring

/-- Every iterated derivative of the first-order factor is the leading jet minus its explicit
binomial correction by the coefficient `q`. -/
theorem iteratedSerreDerivative_firstOrderFactor (k : ℂ) {q f : ℍ → ℂ}
    (hq : MDiff q) (hf : MDiff f) (n : ℕ) :
    ((serreDerivativeState^[n]) ((k + 2), (serreFirstOrderFactor k q f))).2 =
      ((serreDerivativeState^[(n + 1)]) (k, f)).2 -
        ∑ i ∈ Finset.range (n + 1), n.choose i •
          (((serreDerivativeState^[i]) (2, q)).2 *
            ((serreDerivativeState^[(n - i)]) (k, f)).2) := by
  rw [serreFirstOrderFactor, iteratedSerreDerivative_sub (k + 2)
    (serreDerivative_mdifferentiable k hf) (hq.mul hf) n,
    iteratedSerreDerivative_serreDerivative]
  rw [show k + 2 = 2 + k by ring,
    iteratedSerreDerivative_mul_eq_sum_range 2 k hq hf]

/-- The logarithmic Serre derivative of a function. -/
@[expose]
def serreLogDerivative (k : ℂ) (F : ℍ → ℂ) : ℍ → ℂ :=
  serreDerivative k F / F

/-- The logarithmic Serre derivative of an invariant function has weight two. -/
theorem serreLogDerivative_slash_invariant {k : ℤ} {F : ℍ → ℂ} (hF : MDiff F)
    {γ : SL(2, ℤ)} (hslash : F ∣[k] γ = F) :
    serreLogDerivative k F ∣[(2 : ℤ)] γ = serreLogDerivative k F := by
  rw [TauCeti.serreLogDerivative]
  calc
    (serreDerivative k F / F) ∣[(2 : ℤ)] γ =
        (serreDerivative k F ∣[k + 2] γ) / (F ∣[k] γ) := by
          simpa only [add_sub_cancel_left] using
            div_slash_SL2 (k + 2) k γ (serreDerivative k F) F
    _ = serreDerivative k F / F := by
      rw [serreDerivative_slash_invariant hF hslash, hslash]

/-- The logarithmic Serre derivative commutes with every integral slash action. -/
theorem serreLogDerivative_slash {k : ℤ} {F : ℍ → ℂ} (hF : MDiff F)
    (g : SL(2, ℤ)) :
    serreLogDerivative k F ∣[(2 : ℤ)] g = serreLogDerivative k (F ∣[k] g) := by
  rw [TauCeti.serreLogDerivative]
  calc
    (serreDerivative k F / F) ∣[(2 : ℤ)] g =
        (serreDerivative k F ∣[k + 2] g) / (F ∣[k] g) := by
      simpa only [add_sub_cancel_left] using
        div_slash_SL2 (k + 2) k g (serreDerivative k F) F
    _ = serreDerivative k (F ∣[k] g) / (F ∣[k] g) := by
      rw [serreDerivative_slash_equivariant hF]

/-- A scalar character cancels from the logarithmic Serre derivative, so the latter still has
trivial character and weight two.  The zero-character case forces the original function to
vanish by injectivity of the slash action. -/
theorem serreLogDerivative_slash_character {k : ℤ} {F : ℍ → ℂ} (hF : MDiff F)
    {γ : SL(2, ℤ)} {χ : ℂ} (hslash : F ∣[k] γ = χ • F) :
    serreLogDerivative k F ∣[(2 : ℤ)] γ = serreLogDerivative k F := by
  by_cases hχ : χ = 0
  · subst χ
    have hFzero : F = 0 := (SlashAction.slash_eq_zero_iff k γ F).mp (by simpa using hslash)
    subst F
    rw [serreLogDerivative, serreDerivative_zero]
    have hzero : ((0 : ℍ → ℂ) / 0) = 0 := by
      funext z; simp
    rw [hzero]
    exact SlashAction.zero_slash 2 γ
  rw [TauCeti.serreLogDerivative]
  calc
    (serreDerivative k F / F) ∣[(2 : ℤ)] γ =
        (serreDerivative k F ∣[k + 2] γ) / (F ∣[k] γ) := by
          simpa only [add_sub_cancel_left] using
            div_slash_SL2 (k + 2) k γ (serreDerivative k F) F
    _ = serreDerivative k (F ∣[k] γ) / (F ∣[k] γ) := by
      rw [serreDerivative_slash_equivariant hF]
    _ = serreDerivative k (χ • F) / (χ • F) := by rw [hslash]
    _ = serreDerivative k F / F := by
      rw [serreDerivative_smul k χ hF]
      funext z
      simp only [Pi.div_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hχ]

/-- The leading Laurent exponent controls the normalized logarithmic derivative: if a periodic
holomorphic function is meromorphic at the cusp and has no zeros, then `D F / F` tends to that
exponent divided by the cusp width, and in particular is bounded. -/
theorem isBoundedAtImInfty_normalizedLogDerivative_of_meromorphic {h : ℝ} (hh : 0 < h)
    {F : ℍ → ℂ} (hper : Function.Periodic (F ∘ UpperHalfPlane.ofComplex) h)
    (hmero : MeromorphicAt (UpperHalfPlane.cuspFunction h F) 0) (hF0 : ∀ z, F z ≠ 0) :
    IsBoundedAtImInfty (D F / F) := by
  have hcusp0 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), UpperHalfPlane.cuspFunction h F q ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [UpperHalfPlane.cuspFunction_of_ne_zero hq]
    exact hF0 _
  have hord_ne : meromorphicOrderAt (UpperHalfPlane.cuspFunction h F) 0 ≠ ⊤ :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hmero).2 hcusp0
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hord_ne
  obtain ⟨u, hu, hu0, hsplit⟩ :=
    Contour.logDeriv_eventuallyEq_principalPart hmero hn.symm
  have hlogu := hu.logDeriv hu0
  have ht : Tendsto (fun q : ℂ ↦ q * logDeriv (UpperHalfPlane.cuspFunction h F) q)
      (𝓝[≠] 0) (𝓝 (n : ℂ)) := by
    have hq0 : Tendsto (fun q : ℂ ↦ q) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left inf_le_left
    have hu' : Tendsto (logDeriv u) (𝓝[≠] (0 : ℂ)) (𝓝 (logDeriv u 0)) :=
      hlogu.continuousAt.tendsto.mono_left inf_le_left
    have heq : (fun q : ℂ ↦ (n : ℂ) + q * logDeriv u q) =ᶠ[𝓝[≠] 0]
        fun q ↦ q * logDeriv (UpperHalfPlane.cuspFunction h F) q := by
      filter_upwards [hsplit, self_mem_nhdsWithin] with q hq hq0
      rw [hq]
      have hq0' : q ≠ 0 := by simpa using hq0
      simp only [sub_zero]
      field_simp [hq0']
    simpa using (tendsto_const_nhds.add (hq0.mul hu')).congr' heq
  have hqparam : Tendsto (fun z : ℍ ↦ Function.Periodic.qParam h z) atImInfty
      (𝓝[≠] (0 : ℂ)) := tendsto_nhdsWithin_iff.mpr
    ⟨UpperHalfPlane.qParam_tendsto_atImInfty hh,
      .of_forall fun z ↦ Function.Periodic.qParam_ne_zero z⟩
  have ht' := ht.comp hqparam |>.const_mul (h : ℂ)⁻¹
  refine (ht'.congr' (.of_forall fun z ↦ ?_)).isBigO_one ℝ
  rw [Pi.div_apply, normalizedDerivOfComplex]
  simp only [Function.comp_apply]
  have hFc : (F ∘ UpperHalfPlane.ofComplex) (z : ℂ) = F z := by
    rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply]
  have hcusp : UpperHalfPlane.cuspFunction h F =
      Function.Periodic.cuspFunction h (F ∘ UpperHalfPlane.ofComplex) := by
    simp [UpperHalfPlane.cuspFunction]
  rw [mul_div_assoc, ← hFc, ← logDeriv_apply,
    TauCeti.Periodic.logDeriv_eq_logDeriv_cuspFunction_mul_deriv_qParam hh.ne' hper,
    TauCeti.Periodic.deriv_qParam, ← hcusp]
  field_simp [hh.ne']

/-- A nowhere-zero weak form has a logarithmic Serre derivative which is an actual weight-two
modular form.  At each cusp the proof reads the finite leading Laurent exponent of `F`; no cusp
order or weak-form hypothesis for its derivative is assumed. -/
theorem IsWeakForm.exists_modularForm_serreLogDerivative_of_nonvanishing
    {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {F : ℍ → ℂ} [Γ.FiniteIndex]
    (hF : IsWeakForm Γ k F) (hF0 : ∀ z, F z ≠ 0) :
    ∃ q : ModularForm Γ 2, ⇑q = TauCeti.serreLogDerivative k F := by
  have hbdd (g : SL(2, ℤ)) :
      IsBoundedAtImInfty (TauCeti.serreLogDerivative k F ∣[(2 : ℤ)] g) := by
    let G := F ∣[k] g
    have hG0 : ∀ z, G z ≠ 0 := fun z ↦ by
      simp only [G, ModularForm.SL_slash_apply]
      exact mul_ne_zero (hF0 _) (zpow_ne_zero _ (denom_ne_zero g z))
    have hD := isBoundedAtImInfty_normalizedLogDerivative_of_meromorphic
      (by exact_mod_cast Γ.strictLevel_pos) (periodic_slash_comp_ofComplex hF.slash_eq g)
      (hF.meromorphicAt_cuspFunction_slash g) hG0
    have hEq : TauCeti.serreLogDerivative (k : ℂ) G =
        D G / G - ((k : ℂ) * 12⁻¹) • EisensteinSeries.E2 := by
      funext z
      simp only [TauCeti.serreLogDerivative, serreDerivative, Pi.div_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      field_simp [hG0 z]
    rw [serreLogDerivative_slash hF.mdifferentiable g, hEq]
    exact hD.sub (EisensteinSeries.isBoundedAtImInfty_E2.const_smul_left _)
  apply exists_modularForm_coe_eq_iff.mpr
  refine ⟨⟨?_, fun γ hγ ↦ serreLogDerivative_slash_invariant hF.mdifferentiable
    (hF.slash_eq γ hγ), fun g ↦ ⟨0, (hbdd g).congr_right fun z ↦ by simp⟩⟩, hbdd⟩
  rw [TauCeti.serreLogDerivative]
  exact (serreDerivative_mdifferentiable k hF.mdifferentiable).div hF.mdifferentiable hF0

/-- The logarithmic derivative of a nowhere-zero weak form is itself a weight-two weak form,
as an immediate consequence of the stronger modular-form realization. -/
theorem IsWeakForm.serreLogDerivative {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {F : ℍ → ℂ}
    [Γ.FiniteIndex] (hF : IsWeakForm Γ k F) (hF0 : ∀ z, F z ≠ 0) :
    IsWeakForm Γ 2 (serreLogDerivative k F) := by
  obtain ⟨q, hq⟩ := hF.exists_modularForm_serreLogDerivative_of_nonvanishing hF0
  rw [← hq]
  exact ModularFormClass.isWeakForm q

/-- The first-order factor as a monic Serre operator. -/
@[expose]
def serreFirstOrderOperator (k : ℂ) (q : ℍ → ℂ) : MonicSerreOperator k 1 where
  coeff := Fin.cases (-q) fun _ => 1
  monic := rfl

/-- Evaluating the first-order monic operator gives the corresponding first-order factor. -/
theorem serreFirstOrderOperator_eval (k : ℂ) (q f : ℍ → ℂ) :
    (serreFirstOrderOperator k q).eval f = serreFirstOrderFactor k q f := by
  rw [MonicSerreOperator.eval, Fin.sum_univ_two]
  have h0 : (serreFirstOrderOperator k q).coeff 0 = -q := rfl
  have h1 : (serreFirstOrderOperator k q).coeff 1 = 1 := rfl
  have hi0 : ((serreDerivativeState^[(↑(0 : Fin 2))]) (k, f)).2 = f := rfl
  have hi1 : ((serreDerivativeState^[(↑(1 : Fin 2))]) (k, f)).2 = serreDerivative k f := by
    change ((serreDerivativeState^[1]) (k, f)).2 = serreDerivative k f
    rw [Function.iterate_succ_apply', serreDerivativeState,
      serreDerivativeState_iterate_fst, Function.iterate_zero_apply]
    simp only [Nat.cast_zero, mul_zero, add_zero]
  rw [h0, h1]
  rw [hi0, hi1]
  simp only [one_mul, serreFirstOrderFactor, neg_mul, sub_eq_add_neg]
  exact add_comm (-(q * f)) (serreDerivative k f)

/-- The Darboux first-order arrow intertwines the weight-`k` and weight-`k+2` slash actions when
its coefficient has weight two. -/
theorem serreFirstOrderFactor_slash_equivariant {k : ℤ} {q f : ℍ → ℂ}
    (hf : MDiff f) {γ : SL(2, ℤ)} (hq : q ∣[(2 : ℤ)] γ = q) :
    serreFirstOrderFactor k q f ∣[k + 2] γ =
      serreFirstOrderFactor k q (f ∣[k] γ) := by
  rw [serreFirstOrderFactor, serreFirstOrderFactor, SlashAction.sub_slash,
    serreDerivative_slash_equivariant hf]
  rw [show k + 2 = 2 + k by omega, ModularForm.mul_slash_SL2, hq]

/-- A nowhere-zero function lies in the kernel of its logarithmic first-order factor. -/
theorem serreFirstOrderFactor_self (k : ℂ) {F : ℍ → ℂ} (hF : ∀ z, F z ≠ 0) :
    serreFirstOrderFactor k (serreLogDerivative k F) F = 0 := by
  funext z; simp [serreFirstOrderFactor, serreLogDerivative, hF z]

/-- Variation of constants: after multiplying by the chosen solution, its logarithmic
first-order factor is multiplication by the normalized derivative of the new scalar factor. -/
theorem serreFirstOrderFactor_mul_solution (k : ℂ) {F z : ℍ → ℂ}
    (hF : MDiff F) (hF0 : ∀ τ, F τ ≠ 0) (hz : MDiff z) :
    serreFirstOrderFactor k (serreLogDerivative k F) (F * z) = F * D z := by
  rw [serreFirstOrderFactor]
  have hmul := serreDerivative_mul k 0 hF hz
  simp only [add_zero] at hmul
  rw [hmul]
  have hzero : serreDerivative 0 z = D z := by
    ext τ
    simp [serreDerivative]
  rw [hzero]
  funext τ
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply, serreLogDerivative]
  field_simp [hF0 τ]
  ring

/-- An actual primitive of `g/F` gives an explicit lift through the first-order factor. -/
theorem serreFirstOrderFactor_lift_of_primitive (k : ℂ) {F g z : ℍ → ℂ}
    (hF : MDiff F) (hF0 : ∀ τ, F τ ≠ 0) (hz : MDiff z) (hDz : D z = g / F) :
    serreFirstOrderFactor k (serreLogDerivative k F) (F * z) = g := by
  rw [serreFirstOrderFactor_mul_solution k hF hF0 hz, hDz]
  funext τ; simp only [Pi.mul_apply, Pi.div_apply]
  simpa only [div_eq_mul_inv, mul_assoc] using mul_div_cancel_left₀ (g τ) (hF0 τ)

/-- A holomorphic first-order factor annihilating `F` forces its Serre derivative to vanish at
every zero of `F`.  Thus a simple interior zero obstructs such a factorization. -/
theorem serreDerivative_eq_zero_at_zero_of_firstOrderFactor_eq_zero (k : ℂ)
    {q F : ℍ → ℂ} (hAF : serreFirstOrderFactor k q F = 0) {z : ℍ} (hFz : F z = 0) :
    serreDerivative k F z = 0 := by
  have hz := congrFun hAF z
  simp only [serreFirstOrderFactor, Pi.zero_apply] at hz
  change serreDerivative k F z - q z * F z = 0 at hz
  rw [hFz, mul_zero, sub_zero] at hz
  exact hz

/-- In particular, a function with a simple interior zero cannot lie in the kernel of a
first-order factor having a holomorphic coefficient there. -/
theorem firstOrderFactor_ne_zero_of_simpleZero (k : ℂ) {q F : ℍ → ℂ} {z : ℍ}
    (hFz : F z = 0) (hDFz : serreDerivative k F z ≠ 0) :
    serreFirstOrderFactor k q F ≠ 0 := by
  intro hAF
  exact hDFz (serreDerivative_eq_zero_at_zero_of_firstOrderFactor_eq_zero k hAF hFz)

/-- Coefficients of the quotient, constructed from the top down.  At stage `t + 1`, all
coefficients occurring in the sum were constructed at strictly earlier stages. -/
@[expose]
def darbouxDescendingCoeff (s : ℕ) (b : ℕ → ℍ → ℂ) (q : ℍ → ℂ) : ℕ → ℍ → ℂ
  | 0 => 1
  | t + 1 => b (s - t) + ∑ u : Fin (t + 1),
      darbouxDescendingCoeff s b q u *
        (((s - u).choose (s - t) : ℂ) • ((serreDerivativeState^[(t - u)]) (2, q)).2)
termination_by t => t
decreasing_by omega

@[simp]
theorem darbouxDescendingCoeff_zero (s : ℕ) (b : ℕ → ℍ → ℂ) (q : ℍ → ℂ) :
    darbouxDescendingCoeff s b q 0 = 1 := by
  rw [darbouxDescendingCoeff]

/-- The explicit triangular recursion used to obtain each successive quotient coefficient. -/
theorem darbouxDescendingCoeff_succ (s t : ℕ) (b : ℕ → ℍ → ℂ) (q : ℍ → ℂ) :
    darbouxDescendingCoeff s b q (t + 1) = b (s - t) + ∑ u : Fin (t + 1),
      darbouxDescendingCoeff s b q u *
        (((s - u).choose (s - t) : ℂ) • ((serreDerivativeState^[(t - u)]) (2, q)).2) := by
  rw [darbouxDescendingCoeff]

/-- The same triangular recursion indexed by the derivative order of `q`, rather than by the
already-constructed coefficient. -/
theorem darbouxDescendingCoeff_succ_rev (s t : ℕ) (b : ℕ → ℍ → ℂ) (q : ℍ → ℂ) :
    darbouxDescendingCoeff s b q (t + 1) = b (s - t) + ∑ a : Fin (t + 1),
      darbouxDescendingCoeff s b q (t - a) *
        (((s - (t - a)).choose (s - t) : ℂ) • ((serreDerivativeState^[a]) (2, q)).2) := by
  rw [darbouxDescendingCoeff_succ]
  apply congrArg (b (s - t) + ·)
  rw [Fintype.sum_bijective Fin.rev Fin.rev_bijective
    (fun u : Fin (t + 1) ↦ darbouxDescendingCoeff s b q u *
      (((s - u).choose (s - t) : ℂ) • ((serreDerivativeState^[(t - u)]) (2, q)).2))
    (fun a : Fin (t + 1) ↦ darbouxDescendingCoeff s b q (t - a) *
      (((s - (t - a)).choose (s - t) : ℂ) • ((serreDerivativeState^[a]) (2, q)).2))]
  intro a
  simp only [Fin.val_rev]
  have ha : (a : ℕ) ≤ t := Nat.le_of_lt_succ a.isLt
  have hrev : t + 1 - ((a : ℕ) + 1) = t - a := by omega
  rw [hrev]
  rw [Nat.sub_sub_self ha]

/-- Regroup the binomial correction in the composite by the remaining derivative order. -/
theorem darbouxCorrection_sum_eq (k : ℂ) (s : ℕ) (b : ℕ → ℍ → ℂ) (q f : ℍ → ℂ) :
    (∑ u ∈ Finset.range (s + 1), darbouxDescendingCoeff s b q u *
      ∑ a ∈ Finset.range (s - u + 1), (s - u).choose a •
        (((serreDerivativeState^[a]) (2, q)).2 * ((serreDerivativeState^[(s - u - a)]) (k, f)).2)) =
      ∑ t ∈ Finset.range (s + 1),
        (darbouxDescendingCoeff s b q (t + 1) - b (s - t)) *
          ((serreDerivativeState^[(s - t)]) (k, f)).2 := by
  simp_rw [Finset.mul_sum]
  have hshape :
      (∑ u ∈ Finset.range (s + 1), ∑ a ∈ Finset.range (s - u + 1),
        darbouxDescendingCoeff s b q u *
          (s - u).choose a •
            (((serreDerivativeState^[a]) (2, q)).2 *
              ((serreDerivativeState^[(s - u - a)]) (k, f)).2)) =
        ∑ u ∈ Finset.range (s + 1), ∑ a ∈ Finset.range (s + 1 - u),
          darbouxDescendingCoeff s b q u *
            (s - u).choose a •
              (((serreDerivativeState^[a]) (2, q)).2 *
                ((serreDerivativeState^[(s - u - a)]) (k, f)).2) := by
    apply Finset.sum_congr rfl
    intro u hu
    have hu' : u ≤ s := Finset.mem_range_succ_iff.mp hu
    rw [show s - u + 1 = s + 1 - u by omega]
  rw [hshape, ← Finset.sum_range_diag_flip]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t ≤ s := Finset.mem_range_succ_iff.mp ht
  funext z
  have hrec := congrFun (darbouxDescendingCoeff_succ s t b q) z
  simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply,
    Pi.natCast_apply, nsmul_eq_mul, smul_eq_mul] at hrec ⊢
  rw [Fin.sum_univ_eq_sum_range
    (fun u : ℕ ↦ darbouxDescendingCoeff s b q u z *
      (((s - u).choose (s - t) : ℂ) * ((serreDerivativeState^[(t - u)]) (2, q)).2 z))
    (t + 1)] at hrec
  have hindex :
      (∑ u ∈ Finset.range (t + 1),
        darbouxDescendingCoeff s b q u z *
          ((s - u).choose (t - u) : ℂ) *
            (((serreDerivativeState^[(t - u)]) (2, q)).2 z *
              ((serreDerivativeState^[(s - u - (t - u))]) (k, f)).2 z)) =
        ∑ u ∈ Finset.range (t + 1),
          darbouxDescendingCoeff s b q u z *
            ((s - u).choose (t - u) : ℂ) *
              (((serreDerivativeState^[(t - u)]) (2, q)).2 z *
                ((serreDerivativeState^[(s - t)]) (k, f)).2 z) := by
    apply Finset.sum_congr rfl
    intro u hu
    have hu' : u ≤ t := Finset.mem_range_succ_iff.mp hu
    rw [show s - u - (t - u) = s - t by omega]
  have hindex' := hindex
  simp only [mul_assoc] at hindex'
  rw [hindex']
  have hsum :
      (∑ u ∈ Finset.range (t + 1),
        darbouxDescendingCoeff s b q u z *
          ((s - u).choose (t - u) : ℂ) *
            (((serreDerivativeState^[(t - u)]) (2, q)).2 z *
              ((serreDerivativeState^[(s - t)]) (k, f)).2 z)) =
        (∑ u ∈ Finset.range (t + 1),
          darbouxDescendingCoeff s b q u z *
            ((s - u).choose (s - t) : ℂ) *
              ((serreDerivativeState^[(t - u)]) (2, q)).2 z) *
          ((serreDerivativeState^[(s - t)]) (k, f)).2 z := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u hu
    have hu' : u ≤ t := Finset.mem_range_succ_iff.mp hu
    have hsum' : s - u = (t - u) + (s - t) := by omega
    rw [Nat.choose_symm_of_eq_add hsum']
    ring
  have hsum' := hsum
  simp only [mul_assoc] at hsum'
  rw [hsum']
  rw [hrec]
  ring

/-- The leading sum and the triangular correction telescope, leaving only the zero-order
remainder. -/
theorem sum_darboux_telescoping {R : Type*} [CommRing R] (s : ℕ) (b d J : ℕ → R)
    (hb : b (s + 1) = 1) (hd : d 0 = 1) :
    (∑ t ∈ Finset.range (s + 2), b (s + 1 - t) * J (s + 1 - t)) =
      (∑ u ∈ Finset.range (s + 1), d u * J (s - u + 1)) -
        (∑ t ∈ Finset.range (s + 1), (d (t + 1) - b (s - t)) * J (s - t)) +
          d (s + 1) * J 0 := by
  have hL :
      (∑ t ∈ Finset.range (s + 2), b (s + 1 - t) * J (s + 1 - t)) =
        b (s + 1) * J (s + 1) +
          ∑ t ∈ Finset.range (s + 1), b (s - t) * J (s - t) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    rw [add_comm]
    apply congrArg (b (s + 1) * J (s + 1) + ·)
    apply Finset.sum_congr rfl
    intro t _
    rw [show s + 1 - (t + 1) = s - t by omega]
  have hD :
      (∑ u ∈ Finset.range (s + 1), d u * J (s - u + 1)) =
        d 0 * J (s + 1) + ∑ u ∈ Finset.range s, d (u + 1) * J (s - u) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    rw [add_comm]
    apply congrArg (d 0 * J (s + 1) + ·)
    apply Finset.sum_congr rfl
    intro u hu
    have hu' : u < s := Finset.mem_range.mp hu
    rw [show s - (u + 1) + 1 = s - u by omega]
  have hC :
      (∑ t ∈ Finset.range (s + 1), (d (t + 1) - b (s - t)) * J (s - t)) =
        (∑ t ∈ Finset.range s, (d (t + 1) - b (s - t)) * J (s - t)) +
          (d (s + 1) - b 0) * J 0 := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self]
  have hB :
      (∑ t ∈ Finset.range (s + 1), b (s - t) * J (s - t)) =
        (∑ t ∈ Finset.range s, b (s - t) * J (s - t)) + b 0 * J 0 := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self]
  rw [hL, hD, hC, hB, hb, hd]
  simp only [one_mul, sub_mul, Finset.sum_sub_distrib]; ring

/-- The top-down triangular equations uniquely determine the quotient coefficients. -/
theorem eq_darbouxDescendingCoeff_iff {s : ℕ} {b : ℕ → ℍ → ℂ} {q : ℍ → ℂ}
    {c : ℕ → ℍ → ℂ} :
    c = darbouxDescendingCoeff s b q ↔
      c 0 = 1 ∧ ∀ t, c (t + 1) = b (s - t) + ∑ u : Fin (t + 1),
        c u * (((s - u).choose (s - t) : ℂ) • ((serreDerivativeState^[(t - u)]) (2, q)).2) := by
  constructor
  · rintro rfl
    exact ⟨darbouxDescendingCoeff_zero s b q, fun t =>
      darbouxDescendingCoeff_succ s t b q⟩
  · rintro ⟨hc0, hstep⟩
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | n
      · simpa only [darbouxDescendingCoeff_zero] using hc0
      · rw [hstep n, darbouxDescendingCoeff_succ]
        apply congrArg (b (s - n) + ·)
        apply Finset.sum_congr rfl
        intro u _
        rw [ih u u.isLt]

/-- Holomorphy is preserved at every stage of the finite triangular recursion. -/
theorem darbouxDescendingCoeff_mdifferentiable {s : ℕ} {b : ℕ → ℍ → ℂ} {q : ℍ → ℂ}
    (hb : ∀ n, MDiff (b n)) (hq : MDiff q) :
    ∀ t, MDiff (darbouxDescendingCoeff s b q t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | t
    · rw [darbouxDescendingCoeff_zero]
      exact mdifferentiable_const
    · rw [darbouxDescendingCoeff_succ]
      apply (hb (s - t)).add
      exact MDifferentiable.sum fun u _ =>
        (ih u u.isLt).mul
          ((serreDerivativeState_iterate_mdifferentiable 2 hq (t - u)).const_smul
            ((s - u).choose (s - t) : ℂ))

/-- Closure data shared by modular, weakly modular, and cusp-holomorphic coefficient classes.
The natural index records half the modular weight. -/
structure DarbouxCoefficientClass (P : ℕ → (ℍ → ℂ) → Prop) where
  zero (n : ℕ) : P n 0
  one : P 0 1
  add {n : ℕ} {f g : ℍ → ℂ} : P n f → P n g → P n (f + g)
  mul {a b : ℕ} {f g : ℍ → ℂ} : P a f → P b g → P (a + b) (f * g)
  smul {n : ℕ} (c : ℂ) {f : ℍ → ℂ} : P n f → P n (c • f)

namespace DarbouxCoefficientClass

/-- A coefficient class closed under addition is closed under finite sums. -/
theorem sum {P : ℕ → (ℍ → ℂ) → Prop} (hP : DarbouxCoefficientClass P)
    {ι : Type*} (n : ℕ) (S : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ S, P n (f i)) : P n (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hP.zero n
  | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      exact hP.add (hf a (Finset.mem_insert_self a S))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end DarbouxCoefficientClass

/-- Any graded coefficient class with the elementary ring closures is preserved by the triangular
Darboux recursion.  This is the common finite argument used for modular, weak, and cusp-holomorphic
coefficients; the hypotheses supply precisely the relevant class membership of the input jets. -/
theorem darbouxDescendingCoeff_mem_class {P : ℕ → (ℍ → ℂ) → Prop}
    (hP : DarbouxCoefficientClass P) {s : ℕ} {b : ℕ → ℍ → ℂ} {q : ℍ → ℂ}
    {n : ℕ} (hb : ∀ t < n, P (t + 1) (b (s - t)))
    (hq : ∀ r < n, P (r + 1) (((serreDerivativeState^[r]) (2, q)).2)) :
    P n (darbouxDescendingCoeff s b q n) := by
  have aux : ∀ m ≤ n, P m (darbouxDescendingCoeff s b q m) := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | m
      · rw [darbouxDescendingCoeff_zero]
        exact hP.one
      · rw [darbouxDescendingCoeff_succ]
        apply hP.add (hb m (by omega))
        apply hP.sum (m + 1)
        intro u _
        have hu : (u : ℕ) ≤ m := Nat.le_of_lt_succ u.isLt
        have hterm := hP.mul (ih u u.isLt (by omega))
          (hP.smul ((s - u).choose (s - m) : ℂ) (hq (m - u) (by omega)))
        simpa only [show u + (m - u + 1) = m + 1 by omega] using hterm
  exact aux n le_rfl

/-- Membership of a holomorphic scalar coefficient of modular weight `2n` on `Γ`. -/
def IsModularCoefficient (Γ : Subgroup SL(2, ℤ)) (n : ℕ) (f : ℍ → ℂ) : Prop :=
  MDiff f ∧ ∀ γ ∈ Γ, f ∣[(2 * (n : ℤ))] γ = f

/-- Unfold coefficient covariance across importing modules. -/
theorem isModularCoefficient_iff {Γ : Subgroup SL(2, ℤ)} {n : ℕ} {f : ℍ → ℂ} :
    IsModularCoefficient Γ n f ↔
      MDiff f ∧ ∀ γ ∈ Γ, f ∣[(2 * (n : ℤ))] γ = f := Iff.rfl

/-- Holomorphic scalar modular coefficients have exactly the elementary closures required by the
Darboux recursion. -/
theorem isModularCoefficient_class (Γ : Subgroup SL(2, ℤ)) :
    DarbouxCoefficientClass (IsModularCoefficient Γ) where
  zero n := by
    refine ⟨mdifferentiable_const, ?_⟩
    intro γ _
    simp
  one := by
    refine ⟨mdifferentiable_const, ?_⟩
    intro γ _
    ext z
    simp [ModularForm.SL_slash_apply]
  add hf hg := by
    refine ⟨hf.1.add hg.1, ?_⟩
    intro γ hγ
    rw [SlashAction.add_slash, hf.2 γ hγ, hg.2 γ hγ]
  mul {a b} {f g} hf hg := by
    refine ⟨hf.1.mul hg.1, ?_⟩
    intro γ hγ
    rw [show (2 * ((a + b : ℕ) : ℤ)) = 2 * (a : ℤ) + 2 * (b : ℤ) by push_cast; ring,
      ModularForm.mul_slash_SL2, hf.2 γ hγ, hg.2 γ hγ]
  smul {n} c {f} hf := by
    refine ⟨hf.1.const_smul c, ?_⟩
    intro γ hγ
    rw [ModularForm.SL_smul_slash, hf.2 γ hγ]

/-- Membership of a native weak scalar coefficient of weight `2n`. -/
def IsWeakCoefficient (Γ : Subgroup SL(2, ℤ)) (n : ℕ) (f : ℍ → ℂ) : Prop :=
  IsWeakForm Γ (2 * (n : ℤ)) f

/-- Native weak coefficients have all ring closures needed by the recursion. -/
theorem isWeakCoefficient_class (Γ : Subgroup SL(2, ℤ)) :
    DarbouxCoefficientClass (IsWeakCoefficient Γ) where
  zero _ := isWeakForm_zero
  one := by
    rw [IsWeakCoefficient]
    simpa only [Int.ofNat_zero, mul_zero, Pi.one_def] using (isWeakForm_const (Γ := Γ) 1)
  add hf hg := hf.add hg
  mul {a b} {f g} hf hg := by
    rw [IsWeakCoefficient]
    convert hf.mul hg using 1
    push_cast; ring
  smul {n} c {f} hf := hf.smul c

/-- Starting from weight two, the iterated Serre jets have weights `2(r+1)`. -/
theorem iteratedSerreDerivative_two_isModularCoefficient
    {Γ : Subgroup SL(2, ℤ)} {q : ℍ → ℂ} (hq : IsModularCoefficient Γ 1 q) :
    ∀ r, IsModularCoefficient Γ (r + 1) (((serreDerivativeState^[r]) (2, q)).2)
  | 0 => by simpa only [Function.iterate_zero_apply, zero_add] using hq
  | r + 1 => by
      rw [Function.iterate_succ_apply', serreDerivativeState, serreDerivativeState_iterate_fst]
      have hr := iteratedSerreDerivative_two_isModularCoefficient hq r
      refine ⟨serreDerivative_mdifferentiable _ hr.1, ?_⟩
      intro γ hγ
      rw [show (2 : ℂ) + 2 * (r : ℂ) = ((2 * ((r + 1 : ℕ) : ℤ) : ℤ) : ℂ) by
        push_cast
        ring]
      rw [show 2 * (((r + 1) + 1 : ℕ) : ℤ) = 2 * ((r + 1 : ℕ) : ℤ) + 2 by
        push_cast
        ring]
      exact serreDerivative_slash_invariant hr.1 (hr.2 γ hγ)

/-- Read a finite operator coefficient using a natural index, returning zero outside its finite
coefficient range. -/
def MonicSerreOperator.coeffNat {k : ℂ} {s : ℕ} (L : MonicSerreOperator k s) (n : ℕ) : ℍ → ℂ :=
  if h : n < s + 1 then L.coeff ⟨n, h⟩ else 0

/-- A natural coefficient index inside the finite range reads the corresponding coefficient. -/
theorem MonicSerreOperator.coeffNat_eq_of_lt {k : ℂ} {s n : ℕ}
    (L : MonicSerreOperator k s) (h : n < s + 1) : L.coeffNat n = L.coeff ⟨n, h⟩ := by
  rw [coeffNat, dite_eq_left h]

/-- Evaluation of an operator, with its coefficients read from the leading coefficient downwards. -/
theorem MonicSerreOperator.eval_eq_sum_descending {k : ℂ} {s : ℕ}
    (L : MonicSerreOperator k (s + 1)) (f : ℍ → ℂ) :
    L.eval f = ∑ t ∈ Finset.range (s + 2), L.coeffNat (s + 1 - t) *
      ((serreDerivativeState^[(s + 1 - t)]) (k, f)).2 := by
  rw [MonicSerreOperator.eval, Fin.sum_univ_eq_sum_range_sub]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t ≤ s + 1 := Finset.mem_range_succ_iff.mp ht
  rw [MonicSerreOperator.coeffNat, dite_eq_left (by omega)]

/-- The zero-order coefficient left by the finite triangular Darboux recursion. -/
def darbouxRemainder {k : ℂ} {s : ℕ} (L : MonicSerreOperator k (s + 1)) (q : ℍ → ℂ) :
    ℍ → ℂ :=
  darbouxDescendingCoeff s L.coeffNat q (s + 1)

/-- The canonical monic quotient produced by the finite triangular Darboux recursion. -/
@[expose]
def darbouxQuotient {k : ℂ} {s : ℕ} (L : MonicSerreOperator k (s + 1)) (q : ℍ → ℂ) :
    MonicSerreOperator (k + 2) s where
  coeff i := darbouxDescendingCoeff s L.coeffNat q (s - i)
  monic := by
    change darbouxDescendingCoeff s L.coeffNat q (s - s) = 1
    simp only [Nat.sub_self, darbouxDescendingCoeff_zero]

/-- Holomorphic input coefficients and a holomorphic logarithmic derivative give a quotient with
holomorphic coefficients. -/
theorem darbouxQuotient_coeff_mdifferentiable {k : ℂ} {s : ℕ}
    (L : MonicSerreOperator k (s + 1)) (q : ℍ → ℂ)
    (hL : ∀ j, MDiff (L.coeff j)) (hq : MDiff q) (i : Fin (s + 1)) :
    MDiff ((darbouxQuotient L q).coeff i) := by
  apply darbouxDescendingCoeff_mdifferentiable (q := q) _ hq
  intro n
  rw [MonicSerreOperator.coeffNat]
  split
  · exact hL _
  · exact mdifferentiable_const

/-- If the input coefficient of descending index `t` has weight `2(t+1)` and `q` has weight two,
then quotient coefficient `i` has the required weight `2(s-i)`. -/
theorem darbouxQuotient_coeff_isModularCoefficient {Γ : Subgroup SL(2, ℤ)}
    {k : ℂ} {s : ℕ} (L : MonicSerreOperator k (s + 1)) {q : ℍ → ℂ}
    (i : Fin (s + 1))
    (hL : ∀ t < s - i, IsModularCoefficient Γ (t + 1) (L.coeffNat (s - t)))
    (hq : IsModularCoefficient Γ 1 q) :
    IsModularCoefficient Γ (s - i) ((darbouxQuotient L q).coeff i) := by
  change IsModularCoefficient Γ (s - i) (darbouxDescendingCoeff s L.coeffNat q (s - i))
  exact darbouxDescendingCoeff_mem_class (isModularCoefficient_class Γ) hL
    (fun r _ ↦ iteratedSerreDerivative_two_isModularCoefficient hq r)

/-- The corresponding preservation theorem for any independently supplied weak or cusp-holomorphic
graded coefficient class. -/
theorem darbouxQuotient_coeff_mem_class {P : ℕ → (ℍ → ℂ) → Prop}
    (hP : DarbouxCoefficientClass P) {k : ℂ} {s : ℕ}
    (L : MonicSerreOperator k (s + 1)) {q : ℍ → ℂ}
    (i : Fin (s + 1))
    (hL : ∀ t < s - i, P (t + 1) (L.coeffNat (s - t)))
    (hq : ∀ r < s - i, P (r + 1) (((serreDerivativeState^[r]) (2, q)).2)) :
    P (s - i) ((darbouxQuotient L q).coeff i) := by
  change P (s - i) (darbouxDescendingCoeff s L.coeffNat q (s - i))
  exact darbouxDescendingCoeff_mem_class hP hL hq

/-- In particular, native weak coefficient hypotheses are preserved by every coefficient of the
quotient.  Cusp control of the Serre jets is supplied independently, so no universal weak-solution
surjectivity is asserted. -/
theorem darbouxQuotient_coeff_isWeak {Γ : Subgroup SL(2, ℤ)}
    {k : ℂ} {s : ℕ} (L : MonicSerreOperator k (s + 1)) {q : ℍ → ℂ}
    (i : Fin (s + 1))
    (hL : ∀ t < s - i, IsWeakCoefficient Γ (t + 1) (L.coeffNat (s - t)))
    (hq : ∀ r < s - i, IsWeakCoefficient Γ (r + 1) (((serreDerivativeState^[r]) (2, q)).2)) :
    IsWeakCoefficient Γ (s - i) ((darbouxQuotient L q).coeff i) :=
  darbouxQuotient_coeff_mem_class (isWeakCoefficient_class Γ) L i hL hq

/-- Evaluation of the canonical quotient, with its coefficients read in their construction
order from the leading coefficient downwards. -/
theorem darbouxQuotient_eval_eq_sum_descending {k : ℂ} {s : ℕ}
    (L : MonicSerreOperator k (s + 1)) (q f : ℍ → ℂ) :
    (darbouxQuotient L q).eval f = ∑ u ∈ Finset.range (s + 1),
      darbouxDescendingCoeff s L.coeffNat q u *
        ((serreDerivativeState^[(s - u)]) ((k + 2), f)).2 := by
  rw [MonicSerreOperator.eval, Fin.sum_univ_eq_sum_range_sub]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [darbouxQuotient]
  have hu' : u ≤ s := Finset.mem_range_succ_iff.mp hu
  rw [Nat.sub_sub_self hu']

/-- Explicit expansion of the quotient applied to the first-order factor. -/
theorem darbouxQuotient_eval_firstOrderFactor {k : ℂ} {s : ℕ}
    (L : MonicSerreOperator k (s + 1)) {q f : ℍ → ℂ}
    (hq : MDiff q) (hf : MDiff f) :
    (darbouxQuotient L q).eval (serreFirstOrderFactor k q f) =
      ∑ u ∈ Finset.range (s + 1), darbouxDescendingCoeff s L.coeffNat q u *
        (((serreDerivativeState^[(s - u + 1)]) (k, f)).2 -
          ∑ a ∈ Finset.range (s - u + 1), (s - u).choose a •
            (((serreDerivativeState^[a]) (2, q)).2 *
              ((serreDerivativeState^[(s - u - a)]) (k, f)).2)) := by
  rw [darbouxQuotient_eval_eq_sum_descending]
  apply Finset.sum_congr rfl
  intro u _
  rw [iteratedSerreDerivative_firstOrderFactor k hq hf]

/-- Before using a solution, the canonical quotient factors the operator up to one scalar
zero-order remainder. -/
theorem eval_eq_darbouxQuotient_add_remainder {k : ℂ} {s : ℕ}
    (L : MonicSerreOperator k (s + 1)) {q f : ℍ → ℂ}
    (hq : MDiff q) (hf : MDiff f) :
    L.eval f = (darbouxQuotient L q).eval (serreFirstOrderFactor k q f) +
      darbouxRemainder L q * f := by
  rw [MonicSerreOperator.eval_eq_sum_descending,
    darbouxQuotient_eval_firstOrderFactor L hq hf]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, darbouxCorrection_sum_eq]
  have hmonic : L.coeffNat (s + 1) = 1 := by
    rw [MonicSerreOperator.coeffNat, dite_eq_left (by omega)]
    simpa only [Fin.last] using L.monic
  simpa only [darbouxRemainder, Function.iterate_zero_apply] using
    sum_darboux_telescoping s L.coeffNat (darbouxDescendingCoeff s L.coeffNat q)
      (fun j => ((serreDerivativeState^[j]) (k, f)).2) hmonic
      (darbouxDescendingCoeff_zero s L.coeffNat q)

/-- A quotient operator factors `L` through `q` when the equality holds on every holomorphic test
function, not merely on solutions of `L`. -/
def IsSerreRightFactor {k : ℂ} {s : ℕ} (L : MonicSerreOperator k (s + 1))
    (Q : MonicSerreOperator (k + 2) s) (q : ℍ → ℂ) : Prop :=
  ∀ f : ℍ → ℂ, MDiff f → L.eval f = Q.eval (serreFirstOrderFactor k q f)

/-- Apply a right-factor identity to one holomorphic test function. -/
theorem IsSerreRightFactor.eval_eq {k : ℂ} {s : ℕ}
    {L : MonicSerreOperator k (s + 1)} {Q : MonicSerreOperator (k + 2) s}
    {q f : ℍ → ℂ} (h : IsSerreRightFactor L Q q) (hf : MDiff f) :
    L.eval f = Q.eval (serreFirstOrderFactor k q f) := h f hf

/-- A nowhere-zero solution forces the scalar Darboux remainder to vanish. -/
theorem darbouxRemainder_eq_zero_of_solution {k : ℂ} {s : ℕ}
    (L : MonicSerreOperator k (s + 1)) {F : ℍ → ℂ}
    (hF : L.IsSolution F) (hF0 : ∀ z, F z ≠ 0) :
    darbouxRemainder L (serreLogDerivative k F) = 0 := by
  have hq : MDiff (serreLogDerivative k F) := by
    rw [serreLogDerivative]
    exact (serreDerivative_mdifferentiable k hF.1).div hF.1 hF0
  have hQ0 : (darbouxQuotient L (serreLogDerivative k F)).eval 0 = 0 := by
    simpa using (darbouxQuotient L (serreLogDerivative k F)).eval_smul
      0 (f := (1 : ℍ → ℂ)) mdifferentiable_const
  have hid := eval_eq_darbouxQuotient_add_remainder L hq hF.1
  rw [hF.2, serreFirstOrderFactor_self k hF0, hQ0] at hid
  funext z
  have hz := congrFun hid z
  simp only [Pi.zero_apply, Pi.add_apply, Pi.mul_apply, zero_add] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_right (hF0 z)

/-- The triangular quotient is an actual right factor whenever the operator has a nowhere-zero
holomorphic solution. -/
theorem darbouxFactorization {k : ℂ} {s : ℕ}
    (L : MonicSerreOperator k (s + 1)) {F : ℍ → ℂ}
    (hF : L.IsSolution F) (hF0 : ∀ z, F z ≠ 0) :
    IsSerreRightFactor L (darbouxQuotient L (serreLogDerivative k F))
      (serreLogDerivative k F) := by
  have hq : MDiff (serreLogDerivative k F) := by
    rw [serreLogDerivative]
    exact (serreDerivative_mdifferentiable k hF.1).div hF.1 hF0
  intro f hf
  rw [eval_eq_darbouxQuotient_add_remainder L hq hf,
    darbouxRemainder_eq_zero_of_solution L hF hF0, zero_mul, add_zero]

/-- For a scalar-character continuation of `F`, the Darboux arrow intertwines the two slash
representations. -/
theorem darbouxSolutionMap_slash_intertwines {k : ℤ}
    {F f : ℍ → ℂ} (hF : MDiff F) {γ : SL(2, ℤ)} {χ : ℂ}
    (hFslash : F ∣[k] γ = χ • F) (hf : MDiff f) :
    serreFirstOrderFactor k (serreLogDerivative k F) (f ∣[k] γ) =
      serreFirstOrderFactor k (serreLogDerivative k F) f ∣[k + 2] γ := by
  symm
  apply serreFirstOrderFactor_slash_equivariant hf
  exact serreLogDerivative_slash_character hF hFslash

/-- A proved right factor sends every holomorphic solution of `L` to a solution of its quotient. -/
theorem IsSerreRightFactor.map_solution {k : ℂ} {s : ℕ}
    {L : MonicSerreOperator k (s + 1)} {Q : MonicSerreOperator (k + 2) s}
    {q f : ℍ → ℂ} (hfactor : IsSerreRightFactor L Q q) (hq : MDiff q)
    (hf : L.IsSolution f) : Q.IsSolution (serreFirstOrderFactor k q f) := by
  refine ⟨serreFirstOrderFactor_mdifferentiable k hq hf.1, ?_⟩
  calc
    Q.eval (serreFirstOrderFactor k q f) = L.eval f := (hfactor f hf.1).symm
    _ = 0 := hf.2

/-- In order one the triangular quotient is the identity.  The zero remainder is forced by the
actual nowhere-zero solution, rather than assumed as an operator factorization. -/
theorem orderOne_darbouxFactorization {k : ℂ} (L : MonicSerreOperator k 1) {F : ℍ → ℂ}
    (hF : L.IsSolution F) (hF0 : ∀ z, F z ≠ 0) :
    IsSerreRightFactor L (MonicSerreOperator.identity (k + 2)) (serreLogDerivative k F) := by
  intro f _
  rw [MonicSerreOperator.eval_orderOne, MonicSerreOperator.eval_orderZero]
  funext z
  have hLF := congrFun hF.2 z
  rw [MonicSerreOperator.eval_orderOne] at hLF
  change L.coeff 0 z * F z + serreDerivative k F z = 0 at hLF
  change L.coeff 0 z * f z + serreDerivative k f z =
    serreDerivative k f z - (serreDerivative k F z / F z) * f z
  have ha_mul : L.coeff 0 z * F z = -serreDerivative k F z := by
    linear_combination hLF
  have ha : L.coeff 0 z = -serreDerivative k F z / F z :=
    (eq_div_iff (hF0 z)).2 ha_mul
  rw [ha]
  ring

/-- In order one, the canonical triangular quotient is definitionally the monic identity after
extensionality of its sole coefficient. -/
theorem darbouxQuotient_orderOne_eq_identity {k : ℂ}
    (L : MonicSerreOperator k 1) (q : ℍ → ℂ) :
    darbouxQuotient L q = MonicSerreOperator.identity (k + 2) := by
  cases L with
  | mk coeff monic =>
      apply MonicSerreOperator.ext
      funext i z
      fin_cases i
      simp only [darbouxQuotient, Nat.zero_sub, darbouxDescendingCoeff_zero,
        MonicSerreOperator.identity, Pi.one_apply]

end

end TauCeti
