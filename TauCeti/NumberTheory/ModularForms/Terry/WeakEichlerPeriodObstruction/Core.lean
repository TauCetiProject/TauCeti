/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EichlerIntegral.Transformation
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.NumberTheory.ModularForms.WeakForm
public import Mathlib.NumberTheory.ModularForms.Derivative

import TauCeti.Analysis.Complex.UpperHalfPlane.Primitive
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Weak Eichler primitives and their period obstruction

This file constructs normalized iterated primitives of weak modular forms, retaining polar modes
and comparing cusp forms with the existing `eichlerIntegral` transformation theorem.
-/

public noncomputable section

open UpperHalfPlane ModularForm Function Matrix.SpecialLinearGroup Polynomial
open scoped Manifold MatrixGroups ModularForm Derivative Polynomial

namespace TauCeti

/-- A normalized one-fold primitive based at `τ₀`.  The factor `2πi` converts the ordinary
complex derivative of the wedge integral into `Derivative.normalizedDerivOfComplex`. -/
def normalizedPrimitiveAt (τ₀ : ℍ) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  (2 * Real.pi * Complex.I) * Complex.wedgeIntegral τ₀ τ (f ∘ ofComplex)

@[simp]
theorem normalizedPrimitiveAt_self (τ₀ : ℍ) (f : ℍ → ℂ) :
    normalizedPrimitiveAt τ₀ f τ₀ = 0 := by
  simp [normalizedPrimitiveAt, Complex.wedgeIntegral]

@[simp]
theorem normalizedPrimitiveAt_zero (τ₀ : ℍ) :
    normalizedPrimitiveAt τ₀ (0 : ℍ → ℂ) = 0 := by
  funext τ
  simp [normalizedPrimitiveAt, Complex.wedgeIntegral]

/-- Locally identify the normalized primitive through `ofComplex` with its wedge integral. -/
private theorem normalizedPrimitiveAt_comp_ofComplex_eventuallyEq
    (τ₀ τ : ℍ) (f : ℍ → ℂ) :
    normalizedPrimitiveAt τ₀ f ∘ UpperHalfPlane.ofComplex =ᶠ[nhds (τ : ℂ)]
      fun z : ℂ ↦ (2 * Real.pi * Complex.I) *
        Complex.wedgeIntegral (τ₀ : ℂ) z (f ∘ UpperHalfPlane.ofComplex) := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.coe_im_pos] with z hz
  simp [normalizedPrimitiveAt, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

/-- The normalized primitive is holomorphic whenever its integrand is holomorphic. -/
theorem normalizedPrimitiveAt_mdifferentiable {τ₀ : ℍ} {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (normalizedPrimitiveAt τ₀ f) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have h := (UpperHalfPlane.mdifferentiable_iff.mp hf).hasDerivAt_wedgeIntegral_upperHalfPlane
    τ₀ hz
  have hc := h.const_mul (2 * Real.pi * Complex.I)
  have heq := normalizedPrimitiveAt_comp_ofComplex_eventuallyEq τ₀ ⟨z, hz⟩ f
  exact (hc.congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt

/-- One application of the native normalized derivative cancels one normalized primitive. -/
theorem normalizedDerivOfComplex_normalizedPrimitiveAt {τ₀ : ℍ} {f : ℍ → ℂ}
    (hf : MDiff f) :
    Derivative.normalizedDerivOfComplex (normalizedPrimitiveAt τ₀ f) = f := by
  funext τ
  have h := (UpperHalfPlane.mdifferentiable_iff.mp hf).hasDerivAt_wedgeIntegral_upperHalfPlane
    τ₀ τ.coe_im_pos
  have hc := h.const_mul (2 * Real.pi * Complex.I)
  have hc' := hc.congr_of_eventuallyEq
    (normalizedPrimitiveAt_comp_ofComplex_eventuallyEq τ₀ τ f)
  rw [Derivative.normalizedDerivOfComplex]
  rw [show deriv (normalizedPrimitiveAt τ₀ f ∘ UpperHalfPlane.ofComplex) (τ : ℂ) =
      (2 * Real.pi * Complex.I) * f τ by
    simpa [Function.comp_def] using hc'.deriv]
  field_simp

/-- The normalized iterated primitive obtained by repeatedly integrating from `τ₀`. -/
@[expose] def normalizedIteratedPrimitiveAt (τ₀ : ℍ) : ℕ → (ℍ → ℂ) → ℍ → ℂ
  | 0, f => f
  | n + 1, f => normalizedPrimitiveAt τ₀ (normalizedIteratedPrimitiveAt τ₀ n f)

@[simp]
theorem normalizedIteratedPrimitiveAt_zero (τ₀ : ℍ) (f : ℍ → ℂ) :
    normalizedIteratedPrimitiveAt τ₀ 0 f = f := rfl

@[simp]
theorem normalizedIteratedPrimitiveAt_succ (τ₀ : ℍ) (n : ℕ) (f : ℍ → ℂ) :
    normalizedIteratedPrimitiveAt τ₀ (n + 1) f =
      normalizedPrimitiveAt τ₀ (normalizedIteratedPrimitiveAt τ₀ n f) := rfl

@[simp]
theorem normalizedIteratedPrimitiveAt_succ_apply_self (τ₀ : ℍ) (n : ℕ) (f : ℍ → ℂ) :
    normalizedIteratedPrimitiveAt τ₀ (n + 1) f τ₀ = 0 := by
  simp

@[simp]
theorem normalizedIteratedPrimitiveAt_zero_function (τ₀ : ℍ) :
    ∀ n, normalizedIteratedPrimitiveAt τ₀ n (0 : ℍ → ℂ) = 0
  | 0 => rfl
  | n + 1 => by
      rw [normalizedIteratedPrimitiveAt_succ,
        normalizedIteratedPrimitiveAt_zero_function τ₀ n, normalizedPrimitiveAt_zero]

/-- Every stage of the concrete iterated primitive is holomorphic. -/
theorem normalizedIteratedPrimitiveAt_mdifferentiable {τ₀ : ℍ} {f : ℍ → ℂ}
    (hf : MDiff f) :
    ∀ n, MDiff (normalizedIteratedPrimitiveAt τ₀ n f)
  | 0 => hf
  | n + 1 => normalizedPrimitiveAt_mdifferentiable
      (normalizedIteratedPrimitiveAt_mdifferentiable hf n)

/-- Applying as many normalized derivatives as integrations recovers the original function. -/
theorem normalizedDerivOfComplex_iteratedPrimitiveAt {τ₀ : ℍ} {f : ℍ → ℂ}
    (hf : MDiff f) :
    ∀ n, (Derivative.normalizedDerivOfComplex^[n])
      (normalizedIteratedPrimitiveAt τ₀ n f) = f
  | 0 => rfl
  | n + 1 => by
      rw [normalizedIteratedPrimitiveAt_succ, Function.iterate_succ_apply]
      rw [normalizedDerivOfComplex_normalizedPrimitiveAt
        (normalizedIteratedPrimitiveAt_mdifferentiable hf n)]
      exact normalizedDerivOfComplex_iteratedPrimitiveAt hf n

/-- Holomorphy is preserved by every iterate of the native normalized derivative. -/
theorem iterate_normalizedDerivOfComplex_mdifferentiable {F : ℍ → ℂ} (hF : MDiff F) :
    ∀ n, MDiff ((Derivative.normalizedDerivOfComplex^[n]) F)
  | 0 => hF
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_normalizedDerivOfComplex_mdifferentiable
        (Derivative.normalizedDerivOfComplex_mdifferentiable hF) n

/-- Every iterate of the native normalized derivative respects subtraction. -/
theorem iterate_normalizedDerivOfComplex_sub {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G) :
    ∀ n, (Derivative.normalizedDerivOfComplex^[n]) (F - G) =
      (Derivative.normalizedDerivOfComplex^[n]) F -
        (Derivative.normalizedDerivOfComplex^[n]) G
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        Function.iterate_succ_apply,
        Derivative.normalizedDerivOfComplex_sub F G hF hG]
      exact iterate_normalizedDerivOfComplex_sub
        (Derivative.normalizedDerivOfComplex_mdifferentiable hF)
        (Derivative.normalizedDerivOfComplex_mdifferentiable hG) n

/-- The lower normalized derivatives give the zero jet at the base point. -/
theorem normalizedIteratedPrimitiveAt_jet_zero {τ₀ : ℍ} {f : ℍ → ℂ} (hf : MDiff f) :
    ∀ {n j}, j < n →
      (Derivative.normalizedDerivOfComplex^[j])
        (normalizedIteratedPrimitiveAt τ₀ n f) τ₀ = 0
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | _ + 1, 0, _ => normalizedIteratedPrimitiveAt_succ_apply_self _ _ _
  | n + 1, j + 1, h => by
      rw [normalizedIteratedPrimitiveAt_succ, Function.iterate_succ_apply]
      rw [normalizedDerivOfComplex_normalizedPrimitiveAt
        (normalizedIteratedPrimitiveAt_mdifferentiable hf n)]
      exact normalizedIteratedPrimitiveAt_jet_zero hf (Nat.succ_lt_succ_iff.mp h)

/-- The normalization conditions for an iterated primitive of `f` based at `τ₀`. -/
def IsNormalizedWeakEichlerPrimitive (order : ℕ) (τ₀ : ℍ) (f E : ℍ → ℂ) : Prop :=
  MDiff E ∧
    (Derivative.normalizedDerivOfComplex^[order]) E = f ∧
      ∀ j < order, (Derivative.normalizedDerivOfComplex^[j]) E τ₀ = 0

/-- The explicit iterated wedge integral satisfies all normalized primitive conditions. -/
theorem isNormalizedWeakEichlerPrimitive_normalizedIteratedPrimitiveAt
    {τ₀ : ℍ} {f : ℍ → ℂ} (hf : MDiff f) (order : ℕ) :
    IsNormalizedWeakEichlerPrimitive order τ₀ f
      (normalizedIteratedPrimitiveAt τ₀ order f) :=
  ⟨normalizedIteratedPrimitiveAt_mdifferentiable hf order,
    normalizedDerivOfComplex_iteratedPrimitiveAt hf order,
    fun _ hj ↦ normalizedIteratedPrimitiveAt_jet_zero hf hj⟩

/-- A weak form has a concrete normalized `(k - 1)`-fold finite-path primitive. -/
theorem IsWeakForm.isNormalizedWeakEichlerPrimitive
    {Γ : Subgroup SL(2, ℤ)} {k : ℕ} {f : ℍ → ℂ}
    (hf : IsWeakForm Γ (k : ℤ) f) (τ₀ : ℍ) :
    IsNormalizedWeakEichlerPrimitive (k - 1) τ₀ f
      (normalizedIteratedPrimitiveAt τ₀ (k - 1) f) :=
  isNormalizedWeakEichlerPrimitive_normalizedIteratedPrimitiveAt hf.mdifferentiable _

/-- Equal normalized derivatives and one common value determine a holomorphic function on `ℍ`. -/
theorem eq_of_normalizedDerivOfComplex_eq {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G)
    (hD : Derivative.normalizedDerivOfComplex F =
      Derivative.normalizedDerivOfComplex G) (τ₀ : ℍ) (hτ₀ : F τ₀ = G τ₀) :
    F = G := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hF hG
  have hderiv : upperHalfPlaneSet.EqOn (deriv (F ∘ UpperHalfPlane.ofComplex))
      (deriv (G ∘ UpperHalfPlane.ofComplex)) := by
    intro z hz
    have hzD := congrFun hD (UpperHalfPlane.ofComplex z)
    rw [Derivative.normalizedDerivOfComplex,
      Derivative.normalizedDerivOfComplex,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz] at hzD
    exact mul_left_cancel₀ (inv_ne_zero Complex.two_pi_I_ne_zero) hzD
  have heq := isOpen_upperHalfPlaneSet.eqOn_of_deriv_eq
    (convex_halfSpace_im_gt 0).isPreconnected hF hG hderiv τ₀.coe_im_pos
    (by simpa using hτ₀)
  funext τ
  simpa using heq τ.coe_im_pos

/-- A holomorphic function killed by one normalized derivative is constant. -/
theorem eq_const_of_normalizedDerivOfComplex_eq_zero {G : ℍ → ℂ} (hG : MDiff G)
    (hD : Derivative.normalizedDerivOfComplex G = 0) (τ₀ : ℍ) :
    G = fun _ ↦ G τ₀ := by
  apply eq_of_normalizedDerivOfComplex_eq hG mdifferentiable_const ?_ τ₀ rfl
  rw [hD]
  exact (Derivative.normalizedDerivOfComplex_const (G τ₀)).symm

/-- The normalized-derivative kernel on holomorphic functions consists of constants. -/
theorem normalizedDerivOfComplex_eq_zero_iff_eq_const
    {G : ℍ → ℂ} (hG : MDiff G) (τ₀ : ℍ) :
    Derivative.normalizedDerivOfComplex G = 0 ↔ G = fun _ ↦ G τ₀ := by
  refine ⟨fun hD ↦ eq_const_of_normalizedDerivOfComplex_eq_zero hG hD τ₀,
    fun hconst ↦ ?_⟩
  rw [hconst, Derivative.normalizedDerivOfComplex_const]

/-- The derivative and zero-jet conditions determine a normalized iterated primitive uniquely. -/
theorem IsNormalizedWeakEichlerPrimitive.unique {τ₀ : ℍ} {f E E' : ℍ → ℂ} :
    ∀ {order}, IsNormalizedWeakEichlerPrimitive order τ₀ f E →
      IsNormalizedWeakEichlerPrimitive order τ₀ f E' → E = E'
  | 0, hE, hE' => by
      simpa using hE.2.1.trans hE'.2.1.symm
  | order + 1, hE, hE' => by
      have hDE : IsNormalizedWeakEichlerPrimitive order τ₀ f
          (Derivative.normalizedDerivOfComplex E) := by
        refine ⟨Derivative.normalizedDerivOfComplex_mdifferentiable hE.1, ?_, ?_⟩
        · simpa [Function.iterate_succ_apply] using hE.2.1
        · intro j hj
          simpa [Function.iterate_succ_apply] using
            hE.2.2 (j + 1) (Nat.succ_lt_succ hj)
      have hDE' : IsNormalizedWeakEichlerPrimitive order τ₀ f
          (Derivative.normalizedDerivOfComplex E') := by
        refine ⟨Derivative.normalizedDerivOfComplex_mdifferentiable hE'.1, ?_, ?_⟩
        · simpa [Function.iterate_succ_apply] using hE'.2.1
        · intro j hj
          simpa [Function.iterate_succ_apply] using
            hE'.2.2 (j + 1) (Nat.succ_lt_succ hj)
      apply eq_of_normalizedDerivOfComplex_eq hE.1 hE'.1
        (IsNormalizedWeakEichlerPrimitive.unique hDE hDE') τ₀
      simpa using (hE.2.2 0 (Nat.zero_lt_succ order)).trans
        (hE'.2.2 0 (Nat.zero_lt_succ order)).symm

/-- The Taylor polynomial whose coefficients are the normalized derivatives at `τ₀`. -/
def normalizedTaylorPolynomial (order : ℕ) (τ₀ : ℍ) (F : ℍ → ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range order,
    Polynomial.C (((2 * Real.pi * Complex.I) ^ j / j.factorial) *
      (Derivative.normalizedDerivOfComplex^[j]) F τ₀) *
      (Polynomial.X - Polynomial.C (τ₀ : ℂ)) ^ j

@[simp]
theorem normalizedTaylorPolynomial_succ_eval_self (order : ℕ) (τ₀ : ℍ) (F : ℍ → ℂ) :
    (normalizedTaylorPolynomial (order + 1) τ₀ F).eval (τ₀ : ℂ) = F τ₀ := by
  rw [normalizedTaylorPolynomial]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, sub_self]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hj0
    simp [hj0]
  · simp

/-- The normalized Taylor polynomial has degree strictly below its truncation order. -/
theorem normalizedTaylorPolynomial_degree_lt (order : ℕ) (τ₀ : ℍ) (F : ℍ → ℂ) :
    (normalizedTaylorPolynomial order τ₀ F).degree < order := by
  cases order with
  | zero => simp [normalizedTaylorPolynomial]
  | succ order =>
      rw [normalizedTaylorPolynomial]
      refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff ?_).2 ?_)
      · simp
      · intro j hj
        have hj' : j < order + 1 := Finset.mem_range.mp hj
        calc
          (Polynomial.C (((2 * Real.pi * Complex.I) ^ j / j.factorial) *
              (Derivative.normalizedDerivOfComplex^[j]) F τ₀) *
              (Polynomial.X - Polynomial.C (τ₀ : ℂ)) ^ j).degree
              ≤ (0 : WithBot ℕ) + j := by
                refine (Polynomial.degree_mul_le _ _).trans (add_le_add Polynomial.degree_C_le ?_)
                simp
          _ = j := by simp
          _ < order + 1 := WithBot.coe_lt_coe.mpr hj'

private theorem eval_iterate_derivative_X_sub_C_pow (c : ℂ) (j l : ℕ) :
    ((Polynomial.derivative^[l]) ((Polynomial.X - Polynomial.C c) ^ j)).eval c =
      if j = l then j.factorial else 0 := by
  rw [Polynomial.iterate_derivative_X_sub_pow]
  by_cases hjl : j = l
  · subst l
    simp [Nat.descFactorial_self]
  · by_cases hlt : j < l
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
      simp [hjl]
    · have hlj : l < j := lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hjl)
      have hsub : j - l ≠ 0 := Nat.sub_ne_zero_iff_lt.mpr hlj
      simp [hjl, hsub]

/-- Being a polynomial of degree strictly below the number of normalized differentiations. -/
def IsPolynomialPeriod (order : ℕ) (P : ℍ → ℂ) : Prop :=
  ∃ p : ℂ[X], p.degree < order ∧ ∀ τ : ℍ, P τ = p.eval (τ : ℂ)

/-- Evaluation of a polynomial below the prescribed degree is a polynomial period. -/
theorem Polynomial.isPolynomialPeriod_eval {order : ℕ} (p : ℂ[X])
    (hp : p.degree < order) :
    IsPolynomialPeriod order (fun τ : ℍ ↦ p.eval (τ : ℂ)) :=
  ⟨p, hp, fun _ ↦ rfl⟩

/-- A polynomial-period function has a unique polynomial witness. -/
theorem IsPolynomialPeriod.existsUnique_polynomial {order : ℕ} {P : ℍ → ℂ}
    (hP : IsPolynomialPeriod order P) :
    ∃! p : ℂ[X], p.degree < order ∧ ∀ τ : ℍ, P τ = p.eval (τ : ℂ) := by
  obtain ⟨p, hpdeg, hp⟩ := hP
  refine ⟨p, ⟨hpdeg, hp⟩, fun q hq ↦ ?_⟩
  symm
  apply Polynomial.eq_of_infinite_eval_eq p q
  have hinj : Function.Injective (fun n : ℕ ↦ (n : ℂ) + Complex.I) := by
    intro m n hmn
    have hre := congrArg Complex.re hmn
    norm_num at hre
    exact_mod_cast hre
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro z ⟨n, rfl⟩
  let τ : ℍ := ⟨(n : ℂ) + Complex.I, by simp⟩
  exact (hp τ).symm.trans (hq.2 τ)

private theorem polynomialEval_comp_ofComplex_eventuallyEq (p : ℂ[X]) (τ : ℍ) :
    (fun z : ℍ ↦ p.eval (z : ℂ)) ∘ UpperHalfPlane.ofComplex =ᶠ[nhds (τ : ℂ)] p.eval := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.coe_im_pos] with z hz
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

/-- Polynomial evaluation on `ℍ` is holomorphic. -/
theorem Polynomial.mdifferentiable_eval_upperHalfPlane (p : ℂ[X]) :
    MDiff (fun τ : ℍ ↦ p.eval (τ : ℂ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  exact ((p.hasDerivAt z).congr_of_eventuallyEq
    (polynomialEval_comp_ofComplex_eventuallyEq p ⟨z, hz⟩)).differentiableAt.differentiableWithinAt

theorem IsPolynomialPeriod.mdifferentiable {order : ℕ} {P : ℍ → ℂ}
    (hP : IsPolynomialPeriod order P) : MDiff P := by
  obtain ⟨p, _, hp⟩ := hP
  simpa only [show P = (fun τ : ℍ ↦ p.eval (τ : ℂ)) from funext hp] using
    Polynomial.mdifferentiable_eval_upperHalfPlane p

/-- A polynomial period remains one after increasing the degree bound. -/
theorem IsPolynomialPeriod.mono {m n : ℕ} {P : ℍ → ℂ}
    (hP : IsPolynomialPeriod m P) (hmn : m ≤ n) : IsPolynomialPeriod n P := by
  obtain ⟨p, hpdeg, hp⟩ := hP
  exact ⟨p, hpdeg.trans_le (WithBot.coe_le_coe.mpr hmn), hp⟩

/-- Polynomial periods of the same order are closed under addition. -/
theorem IsPolynomialPeriod.add {order : ℕ} {P Q : ℍ → ℂ}
    (hP : IsPolynomialPeriod order P) (hQ : IsPolynomialPeriod order Q) :
    IsPolynomialPeriod order (P + Q) := by
  obtain ⟨p, hpdeg, hp⟩ := hP
  obtain ⟨q, hqdeg, hq⟩ := hQ
  refine ⟨p + q, (Polynomial.degree_add_le p q).trans_lt (max_lt hpdeg hqdeg), fun τ ↦ ?_⟩
  simp only [Pi.add_apply, Polynomial.eval_add, hp, hq]

/-- Polynomial periods of the same order are closed under subtraction. -/
theorem IsPolynomialPeriod.sub {order : ℕ} {P Q : ℍ → ℂ}
    (hP : IsPolynomialPeriod order P) (hQ : IsPolynomialPeriod order Q) :
    IsPolynomialPeriod order (P - Q) := by
  obtain ⟨p, hpdeg, hp⟩ := hP
  obtain ⟨q, hqdeg, hq⟩ := hQ
  refine ⟨p - q, (Polynomial.degree_sub_le p q).trans_lt (max_lt hpdeg hqdeg), fun τ ↦ ?_⟩
  simp only [Pi.sub_apply, Polynomial.eval_sub, hp, hq]

/-- A function on `ℍ` given by a polynomial and having a nonzero integral period is constant. -/
theorem eq_const_of_polynomial_eval_of_periodic_comp_ofComplex
    {P : ℍ → ℂ} (p : ℂ[X]) (hp : ∀ τ : ℍ, P τ = p.eval (τ : ℂ))
    {w : ℕ} (hw : 0 < w)
    (hper : Function.Periodic (P ∘ UpperHalfPlane.ofComplex) w) :
    P = fun _ ↦ P ⟨Complex.I, by simp⟩ := by
  have hinj : Function.Injective
      (fun n : ℕ ↦ (((n * w : ℕ) : ℂ) + Complex.I)) := by
    intro m n hmn
    have hre := congrArg Complex.re hmn
    norm_num at hre
    exact hre.resolve_right (Nat.ne_of_gt hw)
  have heval (n : ℕ) :
      p.eval (((n * w : ℕ) : ℂ) + Complex.I) = p.eval Complex.I := by
    have hn := (hper.add_const Complex.I).nat_mul_eq n
    calc
      p.eval (((n * w : ℕ) : ℂ) + Complex.I) =
          P (UpperHalfPlane.ofComplex (((n * w : ℕ) : ℂ) + Complex.I)) := by
        rw [hp]
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp)]
      _ = P (UpperHalfPlane.ofComplex Complex.I) := by
        simpa [Function.comp_def] using hn
      _ = p.eval Complex.I := by
        rw [hp]
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp)]
  have hpconst : p = Polynomial.C (p.eval Complex.I) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    simpa using heval n
  funext τ
  rw [hp τ, hpconst]
  simpa using (hp ⟨Complex.I, by simp⟩).symm

/-- A polynomial function which is eventually periodic on a high half-plane is constant. -/
theorem exists_const_of_polynomial_eval_of_eventually_vadd_eq
    {P : ℍ → ℂ} (p : ℂ[X]) (hp : ∀ τ : ℍ, P τ = p.eval (τ : ℂ))
    {w : ℕ} (hw : 0 < w) (hper : ∀ᶠ τ : ℍ in atImInfty, P ((w : ℝ) +ᵥ τ) = P τ) :
    ∃ c : ℂ, P = fun _ ↦ c := by
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hper
  let B : ℝ := max A 0
  let z₀ : ℂ := ⟨0, B + 1⟩
  let τn : ℕ → ℍ := fun n ↦ ⟨((n * w : ℕ) : ℂ) + z₀, by
    simp only [z₀, Complex.add_im, Complex.natCast_im, zero_add]
    linarith [le_max_right A 0]⟩
  have hAim (n : ℕ) : A ≤ (τn n).im := by
    change A ≤ (((n * w : ℕ) : ℂ) + z₀).im
    simp only [z₀, Complex.add_im, Complex.natCast_im, zero_add]
    linarith [le_max_left A 0]
  have hvadd (n : ℕ) : τn (n + 1) = (w : ℝ) +ᵥ τn n := by
    apply UpperHalfPlane.ext
    simp only [τn, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_vadd]
    push_cast
    ring
  have hPn (n : ℕ) : P (τn n) = P (τn 0) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hvadd, hA (τn n) (hAim n), ih]
  have hinj : Function.Injective (fun n : ℕ ↦ (τn n : ℂ)) := by
    intro m n hmn
    have hre := congrArg Complex.re hmn
    simp only [τn, z₀, Complex.add_re, Complex.natCast_re, add_zero] at hre
    exact Nat.eq_of_mul_eq_mul_right hw (by exact_mod_cast hre)
  let c : ℂ := p.eval (τn 0 : ℂ)
  have hpconst : p = Polynomial.C c := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    change p.eval (τn n : ℂ) = (Polynomial.C c).eval (τn n : ℂ)
    rw [Polynomial.eval_C]
    exact (hp (τn n)).symm.trans ((hPn n).trans (hp (τn 0)))
  have hevalconst (z : ℂ) : p.eval z = c := by rw [hpconst, Polynomial.eval_C]
  exact ⟨c, funext fun τ ↦ (hp τ).trans (hevalconst τ)⟩

/-- The native normalized derivative of polynomial evaluation is the formal derivative scaled by
`(2πi)⁻¹`. -/
theorem normalizedDerivOfComplex_polynomialEval (p : ℂ[X]) :
    Derivative.normalizedDerivOfComplex (fun τ : ℍ ↦ p.eval (τ : ℂ)) =
      fun τ : ℍ ↦ (2 * Real.pi * Complex.I)⁻¹ * p.derivative.eval (τ : ℂ) := by
  funext τ
  rw [Derivative.normalizedDerivOfComplex]
  rw [((p.hasDerivAt (τ : ℂ)).congr_of_eventuallyEq
    (polynomialEval_comp_ofComplex_eventuallyEq p τ)).deriv]

/-- Formal polynomial differentiation with the same normalization as the native operator `D`. -/
def normalizedPolynomialDerivative (p : ℂ[X]) : ℂ[X] :=
  Polynomial.C (2 * Real.pi * Complex.I)⁻¹ * p.derivative

theorem iterate_normalizedPolynomialDerivative (p : ℂ[X]) :
    ∀ n, (normalizedPolynomialDerivative^[n]) p =
      Polynomial.C ((2 * Real.pi * Complex.I)⁻¹ ^ n) *
        (Polynomial.derivative^[n]) p
  | 0 => by simp
  | n + 1 => by
      rw [Function.iterate_succ_apply', iterate_normalizedPolynomialDerivative p n,
        normalizedPolynomialDerivative, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Function.iterate_succ_apply', ← mul_assoc, ← Polynomial.C_mul]
      congr 1
      rw [pow_succ]
      ring

theorem iterate_normalizedPolynomialDerivative_eq_zero_of_degree_lt {p : ℂ[X]} {n : ℕ}
    (hp : p.degree < n) : (normalizedPolynomialDerivative^[n]) p = 0 := by
  rw [iterate_normalizedPolynomialDerivative,
    Polynomial.iterate_derivative_eq_zero_of_degree_lt hp, mul_zero]

/-- The formal normalized derivatives of the Taylor polynomial reproduce its prescribed lower
jets at the base point. -/
theorem normalizedTaylorPolynomial_jet {order j : ℕ} (hj : j < order)
    (τ₀ : ℍ) (F : ℍ → ℂ) :
    ((normalizedPolynomialDerivative^[j]) (normalizedTaylorPolynomial order τ₀ F)).eval (τ₀ : ℂ) =
      (Derivative.normalizedDerivOfComplex^[j]) F τ₀ := by
  rw [iterate_normalizedPolynomialDerivative, normalizedTaylorPolynomial,
    Polynomial.iterate_derivative_sum]
  simp_rw [Polynomial.iterate_derivative_C_mul]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    eval_iterate_derivative_X_sub_C_pow]
  rw [Finset.sum_eq_single j]
  · simp only [if_pos]
    calc
      _ = (2 * Real.pi * Complex.I)⁻¹ ^ j *
          (2 * Real.pi * Complex.I) ^ j *
          (Derivative.normalizedDerivOfComplex^[j]) F τ₀ := by
            field_simp [Nat.factorial_ne_zero, Complex.two_pi_I_ne_zero]
      _ = _ := by
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero j Complex.two_pi_I_ne_zero), one_mul]
  · intro l hl hlj
    simp [hlj]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr hj)).elim

theorem normalizedDerivOfComplex_polynomialEval_eq (p : ℂ[X]) :
    Derivative.normalizedDerivOfComplex (fun τ : ℍ ↦ p.eval (τ : ℂ)) =
      fun τ : ℍ ↦ (normalizedPolynomialDerivative p).eval (τ : ℂ) := by
  rw [normalizedDerivOfComplex_polynomialEval]
  funext τ
  simp [normalizedPolynomialDerivative]

/-- Iterating native normalized differentiation on a polynomial agrees with iterating the formal
normalized polynomial derivative. -/
theorem iterate_normalizedDerivOfComplex_polynomialEval (p : ℂ[X]) :
    ∀ n, (Derivative.normalizedDerivOfComplex^[n]) (fun τ : ℍ ↦ p.eval (τ : ℂ)) =
      fun τ : ℍ ↦ ((normalizedPolynomialDerivative^[n]) p).eval (τ : ℂ)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        normalizedDerivOfComplex_polynomialEval_eq]
      exact iterate_normalizedDerivOfComplex_polynomialEval (normalizedPolynomialDerivative p) n

/-- Every polynomial of degree below `order` is killed by `order` normalized derivatives. -/
theorem IsPolynomialPeriod.iterate_normalizedDerivOfComplex_eq_zero
    {order : ℕ} {P : ℍ → ℂ} (hP : IsPolynomialPeriod order P) :
    (Derivative.normalizedDerivOfComplex^[order]) P = 0 := by
  obtain ⟨p, hpdeg, hp⟩ := hP
  have hfun : P = fun τ : ℍ ↦ p.eval (τ : ℂ) := funext hp
  rw [hfun, iterate_normalizedDerivOfComplex_polynomialEval,
    iterate_normalizedPolynomialDerivative_eq_zero_of_degree_lt hpdeg]
  ext τ
  simp

/-- On a holomorphic function on `ℍ`, vanishing of the `order`-th normalized derivative is
equivalent to being a polynomial of degree strictly below `order`.  The reverse implication uses
the concrete normalized Taylor polynomial and uniqueness of normalized iterated primitives. -/
theorem isPolynomialPeriod_iff_iterate_normalizedDerivOfComplex_eq_zero
    {order : ℕ} {P : ℍ → ℂ} (hP : MDiff P) (τ₀ : ℍ) :
    IsPolynomialPeriod order P ↔
      (Derivative.normalizedDerivOfComplex^[order]) P = 0 := by
  refine ⟨IsPolynomialPeriod.iterate_normalizedDerivOfComplex_eq_zero, fun hD ↦ ?_⟩
  let p := normalizedTaylorPolynomial order τ₀ P
  let pfun : ℍ → ℂ := fun τ ↦ p.eval (τ : ℂ)
  let Q : ℍ → ℂ := P - pfun
  have hpfun : MDiff pfun := Polynomial.mdifferentiable_eval_upperHalfPlane p
  have hQ : MDiff Q := hP.sub hpfun
  have hQD : (Derivative.normalizedDerivOfComplex^[order]) Q = 0 := by
    dsimp only [Q]
    rw [iterate_normalizedDerivOfComplex_sub hP hpfun order, hD]
    dsimp only [pfun]
    rw [iterate_normalizedDerivOfComplex_polynomialEval,
      iterate_normalizedPolynomialDerivative_eq_zero_of_degree_lt
        (normalizedTaylorPolynomial_degree_lt order τ₀ P)]
    funext τ
    simp
  have hQjet : ∀ j < order,
      (Derivative.normalizedDerivOfComplex^[j]) Q τ₀ = 0 := by
    intro j hj
    dsimp only [Q]
    rw [iterate_normalizedDerivOfComplex_sub hP hpfun j]
    simp only [Pi.sub_apply]
    dsimp only [pfun]
    rw [iterate_normalizedDerivOfComplex_polynomialEval]
    exact sub_eq_zero.mpr (normalizedTaylorPolynomial_jet hj τ₀ P).symm
  have hQnorm : IsNormalizedWeakEichlerPrimitive order τ₀ 0 Q := ⟨hQ, hQD, hQjet⟩
  have hzeroNorm : IsNormalizedWeakEichlerPrimitive order τ₀ 0 (0 : ℍ → ℂ) := by
    simpa using isNormalizedWeakEichlerPrimitive_normalizedIteratedPrimitiveAt
      (τ₀ := τ₀) (f := (0 : ℍ → ℂ)) mdifferentiable_const order
  have hQzero : Q = 0 := IsNormalizedWeakEichlerPrimitive.unique hQnorm hzeroNorm
  refine ⟨p, normalizedTaylorPolynomial_degree_lt order τ₀ P, fun τ ↦ ?_⟩
  have h := congrFun hQzero τ
  change P τ - p.eval (τ : ℂ) = 0 at h
  exact sub_eq_zero.mp h

/-- The connection factor occurring in the derivative of the slash action. -/
def slashConnection (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * (γ 1 0 / UpperHalfPlane.denom γ τ)

theorem slashConnection_mdifferentiable (γ : SL(2, ℤ)) : MDiff (slashConnection γ) := by
  exact (mdifferentiable_const.div (mdifferentiable_denom γ) (denom_ne_zero γ)).const_smul
    (2 * Real.pi * Complex.I)⁻¹

/-- The normalized derivative of the slash connection is minus its square. -/
theorem normalizedDerivOfComplex_slashConnection (γ : SL(2, ℤ)) :
    Derivative.normalizedDerivOfComplex (slashConnection γ) = -(slashConnection γ) ^ 2 := by
  funext τ
  have hcomp : slashConnection γ ∘ UpperHalfPlane.ofComplex =ᶠ[nhds (τ : ℂ)]
      fun z ↦ (2 * Real.pi * Complex.I)⁻¹ * (γ 1 0 : ℂ) *
        UpperHalfPlane.denom γ z ^ (-1 : ℤ) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.coe_im_pos] with z hz
    simp [slashConnection, UpperHalfPlane.ofComplex_apply_of_im_pos hz, div_eq_mul_inv,
      mul_assoc]
  simp only [Derivative.normalizedDerivOfComplex,
    ((((hasDerivAt_denom_zpow γ (-1) τ).const_mul
      ((2 * Real.pi * Complex.I)⁻¹ * (γ 1 0 : ℂ)))).congr_of_eventuallyEq hcomp).deriv]
  simp only [Pi.neg_apply, Pi.pow_apply, slashConnection]
  push_cast [show ((γ : GL (Fin 2) ℝ) 1 0 : ℝ) = (γ 1 0 : ℝ) by norm_cast]
  field_simp [slashConnection]

/-- The native one-step slash derivative written using the connection factor. -/
theorem normalizedDerivOfComplex_SL_slash_eq_connection {weight : ℤ} {F : ℍ → ℂ}
    (hF : MDiff F) (γ : SL(2, ℤ)) :
    Derivative.normalizedDerivOfComplex (F ∣[weight] γ) =
      (Derivative.normalizedDerivOfComplex F ∣[weight + 2] γ) -
        (weight : ℂ) • (slashConnection γ * (F ∣[weight] γ)) := by
  rw [Derivative.normalizedDerivOfComplex_SL_slash hF]
  ext τ
  simp [slashConnection, mul_assoc]

/-- Differentiating a connection power times a slash term gives the two adjacent terms in the
Bol recurrence. -/
theorem normalizedDerivOfComplex_connection_pow_mul_SL_slash
    {F : ℍ → ℂ} (hF : MDiff F) (γ : SL(2, ℤ)) (weight : ℤ) (m : ℕ) :
    Derivative.normalizedDerivOfComplex
        ((slashConnection γ) ^ m * (F ∣[weight] γ)) =
      fun τ : ℍ ↦
        (slashConnection γ τ) ^ m *
            (Derivative.normalizedDerivOfComplex F ∣[weight + 2] γ) τ -
          ((m : ℂ) + (weight : ℂ)) * (slashConnection γ τ) ^ (m + 1) *
            (F ∣[weight] γ) τ := by
  change Derivative.normalizedDerivOfComplex
      ((slashConnection γ) ^ m * (F ∣[weight] (γ : GL (Fin 2) ℝ))) = _
  rw [Derivative.normalizedDerivOfComplex_mul _ _
      ((slashConnection_mdifferentiable γ).pow m) (hF.slash weight γ),
    Derivative.normalizedDerivOfComplex_pow _ _ (slashConnection_mdifferentiable γ),
    normalizedDerivOfComplex_slashConnection]
  have hslash := normalizedDerivOfComplex_SL_slash_eq_connection (weight := weight) hF γ
  change Derivative.normalizedDerivOfComplex (F ∣[weight] (γ : GL (Fin 2) ℝ)) = _ at hslash
  rw [hslash]
  have hslash_coe : F ∣[weight] (γ : GL (Fin 2) ℝ) = F ∣[weight] γ := rfl
  rw [hslash_coe]
  cases m with
  | zero =>
      ext τ
      simp
      ring
  | succ m =>
      ext τ
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply,
        Pi.natCast_apply, Pi.neg_apply, smul_eq_mul, Nat.succ_sub_one, pow_succ]
      ring

/-- The coefficient of the term containing the `j`-th derivative after differentiating a
weight-`weight` slash term `n` times.  The remaining factor is the `(n-j)`-th power of the slash
connection. -/
private def bolCoefficient (weight : ℤ) (n j : ℕ) : ℂ :=
  (n.choose j : ℂ) * (-1 : ℂ) ^ (n - j) *
    ∏ t ∈ Finset.range (n - j), ((weight + (j : ℤ) + (t : ℤ) : ℤ) : ℂ)

@[simp]
private theorem bolCoefficient_self (weight : ℤ) (n : ℕ) :
    bolCoefficient weight n n = 1 := by
  simp [bolCoefficient]

private theorem bolCoefficient_succ_zero (weight : ℤ) (n : ℕ) :
    bolCoefficient weight (n + 1) 0 =
      -((weight + (n : ℤ) : ℤ) : ℂ) * bolCoefficient weight n 0 := by
  simp [bolCoefficient, Finset.prod_range_succ, pow_succ]
  ring

private theorem bolCoefficient_succ_succ (weight : ℤ) {n j : ℕ} (hj : j < n) :
    bolCoefficient weight (n + 1) (j + 1) =
      bolCoefficient weight n j -
        ((weight + (n : ℤ) + (j : ℤ) + 1 : ℤ) : ℂ) *
          bolCoefficient weight n (j + 1) := by
  have hsub : n - j = n - (j + 1) + 1 := by omega
  have hpow : (-1 : ℂ) ^ (n - j) = -(-1 : ℂ) ^ (n - (j + 1)) := by
    rw [hsub, pow_succ]; ring
  have hchooseNat := Nat.choose_succ_right_eq n j
  have hchoose :
      ((n.choose (j + 1) : ℕ) : ℂ) * (j + 1 : ℕ) =
        (n.choose j : ℕ) * (n - j : ℕ) := by exact_mod_cast hchooseNat
  have hprodFirst :
      (∏ t ∈ Finset.range (n - j), ((weight + (j : ℤ) + (t : ℤ) : ℤ) : ℂ)) =
        ((weight + (j : ℤ) : ℤ) : ℂ) * ∏ t ∈ Finset.range (n - (j + 1)),
          ((weight + ((j : ℤ) + 1) + (t : ℤ) : ℤ) : ℂ) := by
    calc
      _ = ((weight + (j : ℤ) : ℤ) : ℂ) *
          ∏ t ∈ Finset.range (n - (j + 1)),
            ((weight + (j : ℤ) + ((t + 1 : ℕ) : ℤ) : ℤ) : ℂ) := by
        rw [hsub, Finset.prod_range_succ']
        ring
      _ = _ := by
        congr 1
        apply Finset.prod_congr rfl
        intro t _; push_cast; ring
  have hprodLast :
      (∏ t ∈ Finset.range (n - j), ((weight + ((j : ℤ) + 1) + (t : ℤ) : ℤ) : ℂ)) =
        (∏ t ∈ Finset.range (n - (j + 1)),
          ((weight + ((j : ℤ) + 1) + (t : ℤ) : ℤ) : ℂ)) * ((weight + (n : ℤ) : ℤ) : ℂ) := by
    have hjle : j + 1 ≤ n := Nat.succ_le_iff.mpr hj
    have hnadd : j + 1 + (n - (j + 1)) = n := Nat.add_sub_of_le hjle
    have hnaddC : (j : ℂ) + 1 + (n - (j + 1) : ℕ) = (n : ℂ) := by exact_mod_cast hnadd
    calc
      _ = (∏ t ∈ Finset.range (n - (j + 1)),
          ((weight + ((j : ℤ) + 1) + (t : ℤ) : ℤ) : ℂ)) *
            ((weight + ((j : ℤ) + 1) + ((n - (j + 1) : ℕ) : ℤ) : ℤ) : ℂ) := by
        rw [hsub, Finset.prod_range_succ]
      _ = _ := by congr 1; push_cast; linear_combination hnaddC
  simp only [bolCoefficient, Nat.add_sub_add_right, Nat.choose_succ_succ,
    Nat.cast_add, add_mul]
  norm_num only [Nat.cast_one] at hprodFirst hprodLast ⊢
  rw [hprodFirst, hprodLast, hpow]
  push_cast
  have hjle : j ≤ n := Nat.le_of_lt hj
  rw [Nat.cast_sub hjle] at hchoose
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.succ_eq_add_one] at hchoose ⊢
  ring_nf at hchoose ⊢
  linear_combination
    ((∏ x ∈ Finset.range (n - (1 + j)),
      (1 + (j : ℂ) + (weight : ℂ) + (x : ℂ))) *
        (-1 : ℂ) ^ (n - (1 + j))) * hchoose

/-- Pascal's recurrence reorganizes the two adjacent terms produced by one more normalized
derivative. -/
private theorem bolCoefficient_sum_succ (weight : ℤ) (n : ℕ) (A : ℕ → ℂ) :
    (∑ j ∈ Finset.range (n + 1),
      (bolCoefficient weight n j * A (j + 1) -
        ((weight + (n : ℤ) + (j : ℤ) : ℤ) : ℂ) *
          bolCoefficient weight n j * A j)) =
      ∑ j ∈ Finset.range (n + 2), bolCoefficient weight (n + 1) j * A j := by
  have hP :
      (∑ j ∈ Finset.range (n + 1), bolCoefficient weight n j * A (j + 1)) =
        (∑ j ∈ Finset.range n, bolCoefficient weight n j * A (j + 1)) +
          bolCoefficient weight n n * A (n + 1) := by rw [Finset.sum_range_succ]
  have hN :
      (∑ j ∈ Finset.range (n + 1),
        ((weight + (n : ℤ) + (j : ℤ) : ℤ) : ℂ) *
          bolCoefficient weight n j * A j) =
        ((weight + (n : ℤ) : ℤ) : ℂ) * bolCoefficient weight n 0 * A 0 +
          ∑ j ∈ Finset.range n,
            ((weight + (n : ℤ) + ((j + 1 : ℕ) : ℤ) : ℤ) : ℂ) *
              bolCoefficient weight n (j + 1) * A (j + 1) := by
    rw [Finset.sum_range_succ']; norm_num; abel
  have hR :
      (∑ j ∈ Finset.range (n + 2), bolCoefficient weight (n + 1) j * A j) =
        bolCoefficient weight (n + 1) 0 * A 0 +
          (∑ j ∈ Finset.range n,
            bolCoefficient weight (n + 1) (j + 1) * A (j + 1)) +
          bolCoefficient weight (n + 1) (n + 1) * A (n + 1) := by
    rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ',
      Finset.sum_range_succ]
    abel
  have hmiddle :
      (∑ j ∈ Finset.range n,
        bolCoefficient weight (n + 1) (j + 1) * A (j + 1)) =
      ∑ j ∈ Finset.range n,
        (bolCoefficient weight n j -
          ((weight + (n : ℤ) + (j : ℤ) + 1 : ℤ) : ℂ) *
            bolCoefficient weight n (j + 1)) * A (j + 1) := by
    apply Finset.sum_congr rfl
    intro j hj; rw [bolCoefficient_succ_succ weight (Finset.mem_range.mp hj)]
  have hmiddleSplit :
      (∑ j ∈ Finset.range n,
        (bolCoefficient weight n j -
          ((weight + (n : ℤ) + (j : ℤ) + 1 : ℤ) : ℂ) *
            bolCoefficient weight n (j + 1)) * A (j + 1)) =
        (∑ j ∈ Finset.range n, bolCoefficient weight n j * A (j + 1)) -
          ∑ j ∈ Finset.range n,
            ((weight + (n : ℤ) + (j : ℤ) + 1 : ℤ) : ℂ) *
              bolCoefficient weight n (j + 1) * A (j + 1) := by
    simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]
  rw [Finset.sum_sub_distrib, hP, hN, hR, hmiddle, hmiddleSplit,
    bolCoefficient_succ_zero, bolCoefficient_self, bolCoefficient_self]
  push_cast
  ring

private def bolTerm (weight : ℤ) (n j : ℕ) (F : ℍ → ℂ) (γ : SL(2, ℤ)) : ℍ → ℂ :=
  bolCoefficient weight n j •
    ((slashConnection γ) ^ (n - j) *
      ((Derivative.normalizedDerivOfComplex^[j]) F ∣[weight + 2 * (j : ℤ)] γ))

private theorem bolTerm_mdifferentiable {F : ℍ → ℂ} (hF : MDiff F)
    (weight : ℤ) (n j : ℕ) (γ : SL(2, ℤ)) :
    MDiff (bolTerm weight n j F γ) := by
  exact (((slashConnection_mdifferentiable γ).pow (n - j)).mul
    ((iterate_normalizedDerivOfComplex_mdifferentiable hF j).slash
      (weight + 2 * (j : ℤ)) γ)).const_smul (bolCoefficient weight n j)

private theorem normalizedDerivOfComplex_bolTerm {F : ℍ → ℂ} (hF : MDiff F)
    (weight : ℤ) {n j : ℕ} (hj : j ≤ n) (γ : SL(2, ℤ)) :
    Derivative.normalizedDerivOfComplex (bolTerm weight n j F γ) = fun τ : ℍ ↦
      bolCoefficient weight n j *
        ((slashConnection γ τ) ^ (n - j) *
            ((Derivative.normalizedDerivOfComplex^[j + 1]) F ∣[
              weight + 2 * ((j + 1 : ℕ) : ℤ)] γ) τ -
          ((weight + (n : ℤ) + (j : ℤ) : ℤ) : ℂ) *
            (slashConnection γ τ) ^ ((n + 1) - j) *
              ((Derivative.normalizedDerivOfComplex^[j]) F ∣[weight + 2 * (j : ℤ)] γ) τ) := by
  rw [bolTerm]
  change Derivative.normalizedDerivOfComplex
      (bolCoefficient weight n j •
        ((slashConnection γ) ^ (n - j) *
          ((Derivative.normalizedDerivOfComplex^[j]) F ∣[weight + 2 * (j : ℤ)]
            (γ : GL (Fin 2) ℝ)))) = _
  rw [Derivative.normalizedDerivOfComplex_smul _ _
    (((slashConnection_mdifferentiable γ).pow (n - j)).mul
      ((iterate_normalizedDerivOfComplex_mdifferentiable hF j).slash
        (weight + 2 * (j : ℤ)) γ))]
  have hconn := normalizedDerivOfComplex_connection_pow_mul_SL_slash
    (iterate_normalizedDerivOfComplex_mdifferentiable hF j) γ
      (weight + 2 * (j : ℤ)) (n - j)
  change Derivative.normalizedDerivOfComplex
      ((slashConnection γ) ^ (n - j) *
        ((Derivative.normalizedDerivOfComplex^[j]) F ∣[weight + 2 * (j : ℤ)]
          (γ : GL (Fin 2) ℝ))) = _ at hconn
  rw [hconn]
  ext τ
  simp only [Pi.smul_apply, smul_eq_mul, Function.iterate_succ_apply]
  have hiter :
      Derivative.normalizedDerivOfComplex
          ((Derivative.normalizedDerivOfComplex^[j]) F) =
        (Derivative.normalizedDerivOfComplex^[j])
          (Derivative.normalizedDerivOfComplex F) := by
    exact (Function.iterate_succ_apply' Derivative.normalizedDerivOfComplex j F).symm.trans
      (Function.iterate_succ_apply Derivative.normalizedDerivOfComplex j F)
  rw [hiter]
  have hsub : n - j + 1 = n + 1 - j := by omega
  rw [hsub]
  push_cast
  rw [Nat.cast_sub hj]
  ring

/-- The normalized complex derivative commutes with a finite sum of holomorphic functions on the
upper half-plane. -/
theorem normalizedDerivOfComplex_finset_sum {ι : Type*}
    (s : Finset ι) (F : ι → ℍ → ℂ) (hF : ∀ i ∈ s, MDiff (F i)) :
    Derivative.normalizedDerivOfComplex (∑ i ∈ s, F i) =
      ∑ i ∈ s, Derivative.normalizedDerivOfComplex (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      change Derivative.normalizedDerivOfComplex (fun _ : ℍ ↦ (0 : ℂ)) = 0
      exact Derivative.normalizedDerivOfComplex_const 0
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Derivative.normalizedDerivOfComplex_add _ _ (hF a (Finset.mem_insert_self a s))
          (MDifferentiable.sum
            fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]

private theorem iterate_normalizedDerivOfComplex_SL_slash_eq_sum {F : ℍ → ℂ} (hF : MDiff F)
    (weight : ℤ) (γ : SL(2, ℤ)) : ∀ n,
    (Derivative.normalizedDerivOfComplex^[n]) (F ∣[weight] γ) =
      ∑ j ∈ Finset.range (n + 1), bolTerm weight n j F γ
  | 0 => by
      simp [bolTerm, bolCoefficient]
  | n + 1 => by
      rw [Function.iterate_succ_apply',
        iterate_normalizedDerivOfComplex_SL_slash_eq_sum hF weight γ n]
      rw [normalizedDerivOfComplex_finset_sum _ _ fun j hj ↦
        bolTerm_mdifferentiable hF weight n j γ]
      funext τ
      simp only [Finset.sum_apply]
      calc
        (∑ j ∈ Finset.range (n + 1),
            Derivative.normalizedDerivOfComplex (bolTerm weight n j F γ) τ) =
            ∑ j ∈ Finset.range (n + 1),
              (bolCoefficient weight n j *
                ((slashConnection γ τ) ^ (n - j) *
                    ((Derivative.normalizedDerivOfComplex^[j + 1]) F ∣[
                      weight + 2 * ((j + 1 : ℕ) : ℤ)] γ) τ -
                  ((weight + (n : ℤ) + (j : ℤ) : ℤ) : ℂ) *
                    (slashConnection γ τ) ^ ((n + 1) - j) *
                      ((Derivative.normalizedDerivOfComplex^[j]) F ∣[
                        weight + 2 * (j : ℤ)] γ) τ)) := by
              apply Finset.sum_congr rfl
              intro j hj
              rw [normalizedDerivOfComplex_bolTerm hF weight
                (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) γ]
        _ = ∑ j ∈ Finset.range (n + 2), bolTerm weight (n + 1) j F γ τ := by
              let A : ℕ → ℂ := fun j ↦
                (slashConnection γ τ) ^ ((n + 1) - j) *
                  ((Derivative.normalizedDerivOfComplex^[j]) F ∣[weight + 2 * (j : ℤ)] γ) τ
              calc
                _ = ∑ j ∈ Finset.range (n + 1),
                    (bolCoefficient weight n j * A (j + 1) -
                      ((weight + (n : ℤ) + (j : ℤ) : ℤ) : ℂ) *
                        bolCoefficient weight n j * A j) := by
                      apply Finset.sum_congr rfl
                      intro j hj
                      have hsub : n - j = n + 1 - (j + 1) := by
                        have := Finset.mem_range.mp hj
                        omega
                      simp only [A]
                      rw [hsub]
                      push_cast
                      ring
                _ = ∑ j ∈ Finset.range (n + 2),
                    bolCoefficient weight (n + 1) j * A j :=
                      bolCoefficient_sum_succ weight n A
                _ = _ := by
                      simp only [A, bolTerm, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply,
                        smul_eq_mul]

/-- At the Bol weight `1-r`, every lower-derivative coefficient vanishes: its consecutive-factor
product contains the factor indexed by `r-j-1`, which is zero. -/
private theorem bolCoefficient_one_sub_eq_zero {r j : ℕ} (hj : j < r) :
    bolCoefficient (1 - (r : ℤ)) r j = 0 := by
  have hmem : r - j - 1 ∈ Finset.range (r - j) := Finset.mem_range.mpr (by omega)
  have hnat : j + (r - j - 1) + 1 = r := by omega
  have hfactor :
      (((1 - (r : ℤ)) + (j : ℤ) + ((r - j - 1 : ℕ) : ℤ) : ℤ) : ℂ) = 0 := by
    push_cast
    have hcast : (j : ℂ) + (r - j - 1 : ℕ) + 1 = (r : ℂ) := by
      exact_mod_cast hnat
    linear_combination hcast
  rw [bolCoefficient, Finset.prod_eq_zero hmem hfactor, mul_zero]

/-- **Bol covariance for the native normalized derivative.**  After `r` normalized derivatives,
the slash action of weight `1-r` becomes the slash action of weight `1+r`. -/
theorem iterate_normalizedDerivOfComplex_SL_slash_bol {F : ℍ → ℂ} (hF : MDiff F)
    (r : ℕ) (γ : SL(2, ℤ)) :
    (Derivative.normalizedDerivOfComplex^[r]) (F ∣[1 - (r : ℤ)] γ) =
      (Derivative.normalizedDerivOfComplex^[r]) F ∣[1 + (r : ℤ)] γ := by
  rw [iterate_normalizedDerivOfComplex_SL_slash_eq_sum hF]
  rw [Finset.sum_eq_single r]
  · have hweight : (1 - (r : ℤ)) + 2 * (r : ℤ) = 1 + (r : ℤ) := by ring
    simp only [bolTerm, bolCoefficient_self, one_smul, Nat.sub_self, pow_zero, one_mul]
    rw [hweight]
  · intro j hj hne
    have hjlt : j < r := by
      have hjle : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact lt_of_le_of_ne hjle hne
    rw [bolTerm, bolCoefficient_one_sub_eq_zero hjlt, zero_smul]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self r))).elim

end TauCeti
