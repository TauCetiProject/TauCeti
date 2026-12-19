/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# Euler differentiation

The Euler derivative sends a function `f` to `q ↦ q • deriv f q`. Its scalar action formulation
also applies to vector valued functions. The characteristic rules preserve the operator in
normal forms and allow local identities to pass through Euler differentiation.

## Provenance

This construction generalizes the original formalization in
[PR #58967](https://github.com/TauCetiProject/TauCeti/pull/58967), specifically its
`TauCeti/Analysis/ODE/Complex/EulerOperator.lean` and
`TauCeti/Combinatorics/Enumerative/Stirling.lean` modules. The Euler operator and Stirling expansion
are extracted here into reusable calculus and combinatorics APIs.

-/

public noncomputable section

namespace TauCeti

section Definition

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Euler differentiation, with scalar multiplication in the target. -/
def eulerDeriv (f : 𝕜 → F) : 𝕜 → F := fun q => q • deriv f q

/-- The function defining Euler differentiation. -/
theorem eulerDeriv_def (f : 𝕜 → F) : eulerDeriv f = fun q => q • deriv f q := (rfl)

/-- Evaluation of Euler differentiation. -/
theorem eulerDeriv_apply (f : 𝕜 → F) (q : 𝕜) :
    eulerDeriv f q = q • deriv f q := (rfl)

/-- Every Euler derivative vanishes at the origin. -/
@[simp] theorem eulerDeriv_apply_zero (f : 𝕜 → F) : eulerDeriv f 0 = 0 := by
  simp [eulerDeriv]

end Definition

section Normed

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Euler differentiation of zero vanishes. -/
@[simp] theorem eulerDeriv_zero : eulerDeriv (0 : 𝕜 → F) = 0 := by
  funext q
  simp [eulerDeriv]

/-- Euler differentiation of a constant vanishes. -/
@[simp] theorem eulerDeriv_const (c : F) : eulerDeriv (fun _ : 𝕜 => c) = 0 := by
  funext q
  simp [eulerDeriv]

/-- Negation commutes with Euler differentiation. -/
@[simp] theorem eulerDeriv_neg (f : 𝕜 → F) : eulerDeriv (-f) = -eulerDeriv f := by
  funext q
  simp [eulerDeriv]

/-- Euler differentiation is additive at differentiable points. -/
theorem eulerDeriv_add {f g : 𝕜 → F} {q : 𝕜}
    (hf : DifferentiableAt 𝕜 f q) (hg : DifferentiableAt 𝕜 g q) :
    eulerDeriv (f + g) q = eulerDeriv f q + eulerDeriv g q := by
  simp only [eulerDeriv_apply, deriv_add hf hg, smul_add]

/-- Euler differentiation respects subtraction at differentiable points. -/
theorem eulerDeriv_sub {f g : 𝕜 → F} {q : 𝕜}
    (hf : DifferentiableAt 𝕜 f q) (hg : DifferentiableAt 𝕜 g q) :
    eulerDeriv (f - g) q = eulerDeriv f q - eulerDeriv g q := by
  simp only [eulerDeriv_apply, deriv_sub hf hg, smul_sub]

/-- Constant scalar multiplication commutes with Euler differentiation. -/
@[simp] theorem eulerDeriv_const_smul (c : 𝕜) (f : 𝕜 → F) :
    eulerDeriv (c • f) = c • eulerDeriv f := by
  funext q
  simp only [eulerDeriv, Pi.smul_apply, deriv_const_smul_field]
  exact smul_comm q c (deriv f q)

/-- Euler differentiation of the coordinate function returns that coordinate. -/
@[simp] theorem eulerDeriv_id : eulerDeriv (id : 𝕜 → 𝕜) = id := by
  funext q
  simp [eulerDeriv, smul_eq_mul]

/-- Monomials are eigenfunctions of Euler differentiation. -/
@[simp] theorem eulerDeriv_pow (n : ℕ) (q : 𝕜) :
    eulerDeriv (fun z : 𝕜 => z ^ n) q = (n : 𝕜) * q ^ n := by
  rw [eulerDeriv_apply, (hasDerivAt_pow n q).deriv, smul_eq_mul]
  cases n <;> simp [pow_succ]
  ring

end Normed

end TauCeti

/-- Euler differentiation preserves analyticity for complete normed targets. -/
@[fun_prop] theorem AnalyticAt.eulerDeriv {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {f : 𝕜 → F} {q : 𝕜} (hf : AnalyticAt 𝕜 f q) :
    AnalyticAt 𝕜 (TauCeti.eulerDeriv f) q :=
  analyticAt_id.smul hf.deriv

/-- Every Euler iterate remains analytic at an analytic point. -/
@[fun_prop] theorem AnalyticAt.eulerDeriv_iterate {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {f : 𝕜 → F} {q : 𝕜} (hf : AnalyticAt 𝕜 f q) (j : ℕ) :
    AnalyticAt 𝕜 ((TauCeti.eulerDeriv^[j]) f) q := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.eulerDeriv

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Euler differentiation obeys the Leibniz rule for functions into a normed algebra. -/
theorem eulerDeriv_mul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    {f g : 𝕜 → 𝔸} {q : 𝕜}
    (hf : DifferentiableAt 𝕜 f q) (hg : DifferentiableAt 𝕜 g q) :
    eulerDeriv (f * g) q = eulerDeriv f q * g q + f q * eulerDeriv g q := by
  rw [eulerDeriv_apply, deriv_mul hf hg]
  simp only [eulerDeriv_apply, smul_add, smul_mul_assoc, mul_smul_comm]

/-- Every monomial is an eigenfunction of every Euler iterate, including order zero. -/
@[simp] theorem eulerDeriv_iterate_pow (n j : ℕ) (q : 𝕜) :
    (TauCeti.eulerDeriv^[j]) (fun z : 𝕜 ↦ z ^ n) q = (n : 𝕜) ^ j * q ^ n := by
  induction j generalizing q with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      have he : (TauCeti.eulerDeriv^[j]) (fun z : 𝕜 ↦ z ^ n) =
          (n : 𝕜) ^ j • (fun z : 𝕜 ↦ z ^ n) := by
        funext z
        exact ih z
      rw [he, TauCeti.eulerDeriv_const_smul]
      simp only [Pi.smul_apply, smul_eq_mul, TauCeti.eulerDeriv_pow, pow_succ]
      ring

end TauCeti


section Germ

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Euler differentiation preserves a germ identity. -/
theorem Filter.EventuallyEq.eulerDeriv {f g : 𝕜 → F} {q : 𝕜}
    (h : f =ᶠ[nhds q] g) : TauCeti.eulerDeriv f =ᶠ[nhds q] TauCeti.eulerDeriv g := by
  have hd : fderiv 𝕜 f =ᶠ[nhds q] fderiv 𝕜 g := h.fderiv
  filter_upwards [hd] with z hz
  simpa only [TauCeti.eulerDeriv_apply, deriv] using
    congrArg (fun L : 𝕜 →L[𝕜] F => z • L 1) hz

/-- A germ identity determines the Euler derivative at its center. -/
theorem Filter.EventuallyEq.eulerDeriv_eq {f g : 𝕜 → F} {q : 𝕜}
    (h : f =ᶠ[nhds q] g) : TauCeti.eulerDeriv f q = TauCeti.eulerDeriv g q :=
  h.eulerDeriv.eq_of_nhds

/-- All Euler iterates preserve a germ identity. -/
theorem Filter.EventuallyEq.eulerDeriv_iterate {f g : 𝕜 → F} {q : 𝕜}
    (h : f =ᶠ[nhds q] g) (n : ℕ) :
    (TauCeti.eulerDeriv^[n]) f =ᶠ[nhds q] (TauCeti.eulerDeriv^[n]) g := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
      simpa only [Function.iterate_succ_apply'] using ih.eulerDeriv

/-- A germ identity determines every Euler iterate at its center. -/
theorem Filter.EventuallyEq.eulerDeriv_iterate_eq {f g : 𝕜 → F} {q : 𝕜}
    (h : f =ᶠ[nhds q] g) (n : ℕ) :
    (TauCeti.eulerDeriv^[n]) f q = (TauCeti.eulerDeriv^[n]) g q :=
  (h.eulerDeriv_iterate n).eq_of_nhds

end Germ

namespace TauCeti

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Euler differentiation commutes with finite sums at differentiable points. -/
theorem eulerDeriv_fun_sum {ι : Type*} (s : Finset ι) (f : ι → 𝕜 → F) {q : 𝕜}
    (hf : ∀ i ∈ s, DifferentiableAt 𝕜 (f i) q) :
    eulerDeriv (fun z => ∑ i ∈ s, f i z) q = ∑ i ∈ s, eulerDeriv (f i) q := by
  simp only [eulerDeriv_apply]
  rw [deriv_fun_sum hf]
  exact Finset.smul_sum

end TauCeti
