/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.EulerDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import Mathlib.Tactic.Module
/-!
# Derivatives and composition of the Euler operator

First-order composition and iterated Euler formulas use `TauCeti.eulerDeriv`.
The second-order formulas express the square rule and the composition chain rule.
-/
public noncomputable section

open Filter
open scoped Topology
namespace TauCeti

section EulerOperator
/-! ### The Euler operator `z d/dz` -/


/-- The derivative of the Euler operator on a normed-space-valued function. -/
theorem deriv_eulerDeriv {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {x : 𝕜}
    (hf : DifferentiableAt 𝕜 (deriv f) x) :
    deriv (eulerDeriv f) x = deriv f x + x • deriv (deriv f) x := by
  simpa only [eulerDeriv_def, Pi.smul_apply, one_smul, add_comm] using
    ((hasDerivAt_id' x).fun_smul hf.hasDerivAt).deriv
/-- The second-order Euler chain rule for a normed-space-valued map and a scalar inner map. -/
theorem eulerDeriv_eulerDeriv_of_comp_eventuallyEq {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F A : 𝕜 → E} {X : 𝕜 → 𝕜} {x : 𝕜}
    (hX : ContDiffAt 𝕜 2 X x) (hF : ContDiffAt 𝕜 2 F (X x))
    (hcomp : Filter.EventuallyEq (nhds x) (F ∘ X) A) :
    eulerDeriv (eulerDeriv A) x =
      (eulerDeriv X x) ^ 2 • deriv (deriv F) (X x) +
        eulerDeriv (eulerDeriv X) x • deriv F (X x) := by
  have hA : ContDiffAt 𝕜 2 A x := (hF.comp x hX).congr_of_eventuallyEq hcomp.symm
  have hsecond := iteratedDeriv_scomp_two hF hX
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hsecond
  rw [eulerDeriv_apply, deriv_eulerDeriv hA.differentiableAt_deriv_two,
    ← hcomp.deriv_eq, ← hcomp.deriv.deriv_eq, hsecond,
    ((hF.differentiableAt two_ne_zero).hasDerivAt.scomp x
      (hX.differentiableAt two_ne_zero).hasDerivAt).deriv]
  simp only [eulerDeriv_apply, deriv_eulerDeriv hX.differentiableAt_deriv_two, smul_eq_mul]
  module
/-- **The iterated Euler operator of a square.** Writing `θ = z d/dz`, for `f` twice
continuously differentiable at `x`, `θ²(f ²) = 2 (θ f) ² + 2 f θ² f` at `x`. -/
theorem eulerDeriv_eulerDeriv_fun_sq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} {x : 𝕜} (hf : ContDiffAt 𝕜 2 f x) :
    eulerDeriv (eulerDeriv fun w ↦ f w ^ 2) x =
      2 * (eulerDeriv f x) ^ 2 + 2 * f x * eulerDeriv (eulerDeriv f) x := by
  have h := eulerDeriv_eulerDeriv_of_comp_eventuallyEq
    (F := fun w : 𝕜 ↦ w * w) (X := f) (A := fun w ↦ f w ^ 2) hf
    ((contDiffAt_id : ContDiffAt 𝕜 2 id (f x)).mul contDiffAt_id)
    (Filter.Eventually.of_forall fun w ↦ by simp [Function.comp_apply, pow_two])
  simp only [smul_eq_mul] at h
  have hd : deriv (fun w : 𝕜 ↦ w * w) = fun w ↦ 2 * w := by
    funext w
    simpa only [one_mul, mul_one, two_mul] using
      ((hasDerivAt_id' w).fun_mul (hasDerivAt_id' w)).deriv
  rw [hd] at h
  have hd2 : deriv (fun w : 𝕜 ↦ 2 * w) (f x) = 2 := by
    simpa only [mul_one] using ((hasDerivAt_id' (f x)).const_mul 2).deriv
  rw [hd2] at h
  exact h.trans (by ring)

/-- The first-order Euler chain rule for a normed-space-valued map. -/
theorem eulerDeriv_of_comp_eventuallyEq {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F A : 𝕜 → E} {X : 𝕜 → 𝕜} {x : 𝕜}
    (hX : DifferentiableAt 𝕜 X x) (hF : DifferentiableAt 𝕜 F (X x))
    (hcomp : F ∘ X =ᶠ[𝓝 x] A) :
    eulerDeriv A x = eulerDeriv X x • deriv F (X x) := by
  rw [eulerDeriv_apply, ← hcomp.deriv_eq, (hF.hasDerivAt.scomp x hX.hasDerivAt).deriv]
  simp only [eulerDeriv_apply, smul_eq_mul, smul_smul]
end EulerOperator
end TauCeti

namespace TauCeti

/-- Away from zero, differentiability of the Euler derivative implies differentiability
of the derivative itself. -/
theorem differentiableAt_deriv_of_eulerDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {G : 𝕜 → 𝕜} {q : 𝕜} (hq : q ≠ 0)
    (ht : DifferentiableAt 𝕜 (eulerDeriv G) q) : DifferentiableAt 𝕜 (deriv G) q := by
  apply (ht.div differentiableAt_id hq).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hq] with z hz
  simp [eulerDeriv_def, smul_eq_mul, hz]

end TauCeti
