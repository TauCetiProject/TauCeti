/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.EulerDeriv.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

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

private theorem differentiableAt_deriv_of_contDiffAt_two {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {f : 𝕜 → 𝕜} {x : 𝕜} (hf : ContDiffAt 𝕜 2 f x) :
    DifferentiableAt 𝕜 (deriv f) x := by
  have hf' : ContDiffAt 𝕜 ((1 : ℕ) + 1) f x := by
    convert hf using 1
    norm_num
  obtain ⟨f', ⟨u, hu, hfu⟩, hcf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hf'
  have hc : ContDiffAt 𝕜 1 (fun y ↦ f' y 1) x := by fun_prop
  have hev : Filter.EventuallyEq (nhds x) (deriv f) (fun y ↦ f' y 1) := by
    filter_upwards [hu] with y hy
    exact (hfu y hy).hasDerivAt.deriv
  exact (hc.differentiableAt one_ne_zero).congr_of_eventuallyEq hev

/-- **The derivative of the Euler operator**: the derivative of `z f′(z)` is
`f′ + z f′′`. -/
theorem deriv_eulerDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f : 𝕜 → 𝕜} {x : 𝕜}
    (hf : DifferentiableAt 𝕜 (deriv f) x) :
    deriv (eulerDeriv f) x = deriv f x + x * deriv (deriv f) x := by
  simpa only [eulerDeriv_def, smul_eq_mul, one_mul] using
    ((hasDerivAt_id' x).fun_mul hf.hasDerivAt).deriv

/-- **The Euler operator under composition**, second order: writing `θ = z d/dz`, if
`F ∘ X = A` near `x`, with `X` twice continuously differentiable at `x` and `F` twice
continuously differentiable at `X x`, then
`θ² A = F′′(X) (θ X) ² + F′(X) θ² X` at `x`. -/
theorem eulerDeriv_eulerDeriv_of_comp_eventuallyEq {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {F X A : 𝕜 → 𝕜} {x : 𝕜}
    (hX : ContDiffAt 𝕜 2 X x) (hF : ContDiffAt 𝕜 2 F (X x))
    (hcomp : Filter.EventuallyEq (nhds x) (F ∘ X) A) :
    eulerDeriv (eulerDeriv A) x =
      deriv (deriv F) (X x) * (eulerDeriv X x) ^ 2 +
        deriv F (X x) * eulerDeriv (eulerDeriv X) x := by
  simp only [eulerDeriv_def, smul_eq_mul]
  have deriv_raw {g : 𝕜 → 𝕜} (hg : DifferentiableAt 𝕜 (deriv g) x) :
      deriv (fun z ↦ z * deriv g z) x = deriv g x + x * deriv (deriv g) x := by
    simpa only [eulerDeriv_def, smul_eq_mul] using deriv_eulerDeriv hg
  have hA : ContDiffAt 𝕜 2 A x := (hF.comp x hX).congr_of_eventuallyEq hcomp.symm
  have hsecond := iteratedDeriv_comp_two hF hX
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hsecond
  rw [deriv_raw (differentiableAt_deriv_of_contDiffAt_two hA),
    deriv_raw (differentiableAt_deriv_of_contDiffAt_two hX),
    ← hcomp.deriv_eq, ← hcomp.deriv.deriv_eq, hsecond,
    deriv_comp x (hF.differentiableAt two_ne_zero) (hX.differentiableAt two_ne_zero)]
  ring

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
  have hd : deriv (fun w : 𝕜 ↦ w * w) = fun w ↦ 2 * w := by
    funext w
    simpa only [one_mul, mul_one, two_mul] using
      ((hasDerivAt_id' w).fun_mul (hasDerivAt_id' w)).deriv
  rw [hd] at h
  have hd2 : deriv (fun w : 𝕜 ↦ 2 * w) (f x) = 2 := by
    simpa only [mul_one] using ((hasDerivAt_id' (f x)).const_mul 2).deriv
  rw [hd2] at h
  exact h

/-- **The Euler operator under composition**, first order: if `F ∘ X = A` near `x`, with `X`
and `F` differentiable at the relevant points, then `x A′(x) = F′(X x) · x X′(x)`. -/
theorem eulerDeriv_of_comp_eventuallyEq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F X A : 𝕜 → 𝕜} {x : 𝕜} (hX : DifferentiableAt 𝕜 X x)
    (hF : DifferentiableAt 𝕜 F (X x)) (hcomp : F ∘ X =ᶠ[𝓝 x] A) :
    eulerDeriv A x = deriv F (X x) * eulerDeriv X x := by
  simp only [eulerDeriv_def, smul_eq_mul]
  rw [← hcomp.deriv_eq, (hF.hasDerivAt.comp x hX.hasDerivAt).deriv]
  ring


end EulerOperator

end TauCeti
