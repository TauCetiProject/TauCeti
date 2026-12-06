/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Smooth simple roots of a family of polynomials

Let `F x` be polynomials over a normed field `𝕜` whose coefficients are `Cⁿ` functions of a
parameter `x` in a Banach space over `𝕂 = ℝ` or `ℂ`, with `𝕜` a normed `𝕂`-algebra; the case of
interest is `𝕂 = ℝ`, `𝕜 = ℂ`, for polynomials with real-differentiable but not holomorphic
coefficients. Near a simple root `z₀` of `F x₀`, by the implicit function theorem applied to
`(x, z) ↦ F x (z)`, the roots of the nearby `F x` form the graph of a `Cⁿ` function of `x`. A
continuous function `r` picking a root of `F x` for every `x` near `x₀` is that function, hence
`Cⁿ` at `x₀`, when `r x₀` is a simple root. This is the smooth counterpart of
`TauCeti.Polynomial.analyticAt_of_eventually_isRoot`, which needs analytic coefficients.

## Main results

* `TauCeti.Polynomial.contDiffAt_eval_of_contDiffAt_coeff`: `(x, z) ↦ F x (z)` is `Cⁿ`.
* `TauCeti.Polynomial.exists_contDiffAt_isRoot_iff`: near a simple root, the roots of the nearby
  members form the graph of a `Cⁿ` function.
* `TauCeti.Polynomial.contDiffAt_of_eventually_isRoot`: a continuous simple root is `Cⁿ`.
-/

public section

open Filter Polynomial Topology

namespace TauCeti.Polynomial

variable {𝕂 : Type*} [RCLike 𝕂] {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕂 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] {F : E → 𝕜[X]} {x₀ : E} {d : ℕ}
  {n : WithTop ℕ∞}

/-- A family of polynomials whose coefficients are `Cⁿ` at `x₀`, and whose degree stays at most
`d` near `x₀`, is `Cⁿ` at `(x₀, z₀)` as a function of the parameter and the argument jointly. -/
theorem contDiffAt_eval_of_contDiffAt_coeff
    (hF : ∀ i ≤ d, ContDiffAt 𝕂 n (fun x ↦ (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ d) (z₀ : 𝕜) :
    ContDiffAt 𝕂 n (fun v : E × 𝕜 ↦ (F v.1).eval v.2) (x₀, z₀) := by
  have hsum : ContDiffAt 𝕂 n
      (fun v : E × 𝕜 ↦ ∑ i ∈ Finset.range (d + 1), (F v.1).coeff i * v.2 ^ i) (x₀, z₀) :=
    ContDiffAt.sum fun i hi ↦
      ((hF i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).comp (x₀, z₀) contDiffAt_fst).mul
        (contDiffAt_snd.pow i)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.tendsto.eventually hdeg] with v hv
  exact eval_eq_sum_range' (Nat.lt_succ_of_le hv) v.2

/-- **Implicit `Cⁿ` roots of a family of polynomials.** Let `F` be a family of polynomials over `𝕜`
with coefficients `Cⁿ` at `x₀` over `𝕂`, `n ≠ 0`, and degree at most `d` near `x₀`, and let `z₀` be
a simple root of `F x₀`. Then near `(x₀, z₀)` the pairs `(x, z)` with `z` a root of `F x` form the
graph of a function `v`, `Cⁿ` at `x₀` with `v x₀ = z₀`. -/
theorem exists_contDiffAt_isRoot_iff [CompleteSpace 𝕜] [CompleteSpace E] (hn : n ≠ 0)
    (hF : ∀ i ≤ d, ContDiffAt 𝕂 n (fun x ↦ (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ d) {z₀ : 𝕜} (hz₀ : (F x₀).IsRoot z₀)
    (hsimple : (derivative (F x₀)).eval z₀ ≠ 0) :
    ∃ v : E → 𝕜, v x₀ = z₀ ∧ ContDiffAt 𝕂 n v x₀ ∧
      ∀ᶠ p in 𝓝 (x₀, z₀), (F p.1).IsRoot p.2 ↔ v p.1 = p.2 := by
  set G : E × 𝕜 → 𝕜 := fun v ↦ (F v.1).eval v.2
  have hGc : ContDiffAt 𝕂 n G (x₀, z₀) := contDiffAt_eval_of_contDiffAt_coeff hF hdeg z₀
  -- The partial derivative in the argument is multiplication by `(F x₀)'(z₀) ≠ 0`.
  have hpartial : fderiv 𝕂 G (x₀, z₀) ∘L ContinuousLinearMap.inr 𝕂 E 𝕜 =
      ((ContinuousLinearEquiv.smulLeft (R₁ := 𝕂) (M₁ := 𝕜) (Units.mk0 _ hsimple) : 𝕜 ≃L[𝕂] 𝕜) :
        𝕜 →L[𝕂] 𝕜) := by
    have h₁ : HasFDerivAt (fun z ↦ G (x₀, z))
        (fderiv 𝕂 G (x₀, z₀) ∘L ContinuousLinearMap.inr 𝕂 E 𝕜) z₀ :=
      (hGc.differentiableAt hn).hasFDerivAt.comp z₀ (hasFDerivAt_prodMk_right x₀ z₀)
    have h₂ : HasFDerivAt (fun z ↦ G (x₀, z))
        ((ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜)
          ((derivative (F x₀)).eval z₀)).restrictScalars 𝕂) z₀ :=
      ((F x₀).hasDerivAt z₀).hasFDerivAt.restrictScalars 𝕂
    rw [h₁.unique h₂]
    ext w
    simp [mul_comm]
  have hinv : (fderiv 𝕂 G (x₀, z₀) ∘L ContinuousLinearMap.inr 𝕂 E 𝕜).IsInvertible :=
    hpartial ▸ ContinuousLinearMap.isInvertible_equiv
  refine ⟨hGc.implicitFunction hn hinv, hGc.implicitFunction_apply_self hn hinv,
    hGc.contDiffAt_implicitFunction hn hinv, ?_⟩
  filter_upwards [hGc.eventually_apply_eq_iff_implicitFunction hn hinv] with p hp
  rw [IsRoot.def, ← hp, show G (x₀, z₀) = 0 from hz₀]

/-- **A continuous simple root of a `Cⁿ` family of polynomials is `Cⁿ`.** Let `F` be a family of
polynomials over `𝕜` with coefficients `Cⁿ` at `x₀` over `𝕂`, `n ≠ 0`, and degree at most `d` near
`x₀`. If `r` is continuous at `x₀`, `r x` is a root of `F x` for all `x` near `x₀`, and `r x₀` is
a simple root of `F x₀`, then `r` is `Cⁿ` at `x₀`. -/
theorem contDiffAt_of_eventually_isRoot [CompleteSpace 𝕜] [CompleteSpace E] (hn : n ≠ 0)
    (hF : ∀ i ≤ d, ContDiffAt 𝕂 n (fun x ↦ (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ d) {r : E → 𝕜} (hr : ContinuousAt r x₀)
    (hroot : ∀ᶠ x in 𝓝 x₀, (F x).IsRoot (r x))
    (hsimple : (derivative (F x₀)).eval (r x₀) ≠ 0) : ContDiffAt 𝕂 n r x₀ := by
  obtain ⟨v, -, hv, hgraph⟩ :=
    exists_contDiffAt_isRoot_iff hn hF hdeg hroot.self_of_nhds hsimple
  -- Near `x₀`, the root `r x` is the value of the implicit function.
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [(tendsto_id.prodMk_nhds hr).eventually hgraph, hroot] with x hx hxr
  exact (hx.1 hxr).symm

end TauCeti.Polynomial
