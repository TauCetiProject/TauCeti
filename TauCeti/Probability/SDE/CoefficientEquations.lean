/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The coefficient equations for a function of the driver and its bracket

Let `X` be a continuous local martingale with bracket `[X]`, and let `b : ℝ → ℝ`. For a `C²`
function `h`, Itô's formula for `Z = h(X, [X])` reads

`dZ = ∂ₓh dX + (∂ₐh + ½ ∂ₓ²h) d[X]`,

so matching coefficients with `dZ = dX + b(Z) d[X]` gives the equations `∂ₓh = 1` and
`∂ₐh + ½ ∂ₓ²h = b ∘ h` (`TauCeti.Probability.SatisfiesCoefficientEquationsAt`). They have a
solution near a point only if `b` is constant near the value of `h` there.

For a `C²` function `h`, the equations are sufficient for `Z = h(X, [X])` to solve the stochastic
equation. If they have no solution, this calculation fails, but a particular driver may still have
such a representation: for constant `X`, the constant `Z` is one for every drift.

The predicate itself is stated with `deriv` and assumes no regularity of `h`, so the results below
that exclude solutions hold for arbitrary functions.

The equation `dY = f(Y) dX + f(Y) d[X]` leads to an equation `dZ = dX + b(Z) d[X]`: if
`g' = f ∘ g` and `Y = g(Z)`, then `Z` has the drift `b = 1 - ½ f' ∘ g`.

## Main results

* `TauCeti.Probability.SatisfiesCoefficientEquationsAt.eventually_drift_eq`: if `h` satisfies the
  equations near `p`, then `b` is constant near `h p`.
* `TauCeti.Probability.exists_eventually_satisfiesCoefficientEquationsAt_iff`: near `p` there is a
  solution of the equations with value `z` at `p` if and only if `b` is constant near `z`.

## References

* A. H. Dooley, *Pure Mathematics IV — Outline notes on Stochastic Differential Equations*,
  MATH5695, University of New South Wales, 1995–1998, with modifications by B. R. F. Jefferies,
  2000–2001, for the equation `dY = f(Y) dX + f(Y) d[X]` and its transformation by a chart
  (pp. 264–265).
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter IV, §3, for Itô's formula.
-/

public section

open Filter Metric Set
open scoped Topology

namespace TauCeti.Probability

variable {b : ℝ → ℝ} {h : ℝ × ℝ → ℝ} {p q : ℝ × ℝ}

/-- The coefficient equations `∂ₓh = 1` and `∂ₐh + ½ ∂ₓ²h = b(h)` at the point `q` for a function
`h (x, a)`. For a `C²` function `h` they are obtained from Itô's formula for `Z = h(X, [X])` by
comparison with `dZ = dX + b(Z) d[X]`.

The partial derivatives are expressed with `deriv`, which is `0` where the derivative does not
exist. In particular, differentiability of `h` in `a` is not required. The link to the stochastic
equation needs `h` to be `C²`. -/
def SatisfiesCoefficientEquationsAt (b : ℝ → ℝ) (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Prop :=
  deriv (fun x ↦ h (x, q.2)) q.1 = 1 ∧
    deriv (fun a ↦ h (q.1, a)) q.2 + deriv (deriv fun x ↦ h (x, q.2)) q.1 / 2 = b (h q)

/-- The two coefficient equations. -/
theorem satisfiesCoefficientEquationsAt_iff : SatisfiesCoefficientEquationsAt b h q ↔
    deriv (fun x ↦ h (x, q.2)) q.1 = 1 ∧
      deriv (fun a ↦ h (q.1, a)) q.2 + deriv (deriv fun x ↦ h (x, q.2)) q.1 / 2 = b (h q) :=
  Iff.rfl

/-- The affine function `z + (x - x₀) + β (a - a₀)` satisfies the coefficient equations wherever the
drift at its value is `β`. -/
theorem satisfiesCoefficientEquationsAt_affine {z β : ℝ}
    (hb : b (z + (q.1 - p.1) + β * (q.2 - p.2)) = β) :
    SatisfiesCoefficientEquationsAt b (fun r ↦ z + (r.1 - p.1) + β * (r.2 - p.2)) q := by
  have h1 : deriv (fun x ↦ z + (x - p.1) + β * (q.2 - p.2)) = fun _ ↦ 1 := by
    ext x
    simp
  have h2 : deriv (fun a ↦ z + (q.1 - p.1) + β * (a - p.2)) q.2 = β := by
    simp
  simp only [satisfiesCoefficientEquationsAt_iff, h1, h2, hb, deriv_const, zero_div, add_zero,
    and_self]

/-- **The coefficient equations force a locally constant drift.** If `h` satisfies the coefficient
equations near `p`, then `b` is constant near `h p`. No regularity of `h` or `b` is assumed. -/
theorem SatisfiesCoefficientEquationsAt.eventually_drift_eq
    (hh : ∀ᶠ q in 𝓝 p, SatisfiesCoefficientEquationsAt b h q) :
    ∀ᶠ z in 𝓝 (h p), b z = b (h p) := by
  obtain ⟨x₀, a₀⟩ := p
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hh
  have hbox {x a : ℝ} (hx : x ∈ ball x₀ ε) (ha : a ∈ ball a₀ ε) :
      SatisfiesCoefficientEquationsAt b h (x, a) :=
    hball _ (by rw [← ball_prod_same]; exact ⟨hx, ha⟩)
  have hx₀ : x₀ ∈ ball x₀ ε := mem_ball_self hε
  have ha₀ : a₀ ∈ ball a₀ ε := mem_ball_self hε
  -- By the first equation `h (x, a) - x` does not depend on `x`.
  have haff {x a : ℝ} (hx : x ∈ ball x₀ ε) (ha : a ∈ ball a₀ ε) :
      h (x, a) = h (x₀, a) + (x - x₀) := by
    have h1 {y : ℝ} (hy : y ∈ ball x₀ ε) : deriv (fun x ↦ h (x, a)) y = 1 := (hbox hy ha).1
    exact isOpen_ball.eqOn_of_deriv_eq (f := fun x ↦ h (x, a)) (g := fun x ↦ h (x₀, a) + (x - x₀))
      (convex_ball x₀ ε).isPreconnected (fun y hy ↦ (differentiableAt_of_deriv_ne_zero
        ((h1 hy).trans_ne one_ne_zero)).differentiableWithinAt) (by fun_prop)
      (fun y hy ↦ by simp [h1 hy]) hx₀ (by simp) hx
  -- Hence neither does the left side of the second equation.
  have hconst {x : ℝ} (hx : x ∈ ball x₀ ε) : b (h (x, a₀)) = b (h (x₀, a₀)) := by
    have h2 {y : ℝ} (hy : y ∈ ball x₀ ε) : deriv (deriv fun x ↦ h (x, a₀)) y = 0 := by
      have : deriv (fun x ↦ h (x, a₀)) =ᶠ[𝓝 y] fun _ ↦ 1 :=
        eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ (hbox hz ha₀).1
      rw [this.deriv_eq, deriv_const]
    have h1 : deriv (fun a ↦ h (x, a)) a₀ = deriv (fun a ↦ h (x₀, a)) a₀ := by
      have : (fun a ↦ h (x, a)) =ᶠ[𝓝 a₀] fun a ↦ h (x₀, a) + (x - x₀) :=
        eventually_of_mem (isOpen_ball.mem_nhds ha₀) fun a ha ↦ haff hx ha
      rw [this.deriv_eq, deriv_add_const]
    rw [← (hbox hx ha₀).2, ← (hbox hx₀ ha₀).2, h1, h2 hx, h2 hx₀]
  -- The values `h (x, a₀)` fill a neighbourhood of `h (x₀, a₀)`.
  filter_upwards [ball_mem_nhds _ hε] with z hz
  have hx : x₀ + (z - h (x₀, a₀)) ∈ ball x₀ ε := by simpa [Real.dist_eq] using hz
  simpa [haff hx ha₀] using hconst hx

/-- **Solvability of the coefficient equations.** Near `p` there is a function with value `z` at `p`
that satisfies the coefficient equations if and only if the drift `b` is constant near `z`. -/
theorem exists_eventually_satisfiesCoefficientEquationsAt_iff {z : ℝ} :
    (∃ h : ℝ × ℝ → ℝ, h p = z ∧ ∀ᶠ q in 𝓝 p, SatisfiesCoefficientEquationsAt b h q) ↔
      ∀ᶠ y in 𝓝 z, b y = b z := by
  constructor
  · rintro ⟨h, rfl, hh⟩
    exact SatisfiesCoefficientEquationsAt.eventually_drift_eq hh
  · intro hb
    refine ⟨fun r ↦ z + (r.1 - p.1) + b z * (r.2 - p.2), by simp, ?_⟩
    have hc : Tendsto (fun r : ℝ × ℝ ↦ z + (r.1 - p.1) + b z * (r.2 - p.2)) (𝓝 p) (𝓝 z) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact (hc.eventually hb).mono fun q hq ↦ satisfiesCoefficientEquationsAt_affine hq

end TauCeti.Probability
