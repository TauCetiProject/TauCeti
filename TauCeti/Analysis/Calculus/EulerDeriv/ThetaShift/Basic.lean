/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.EulerDeriv.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Analytic.OfScalars

/-!
# The shifted Euler operators `ϑ + c`

Let `ϑ = z d/dz`. This file defines the operator `ϑ + c` on functions `ℂ → ℂ`, as
`Complex.thetaShift c`, and gives its calculus: its action on power series, its dependence on the
germ of the function, and its compatibility with constant multiples and with analyticity. A product
`(ϑ + c₁) ⋯ (ϑ + c_k)` is the fold `l.foldr Complex.thetaShift` over the list `l` of the shifts
`cᵢ`; its expansions are in `TauCeti/Analysis/Calculus/EulerDeriv/ThetaShift/Product.lean`.

## Main definitions

* `Complex.thetaShift c g`: the function `z ↦ z g′(z) + c g(z)`, that is `(ϑ + c) g`.

## Main results

* `Complex.thetaShift_eq_eulerDeriv_add`: `(ϑ + c) g` is `TauCeti.eulerDeriv g + c g`.
* `HasFPowerSeriesOnBall.thetaShift`, `HasFPowerSeriesOnBall.foldr_thetaShift`: on a power series
  `ϑ + c` multiplies the `n`-th coefficient by `c + n`, and `(ϑ + c₁) ⋯ (ϑ + c_k)` by
  `(c₁ + n) ⋯ (c_k + n)`.
* `Filter.EventuallyEq.foldr_thetaShift`: products of shifts depend only on the germ.
* `Complex.thetaShift_const_mul`, `AnalyticOnNhd.thetaShift` and their `foldr` forms: these
  operators commute with constants and preserve analyticity.
-/

public section

noncomputable section

open Filter
open FormalMultilinearSeries (ofScalars)
open scoped ENNReal Topology

namespace Complex

/-- The operator `ϑ + c`, `ϑ = z d/dz`: the function `z ↦ z g′(z) + c g(z)`. -/
def thetaShift (c : ℂ) (g : ℂ → ℂ) : ℂ → ℂ := fun z => z * deriv g z + c * g z

/-- The defining formula of `Complex.thetaShift`. -/
theorem thetaShift_def (c : ℂ) (g : ℂ → ℂ) :
    thetaShift c g = fun z => z * deriv g z + c * g z :=
  (rfl)

/-- The value of `(ϑ + c) g` at `z`: `z g′(z) + c g(z)`. -/
@[simp]
theorem thetaShift_apply (c : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    thetaShift c g z = z * deriv g z + c * g z :=
  (rfl)

/-- In terms of the Euler derivative `ϑ = TauCeti.eulerDeriv`, `(ϑ + c) g` is `ϑ g + c g`. -/
theorem thetaShift_eq_eulerDeriv_add (c : ℂ) (g : ℂ → ℂ) :
    thetaShift c g = TauCeti.eulerDeriv g + c • g := by
  funext z
  simp [TauCeti.eulerDeriv_apply]

/-! ### The operators `ϑ + c` on power series and analytic functions -/

/-- The operator `ϑ + s` on a power series: if `f(z) = ∑ cₙ zⁿ` on the ball of radius `r` about
`0`, then `(ϑ + s) f(z) = ∑ (s + n) cₙ zⁿ` there. -/
theorem _root_.HasFPowerSeriesOnBall.thetaShift {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 r) (s : ℂ) :
    HasFPowerSeriesOnBall (Complex.thetaShift s f) (ofScalars ℂ fun n => (s + n) * c n) 0 r := by
  have hs {y : ℂ} (hy : ‖y‖ₑ < r) :
      HasSum (fun n : ℕ => (s + n) * c n * y ^ n) (Complex.thetaShift s f y) := by
    rw [thetaShift_apply]
    refine ((hf.hasSum_mul_deriv_ofScalars hy).add
      ((hf.hasSum_ofScalars hy).mul_left s)).congr_fun fun n => ?_
    ring
  exact TauCeti.hasFPowerSeriesOnBall_of_hasSum_mul_pow hf.r_pos fun _ hy =>
    hs (mem_eball_zero_iff.mp hy)

/-- The operator `(ϑ + s₁) ⋯ (ϑ + s_k)` on a power series: it multiplies the `n`-th coefficient by
`(s₁ + n) ⋯ (s_k + n)`. -/
theorem _root_.HasFPowerSeriesOnBall.foldr_thetaShift {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 r) (l : List ℂ) :
    HasFPowerSeriesOnBall (l.foldr Complex.thetaShift f)
      (ofScalars ℂ fun n => (l.map (· + (n : ℂ))).prod * c n) 0 r := by
  induction l with
  | nil => simpa using hf
  | cons s l ih => simpa only [List.foldr_cons, List.map_cons, List.prod_cons, mul_assoc] using
      ih.thetaShift s

/-- The operator `(ϑ + s₁) ⋯ (ϑ + s_k)` depends only on the germ of the function. -/
theorem _root_.Filter.EventuallyEq.foldr_thetaShift {f g : ℂ → ℂ} {z : ℂ}
    (h : f =ᶠ[𝓝 z] g) (l : List ℂ) :
    l.foldr Complex.thetaShift f =ᶠ[𝓝 z] l.foldr Complex.thetaShift g := by
  induction l with
  | nil => exact h
  | cons s l ih =>
    rw [List.foldr_cons, List.foldr_cons, thetaShift_eq_eulerDeriv_add,
      thetaShift_eq_eulerDeriv_add]
    exact ih.eulerDeriv.add (ih.const_smul s)

/-- The operator `ϑ + s` commutes with multiplication by constants. -/
theorem thetaShift_const_mul (s k : ℂ) (f : ℂ → ℂ) :
    thetaShift s (fun z => k * f z) = fun z => k * thetaShift s f z := by
  funext z
  simp only [thetaShift_apply, deriv_const_mul_field]
  ring

/-- The operator `(ϑ + s₁) ⋯ (ϑ + s_k)` commutes with multiplication by constants. -/
theorem foldr_thetaShift_const_mul (k : ℂ) (f : ℂ → ℂ) (l : List ℂ) :
    l.foldr thetaShift (fun z => k * f z) = fun z => k * l.foldr thetaShift f z := by
  exact List.foldr_hom (fun g : ℂ → ℂ => fun z => k * g z)
    (g₁ := thetaShift) (g₂ := thetaShift) (fun s => thetaShift_const_mul s k)

/-- The operator `ϑ + s` preserves analyticity on a set. -/
theorem _root_.AnalyticOnNhd.thetaShift {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (s : ℂ) : AnalyticOnNhd ℂ (Complex.thetaShift s f) U := by
  rw [thetaShift_def]
  exact (analyticOnNhd_id.mul hf.deriv).add (analyticOnNhd_const.mul hf)

/-- The operator `(ϑ + s₁) ⋯ (ϑ + s_k)` preserves analyticity on a set. -/
theorem _root_.AnalyticOnNhd.foldr_thetaShift {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (l : List ℂ) : AnalyticOnNhd ℂ (l.foldr Complex.thetaShift f) U := by
  induction l with
  | nil => exact hf
  | cons s l ih => exact ih.thetaShift s

end Complex
