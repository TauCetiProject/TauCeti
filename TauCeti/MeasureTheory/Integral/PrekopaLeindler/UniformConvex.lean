/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Real

/-!
# Prékopa–Leindler for a uniformly convex potential

Let `ν` be a reference measure with the Prékopa–Leindler property at a weight `0 ≤ θ ≤ 1`, and let
`V` be uniformly convex with modulus `φ`. Under the measure with density proportional to `exp (-V)`
the Prékopa–Leindler inequality improves: the pointwise hypothesis may fail by the convexity gap
`(1 - θ) θ φ ‖x - y‖` (`UniformConvexOn.integral_exp_rpow_mul_integral_exp_rpow_le`). For a
`κ`-strongly convex `V` the gap is `(1 - θ) θ κ / 2 ‖x - y‖²`. Functional inequalities for strongly
log-concave measures follow by choosing the three functions.

## References

* S. G. Bobkov and M. Ledoux, *From Brunn–Minkowski to Brascamp–Lieb and to logarithmic Sobolev
  inequalities*, Geometric and Functional Analysis **10** (2000), 1028–1052.
-/

public section

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- **Prékopa–Leindler for a uniformly convex potential.** Let `V` be uniformly convex with modulus
`φ` on a set `s` carrying the reference measure `ν`, and let `ν` have the Prékopa–Leindler property
at a weight `0 ≤ θ ≤ 1`. If
`(1 - θ) u x + θ v y ≤ w ((1 - θ) x + θ y) + (1 - θ) θ φ ‖x - y‖` for all `x` and `y` in `s`, then
`(∫ exp u) ^ (1 - θ) * (∫ exp v) ^ θ ≤ ∫ exp w` for the tilted measure with density proportional
to `exp (-V)`. Only `exp w` is assumed to be integrable, and `φ` may take any sign. -/
theorem UniformConvexOn.integral_exp_rpow_mul_integral_exp_rpow_le {ν : Measure E} {s : Set E}
    {φ : ℝ → ℝ} {V : E → ℝ} (hV : UniformConvexOn s φ V) {θ : ℝ} (hν : ν.HasPrekopaLeindler θ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hs : ∀ᵐ x ∂ν, x ∈ s) {u v w : E → ℝ}
    (hw : Integrable (fun x ↦ Real.exp (w x)) (ν.tilted fun x ↦ -V x))
    (huvw : ∀ x ∈ s, ∀ y ∈ s,
      (1 - θ) * u x + θ * v y ≤ w ((1 - θ) • x + θ • y) + (1 - θ) * θ * φ ‖x - y‖) :
    (∫ x, Real.exp (u x) ∂ν.tilted fun x ↦ -V x) ^ (1 - θ) *
        (∫ x, Real.exp (v x) ∂ν.tilted fun x ↦ -V x) ^ θ ≤
      ∫ x, Real.exp (w x) ∂ν.tilted fun x ↦ -V x := by
  have hs' : ∀ᵐ x ∂ν.tilted fun x ↦ -V x, x ∈ s := (tilted_absolutelyContinuous ν _).ae_le hs
  -- At the endpoints the inequality is monotonicity of the integral.
  have hmono {u : E → ℝ} (hu : ∀ x ∈ s, u x ≤ w x) :
      ∫ x, Real.exp (u x) ∂ν.tilted (fun x ↦ -V x) ≤
        ∫ x, Real.exp (w x) ∂ν.tilted fun x ↦ -V x :=
    integral_mono_of_nonneg (.of_forall fun _ ↦ Real.exp_nonneg _) hw
      (hs'.mono fun x hx ↦ Real.exp_le_exp.2 (hu x hx))
  rcases hθ₀.eq_or_lt with rfl | hθ₀
  · simpa using hmono fun x hx ↦ by simpa using huvw x hx x hx
  rcases hθ₁.eq_or_lt with rfl | hθ₁
  · simpa using hmono fun x hx ↦ by simpa using huvw x hx x hx
  have hθ : 0 < 1 - θ := sub_pos.2 hθ₁
  by_cases hZ : Integrable (fun x ↦ Real.exp (-V x)) ν
  swap
  · simp [tilted_of_not_integrable hZ, Real.zero_rpow hθ₀.ne']
  -- Put the potential into the exponents and cut off outside `s`.
  let F (u : E → ℝ) : E → ℝ := s.indicator fun x ↦ Real.exp (u x - V x)
  have hF₀ (u : E → ℝ) (x : E) : 0 ≤ F u x := indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) x
  have hFae (u : E → ℝ) : F u =ᵐ[ν] fun x ↦ Real.exp (u x - V x) :=
    hs.mono fun x hx ↦ indicator_of_mem hx _
  have hZ₀ : 0 ≤ ∫ x, Real.exp (-V x) ∂ν := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hF (u : E → ℝ) : ∫ x, Real.exp (u x) ∂ν.tilted (fun x ↦ -V x) =
      (∫ x, F u x ∂ν) / ∫ x, Real.exp (-V x) ∂ν := by
    rw [integral_exp_tilted, integral_congr_ae (hFae u)]
    simp only [Pi.add_apply, neg_add_eq_sub]
  have hwF : Integrable (F w) ν := by
    refine (((integrable_tilted_iff hZ _).1 hw).congr (.of_forall fun x ↦ ?_)).congr (hFae w).symm
    simp only [smul_eq_mul, ← Real.exp_add, neg_add_eq_sub]
  have hPL := hν.integral hθ₀.le hθ₁.le hwF (hF₀ u) (hF₀ v) fun x y ↦ by
    by_cases hx : x ∈ s
    swap
    · simpa [F, hx, Real.zero_rpow hθ.ne'] using hF₀ w _
    by_cases hy : y ∈ s
    swap
    · simpa [F, hy, Real.zero_rpow hθ₀.ne'] using hF₀ w _
    have hm := hV.1 hx hy hθ.le hθ₀.le (sub_add_cancel 1 θ)
    have hc := hV.2 hx hy hθ.le hθ₀.le (sub_add_cancel 1 θ)
    have huv := huvw x hx y hy
    simp only [F, indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hm,
      ← Real.exp_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    simp only [smul_eq_mul] at hc
    linarith
  rw [hF, hF, hF, Real.div_rpow (integral_nonneg (hF₀ u)) hZ₀,
    Real.div_rpow (integral_nonneg (hF₀ v)) hZ₀, div_mul_div_comm,
    ← Real.rpow_add' hZ₀ (by simp), sub_add_cancel, Real.rpow_one]
  exact div_le_div_of_nonneg_right hPL hZ₀
