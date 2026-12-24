/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LyapunovStability.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Analysis.ODE.LyapunovStability.AsymptoticStability

/-!
# Radial unboundedness is needed in the Barbashin–Krasovskii theorem

On `ℝ × ℝ` consider the vector field
`f (x₁, x₂) = (-6 x₁ / (1 + x₁ ^ 2) ^ 2 + 2 x₂, -2 (x₁ + x₂) / (1 + x₁ ^ 2) ^ 2)`
(`TauCeti.LyapunovStabilityExample.saturatingField`) and the function
`V (x₁, x₂) = x₁ ^ 2 / (1 + x₁ ^ 2) + x₂ ^ 2`
(`TauCeti.LyapunovStabilityExample.saturatingLyapunov`). The function `V` is differentiable,
vanishes at the origin and is positive elsewhere, and its derivative along `f` is
`-(12 x₁ ^ 2 / (1 + x₁ ^ 2) ^ 4 + 4 x₂ ^ 2 / (1 + x₁ ^ 2) ^ 2)`, which is negative away from the
origin. So the origin is asymptotically stable, by Lyapunov's asymptotic stability theorem
`TauCeti.isAsymptoticallyStable_of_lyapunov`
(`TauCeti.LyapunovStabilityExample.isAsymptoticallyStable_saturatingField`).

Every hypothesis of the Barbashin–Krasovskii theorem
`TauCeti.isGloballyAsymptoticallyStable_of_lyapunov` holds except radial unboundedness: along the
`x₁`-axis, `V` stays below `1`
(`TauCeti.LyapunovStabilityExample.not_tendsto_saturatingLyapunov_cocompact`). And the conclusion
fails: the origin is not globally asymptotically stable
(`TauCeti.LyapunovStabilityExample.not_isGloballyAsymptoticallyStable_saturatingField`).

The reason is that the product `x₁ x₂` strictly increases along `f` at every point of the
hyperbola `x₁ x₂ = 2`: there its derivative along `f` is
`(8 + 6 x₁ ^ 4) / (x₁ ^ 2 (1 + x₁ ^ 2) ^ 2)`.
So a solution starting with `x₁ x₂ > 2` keeps `x₁ x₂ > 2` at all later times
(`TauCeti.LyapunovStabilityExample.two_lt_mul_of_mem_forwardSolutions_saturatingField`), and
stays outside the unit ball, since `|x₁ x₂| ≤ ‖(x₁, x₂)‖ ^ 2` for the sup norm. The textbook
argument uses a shifted branch of a hyperbola as the barrier; the hyperbola `x₁ x₂ = 2` used here is
a variant of it.

## References

* H. K. Khalil, *Nonlinear Systems*, third edition, Prentice Hall, 2002, Exercise 4.8.
-/

public section

open Filter Metric Set Topology

namespace TauCeti.LyapunovStabilityExample

/-- The planar vector field
`(x₁, x₂) ↦ (-6 x₁ / (1 + x₁ ^ 2) ^ 2 + 2 x₂, -2 (x₁ + x₂) / (1 + x₁ ^ 2) ^ 2)`. The origin is
asymptotically stable for it, with the Lyapunov function `saturatingLyapunov`, but not globally
asymptotically stable. -/
noncomputable def saturatingField (p : ℝ × ℝ) : ℝ × ℝ :=
  (-6 * p.1 / (1 + p.1 ^ 2) ^ 2 + 2 * p.2, -2 * (p.1 + p.2) / (1 + p.1 ^ 2) ^ 2)

/-- The Lyapunov function `(x₁, x₂) ↦ x₁ ^ 2 / (1 + x₁ ^ 2) + x₂ ^ 2` of `saturatingField`. Its
first term stays below `1`, so it is not radially unbounded. -/
noncomputable def saturatingLyapunov (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 / (1 + p.1 ^ 2) + p.2 ^ 2

/-- The formula defining `saturatingField`. -/
theorem saturatingField_apply (p : ℝ × ℝ) :
    saturatingField p =
      (-6 * p.1 / (1 + p.1 ^ 2) ^ 2 + 2 * p.2, -2 * (p.1 + p.2) / (1 + p.1 ^ 2) ^ 2) :=
  (rfl)

/-- The formula defining `saturatingLyapunov`. -/
theorem saturatingLyapunov_apply (p : ℝ × ℝ) :
    saturatingLyapunov p = p.1 ^ 2 / (1 + p.1 ^ 2) + p.2 ^ 2 :=
  (rfl)

/-- The function `saturatingLyapunov` vanishes at the origin. -/
@[simp]
theorem saturatingLyapunov_zero : saturatingLyapunov 0 = 0 := by
  simp [saturatingLyapunov_apply]

/-- The field `saturatingField` is continuously differentiable. -/
theorem contDiff_saturatingField : ContDiff ℝ 1 saturatingField := by
  unfold saturatingField
  refine ContDiff.prodMk ?_ ?_
  · exact ((contDiff_const.mul contDiff_fst).div (by fun_prop) fun p ↦ by positivity).add
      (by fun_prop)
  · exact (contDiff_const.mul (contDiff_fst.add contDiff_snd)).div (by fun_prop)
      fun p ↦ by positivity

/-- The derivative of `saturatingLyapunov` at `p`. -/
private theorem hasFDerivAt_saturatingLyapunov (p : ℝ × ℝ) :
    HasFDerivAt saturatingLyapunov
      ((2 * p.1 / (1 + p.1 ^ 2) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hφ : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (1 + s ^ 2)) (2 * p.1 / (1 + p.1 ^ 2) ^ 2) p.1 := by
    convert (hasDerivAt_pow 2 p.1).div ((hasDerivAt_pow 2 p.1).const_add 1)
      (by positivity) using 1
    field_simp
    ring
  have h₂ : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2)
      ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    convert (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2 using 1
    simp [mul_comm]
  exact (hφ.comp_hasFDerivAt p hasFDerivAt_fst).add h₂

/-- The function `saturatingLyapunov` is differentiable. -/
theorem differentiable_saturatingLyapunov : Differentiable ℝ saturatingLyapunov := fun p ↦
  (hasFDerivAt_saturatingLyapunov p).differentiableAt

/-- The function `saturatingLyapunov` is positive away from the origin. -/
theorem saturatingLyapunov_pos {p : ℝ × ℝ} (hp : p ≠ 0) : 0 < saturatingLyapunov p := by
  obtain ⟨a, b⟩ := p
  unfold saturatingLyapunov
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b ≠ 0 := fun hb ↦ hp (by simp [hb])
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add]
    positivity
  · dsimp only
    positivity

/-- The derivative of `saturatingLyapunov` along `saturatingField` is
`-(12 x₁ ^ 2 / (1 + x₁ ^ 2) ^ 4 + 4 x₂ ^ 2 / (1 + x₁ ^ 2) ^ 2)`. -/
theorem fderiv_saturatingLyapunov_saturatingField (p : ℝ × ℝ) :
    fderiv ℝ saturatingLyapunov p (saturatingField p) =
      -(12 * p.1 ^ 2 / (1 + p.1 ^ 2) ^ 4 + 4 * p.2 ^ 2 / (1 + p.1 ^ 2) ^ 2) := by
  rw [(hasFDerivAt_saturatingLyapunov p).fderiv]
  simp only [saturatingField, neg_mul, add_apply,
    smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
    ContinuousLinearMap.coe_snd', neg_add_rev]
  have : (1 + p.1 ^ 2) ≠ 0 := by positivity
  field_simp
  ring

/-- The origin is an asymptotically stable equilibrium of `saturatingField`, by Lyapunov's
asymptotic stability theorem with the function `saturatingLyapunov`. -/
theorem isAsymptoticallyStable_saturatingField : IsAsymptoticallyStable saturatingField 0 := by
  refine isAsymptoticallyStable_of_lyapunov (V := saturatingLyapunov) (r := 1)
    contDiff_saturatingField one_pos differentiable_saturatingLyapunov.differentiableOn
    saturatingLyapunov_zero (fun p _ hp ↦ saturatingLyapunov_pos hp) fun p _ hp ↦ ?_
  rw [fderiv_saturatingLyapunov_saturatingField, neg_neg_iff_pos]
  obtain ⟨a, b⟩ := p
  dsimp only
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b ≠ 0 := fun hb ↦ hp (by simp [hb])
    positivity
  · positivity

/-- The function `saturatingLyapunov` is not radially unbounded: it stays below `1` along the
`x₁`-axis. -/
theorem not_tendsto_saturatingLyapunov_cocompact :
    ¬ Tendsto saturatingLyapunov (cocompact (ℝ × ℝ)) atTop := by
  intro h
  have haxis : Tendsto (fun t : ℝ ↦ (t, (0 : ℝ))) atTop (cocompact (ℝ × ℝ)) :=
    tendsto_cocompact_of_tendsto_dist_comp_atTop 0 <| by
      refine tendsto_atTop_mono' atTop ?_ tendsto_id
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp [abs_of_nonneg ht]
  obtain ⟨t, ht⟩ := ((h.comp haxis).eventually (eventually_ge_atTop 1)).exists
  have : t ^ 2 / (1 + t ^ 2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  simp [saturatingLyapunov] at ht
  linarith

/-- Along `saturatingField`, the product `x₁ x₂` increases strictly at every point of the
hyperbola `x₁ x₂ = 2`. -/
private theorem lieDerivative_mul_pos {a b : ℝ} (h : a * b = 2) :
    0 < (-6 * a / (1 + a ^ 2) ^ 2 + 2 * b) * b + a * (-2 * (a + b) / (1 + a ^ 2) ^ 2) := by
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have key : a ^ 2 * (2 * b ^ 2 * (1 + a ^ 2) ^ 2 - (16 + 2 * a ^ 2)) = 8 + 6 * a ^ 4 := by
    linear_combination 2 * (a * b + 2) * (1 + a ^ 2) ^ 2 * h
  have hpos : 0 < 2 * b ^ 2 * (1 + a ^ 2) ^ 2 - (16 + 2 * a ^ 2) :=
    pos_of_mul_pos_right (key ▸ by positivity) (sq_nonneg a)
  have : (-6 * a / (1 + a ^ 2) ^ 2 + 2 * b) * b + a * (-2 * (a + b) / (1 + a ^ 2) ^ 2) =
      (2 * b ^ 2 * (1 + a ^ 2) ^ 2 - (16 + 2 * a ^ 2)) / (1 + a ^ 2) ^ 2 := by
    field_simp
    linear_combination (-8) * h
  rw [this]
  positivity

/-- A forward solution of `saturatingField` from a point with `2 < x₁ x₂` keeps `2 < x₁ x₂` at
all later times: the hyperbola `x₁ x₂ = 2` is crossed only in the direction of increasing
`x₁ x₂`. -/
theorem two_lt_mul_of_mem_forwardSolutions_saturatingField {x : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hx : 2 < x.1 * x.2) (hγ : γ ∈ forwardSolutions saturatingField x) {t : ℝ} (ht : 0 ≤ t) :
    2 < (γ t).1 * (γ t).2 := by
  obtain ⟨h₀, hγ⟩ := mem_forwardSolutions_iff.1 hγ
  rcases ht.eq_or_lt with rfl | ht
  · exact h₀ ▸ hx
  refine lt_image_of_deriv_pos_boundary (g := fun s ↦ (γ s).1 * (γ s).2)
    (g' := fun s ↦ (saturatingField (γ s)).1 * (γ s).2 + (γ s).1 * (saturatingField (γ s)).2)
    (a := 0) (b := t) ?_ (fun s hs hs₂ ↦ ?_) (h₀ ▸ hx.le) ⟨ht, le_rfl⟩
  · exact ((continuous_fst.comp_continuousOn (hγ.continuousOn.mono Icc_subset_Ici_self)).mul
      (continuous_snd.comp_continuousOn (hγ.continuousOn.mono Icc_subset_Ici_self)))
  · -- At `s = 0` the product is `x₁ x₂ > 2`, so `s > 0` and `γ` is differentiable at `s`.
    have hs₀ : 0 < s := hs.1.lt_of_ne fun h ↦ by
      subst h
      exact hx.ne' (h₀ ▸ hs₂)
    have hd : HasDerivAt γ (saturatingField (γ s)) s :=
      (hγ s hs.1).hasDerivAt (Ici_mem_nhds hs₀)
    have h₁ : HasDerivAt (fun s ↦ (γ s).1) (saturatingField (γ s)).1 s :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := γ s)).comp_hasDerivAt s hd
    have h₂ : HasDerivAt (fun s ↦ (γ s).2) (saturatingField (γ s)).2 s :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := γ s)).comp_hasDerivAt s hd
    exact ⟨h₁.mul h₂, lieDerivative_mul_pos hs₂⟩

/-- The origin is not a globally asymptotically stable equilibrium of `saturatingField`: a
forward solution from `(3, 2)` keeps `x₁ x₂ > 2`, so it stays outside the unit ball. Together with
`isAsymptoticallyStable_saturatingField`, `differentiable_saturatingLyapunov`,
`saturatingLyapunov_pos`, `fderiv_saturatingLyapunov_saturatingField` and
`not_tendsto_saturatingLyapunov_cocompact`, this shows that radial unboundedness cannot be dropped
from the Barbashin–Krasovskii theorem `TauCeti.isGloballyAsymptoticallyStable_of_lyapunov`. -/
theorem not_isGloballyAsymptoticallyStable_saturatingField :
    ¬ IsGloballyAsymptoticallyStable saturatingField 0 := by
  intro h
  obtain ⟨γ, hγ⟩ := h.nonempty_forwardSolutions (3, 2)
  obtain ⟨T, hT⟩ := ((h.tendsto hγ).eventually (ball_mem_nhds 0 one_pos)).exists_forall_of_atTop
  set t := max T 0
  have ht₀ : 0 ≤ t := le_max_right _ _
  have ht : γ t ∈ ball 0 1 := hT t (le_max_left _ _)
  have hmul := two_lt_mul_of_mem_forwardSolutions_saturatingField (by norm_num) hγ ht₀
  rw [mem_ball_zero_iff] at ht
  have h₁ : |(γ t).1| < 1 := (norm_fst_le (γ t)).trans_lt ht
  have h₂ : |(γ t).2| < 1 := (norm_snd_le (γ t)).trans_lt ht
  have : (γ t).1 * (γ t).2 < 1 := by
    calc (γ t).1 * (γ t).2 ≤ |(γ t).1 * (γ t).2| := le_abs_self _
      _ = |(γ t).1| * |(γ t).2| := abs_mul _ _
      _ < 1 := by nlinarith [abs_nonneg (γ t).1, abs_nonneg (γ t).2]
  linarith

end TauCeti.LyapunovStabilityExample
