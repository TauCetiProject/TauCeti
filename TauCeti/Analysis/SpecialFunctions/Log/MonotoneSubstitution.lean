/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic substitutions along a monotone function

Let `F : ℝ → ℝ` be positive and monotone. For `a, δ ≥ 0` the map `L(u) = a u + δ log F(u)` is
monotone (`Monotone.mul_add_mul_log`), and since `F` is differentiable almost everywhere, so is
`L`, with `L' = a + δ F' / F` (`Monotone.ae_deriv_mul_add_mul_log`). If moreover `log F` grows at
most linearly, `F(u') ≤ e ^ (u' - u) F(u)` for `u ≤ u'`, then `L` is Lipschitz with constant
`a + δ` (`Monotone.lipschitzWith_mul_add_mul_log`), and for `a > 0` it maps `ℝ` onto `ℝ`
(`Monotone.surjective_mul_add_mul_log`).

These are the hypotheses of the change of variables along a monotone Lipschitz surjection,
`MeasureTheory.lintegral_eq_lintegral_deriv_mul_of_monotone`. Substitutions of this shape balance
the two terms of a `K`-functional estimate in logarithmic variables `t = e ^ u`, where `F(u)` is an
increasing functional `E(e ^ u)` with `E(t) / t` decreasing.

The results need `Monotone.ae_differentiableAt` from Lebesgue's differentiation theorem, so they
live apart from the derivative computations of `TauCeti.Analysis.SpecialFunctions.Log.Deriv`,
which do not import measure theory.
-/

public section

open Filter

namespace Monotone

variable {F : ℝ → ℝ} {a δ : ℝ}

/-- If `F(u') ≤ e ^ (u' - u) F(u)` for `u ≤ u'`, then `log F(u') ≤ log F(u) + (u' - u)`. -/
private theorem log_le_log_add_sub (hFpos : ∀ u, 0 < F u)
    (hFle : ∀ u u', u ≤ u' → F u' ≤ Real.exp (u' - u) * F u) {u u' : ℝ} (h : u ≤ u') :
    Real.log (F u') ≤ Real.log (F u) + (u' - u) :=
  calc Real.log (F u') ≤ Real.log (Real.exp (u' - u) * F u) :=
        Real.log_le_log (hFpos u') (hFle u u' h)
    _ = Real.log (F u) + (u' - u) := by
        rw [Real.log_mul (Real.exp_pos _).ne' (hFpos u).ne', Real.log_exp, add_comm]

/-- For a positive monotone `F` and `a, δ ≥ 0`, the map `u ↦ a u + δ log F(u)` is monotone. -/
theorem mul_add_mul_log (hF : Monotone F) (hFpos : ∀ u, 0 < F u) (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    Monotone fun u ↦ a * u + δ * Real.log (F u) := fun u u' h ↦ by
  have := Real.log_le_log (hFpos u) (hF h)
  dsimp only
  gcongr

/-- For a positive monotone `F` with `F(u') ≤ e ^ (u' - u) F(u)` for `u ≤ u'`, and `a, δ ≥ 0`, the
map `u ↦ a u + δ log F(u)` is Lipschitz with constant `a + δ`. -/
theorem lipschitzWith_mul_add_mul_log (hF : Monotone F) (hFpos : ∀ u, 0 < F u)
    (hFle : ∀ u u', u ≤ u' → F u' ≤ Real.exp (u' - u) * F u) (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    LipschitzWith (Real.toNNReal (a + δ)) fun u ↦ a * u + δ * Real.log (F u) := by
  refine LipschitzWith.of_dist_le_mul fun u u' ↦ ?_
  rw [Real.coe_toNNReal _ (add_nonneg ha hδ), Real.dist_eq, Real.dist_eq]
  wlog h : u' ≤ u generalizing u u'
  · rw [abs_sub_comm, abs_sub_comm u]
    exact this u' u (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 (hF.mul_add_mul_log hFpos ha hδ h)),
    abs_of_nonneg (sub_nonneg.2 h)]
  nlinarith [mul_le_mul_of_nonneg_left (log_le_log_add_sub hFpos hFle h) hδ]

/-- For a positive monotone `F` with `F(u') ≤ e ^ (u' - u) F(u)` for `u ≤ u'`, `a > 0` and
`δ ≥ 0`, the map `u ↦ a u + δ log F(u)` is onto. -/
theorem surjective_mul_add_mul_log (hF : Monotone F) (hFpos : ∀ u, 0 < F u)
    (hFle : ∀ u u', u ≤ u' → F u' ≤ Real.exp (u' - u) * F u) (ha : 0 < a) (hδ : 0 ≤ δ) :
    Function.Surjective fun u ↦ a * u + δ * Real.log (F u) := by
  refine (hF.lipschitzWith_mul_add_mul_log hFpos hFle ha.le hδ).continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (δ * Real.log (F 0))
      (tendsto_id.const_mul_atTop ha))
    filter_upwards [eventually_ge_atTop 0] with u hu
    have := Real.log_le_log (hFpos 0) (hF hu)
    simp only [id]
    gcongr
  · refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_right _ (δ * Real.log (F 0))
      (tendsto_id.const_mul_atBot ha))
    filter_upwards [eventually_le_atBot 0] with u hu
    have := Real.log_le_log (hFpos u) (hF hu)
    simp only [id]
    gcongr

/-- For a positive monotone `F`, the map `u ↦ a u + δ log F(u)` has derivative `a + δ F' / F`
almost everywhere. -/
theorem ae_deriv_mul_add_mul_log (hF : Monotone F) (hFpos : ∀ u, 0 < F u) (a δ : ℝ) :
    ∀ᵐ u, deriv (fun u ↦ a * u + δ * Real.log (F u)) u = a + δ * (deriv F u / F u) := by
  filter_upwards [hF.ae_differentiableAt] with u hu
  have h1 : HasDerivAt (fun y ↦ a * y) a u := by simpa using (hasDerivAt_id u).const_mul a
  exact (h1.add ((hu.hasDerivAt.log (hFpos u).ne').const_mul δ)).deriv

end Monotone
