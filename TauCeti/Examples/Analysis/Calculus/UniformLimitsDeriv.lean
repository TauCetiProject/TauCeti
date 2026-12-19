/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.UniformLimitsDeriv.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Checks of uniform jet limits at boundary and corner points

On a convex set which need not be open, such as a closed interval, a closed half-space or a closed
orthant, a locally uniform limit of derivatives within the set is the derivative within the set of
the pointwise limit (`Convex.hasDerivWithinAt_of_tendstoLocallyUniformlyOn`,
`Convex.hasFDerivWithinAt_of_tendstoLocallyUniformlyOn`). This is how finite-order jet spaces on
the chart targets of manifolds with boundary or corners are shown to be complete: the derivatives
are recovered at boundary points by passing the fundamental theorem of calculus along segments
inside the set to the limit, with no smooth extension across the boundary. This file tests these
statements on the simplest boundary and corner points, and shows that the compatibility between
the limits of the values and of the derivatives cannot be dropped.

* **A boundary point.** On `[0, 1]` the functions `uₙ x = x² + x / n`
  (`TauCeti.Examples.UniformLimitsDeriv.perturbedSquare`) have `uₙ' x = 2 x + 1 / n` and
  `uₙ'' x = 2`. As `n → ∞` the three jets converge uniformly on `[0, 1]` to `x²`, `2 x` and `2`
  (`TauCeti.Examples.UniformLimitsDeriv.tendstoUniformlyOn_perturbedSquare`,
  `TauCeti.Examples.UniformLimitsDeriv.tendstoUniformly_two_mul_add_one_div`). So the limit theorem
  gives the derivatives within `[0, 1]` of `x²` and of `2 x` at every point, including the endpoint
  `0`, where the one-sided derivatives `uₙ' 0 = 1 / n` are all nonzero and only their limit
  vanishes. These conclusions are of course also direct; the examples check that the limit
  theorem reaches them at the boundary.
* **A corner point.** On the square `[0, 1]²` the functions `(x, y) ↦ x² + x / n` converge, with
  their derivatives `(2 x + 1 / n) dx`, uniformly to `(x, y) ↦ x²` and `2 x dx`, and the limit
  theorem gives the derivative within the square at every point, including the corner `(0, 0)`.
* **Incompatible limits.** The jets `u = 0` and `v = 1` on `[0, 1]` violate the fundamental theorem
  of calculus, since `u 1 - u 0 = 0` while `∫₀¹ v = 1`. So no family of functions with
  derivatives within `[0, 1]` converges uniformly to `0` while its derivatives converge uniformly
  to `1` (`TauCeti.Examples.UniformLimitsDeriv.not_tendstoUniformlyOn_zero_and_deriv_one`): limits
  of values and of derivatives taken separately, without this compatibility, do not form a jet.
-/

public section

open Set Filter Topology

namespace TauCeti.Examples.UniformLimitsDeriv

/-! ### A boundary point of `[0, 1]` -/

/-- The function `uₙ x = x² + x / n`, which converges with its first two derivatives uniformly on
`[0, 1]` to `x²`. -/
noncomputable def perturbedSquare (n : ℕ) (x : ℝ) : ℝ := x ^ 2 + x / n

theorem perturbedSquare_apply (n : ℕ) (x : ℝ) : perturbedSquare n x = x ^ 2 + x / n :=
  (rfl)

/-- `uₙ' x = 2 x + 1 / n`. -/
theorem hasDerivAt_perturbedSquare (n : ℕ) (x : ℝ) :
    HasDerivAt (perturbedSquare n) (2 * x + 1 / n) x := by
  have h := (hasDerivAt_pow 2 x).add ((hasDerivAt_id x).div_const (n : ℝ))
  convert h using 1
  · ext y
    simp [perturbedSquare_apply]
  · simp

/-- `uₙ'' x = 2`. -/
theorem hasDerivAt_two_mul_add_one_div (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 2 * y + 1 / n) 2 x := by
  simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).add_const (1 / (n : ℝ))

/-- On `[0, 1]` the functions `uₙ x = x² + x / n` converge uniformly to `x²`, as `|x / n| ≤ 1 / n`
there. -/
theorem tendstoUniformlyOn_perturbedSquare :
    TendstoUniformlyOn perturbedSquare (fun x : ℝ ↦ x ^ 2) atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)]
    with n hn x hx
  rw [Real.dist_eq, perturbedSquare_apply, sub_add_cancel_left, abs_neg,
    abs_of_nonneg (div_nonneg hx.1 n.cast_nonneg)]
  exact (div_le_div_of_nonneg_right hx.2 n.cast_nonneg).trans_lt hn

/-- The derivatives `uₙ' x = 2 x + 1 / n` converge uniformly to `2 x`. -/
theorem tendstoUniformly_two_mul_add_one_div :
    TendstoUniformly (fun (n : ℕ) (x : ℝ) ↦ 2 * x + 1 / n) (fun x ↦ 2 * x) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)]
    with n hn x
  rwa [Real.dist_eq, sub_add_cancel_left, abs_neg,
    abs_of_nonneg (one_div_nonneg.2 n.cast_nonneg)]

/-- **The first derivative of the limit at the boundary.** The uniform limit on `[0, 1]` of the
jets `(uₙ, uₙ')` gives `x²` the derivative `2 t` within `[0, 1]` at every `t ∈ [0, 1]`. At the
endpoint `t = 0` the derivatives `uₙ' 0 = 1 / n` are all nonzero, and only their limit is `0`. -/
example {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * t) (Icc 0 1) t :=
  (convex_Icc 0 1).hasDerivWithinAt_of_tendstoLocallyUniformlyOn
    tendstoUniformly_two_mul_add_one_div.tendstoUniformlyOn.tendstoLocallyUniformlyOn
    (fun n τ _ ↦ (hasDerivAt_perturbedSquare n τ).hasDerivWithinAt)
    (fun _ hτ ↦ tendstoUniformlyOn_perturbedSquare.tendsto_at hτ) ht

/-- **The second derivative of the limit at the boundary.** The uniform limit on `[0, 1]` of the
jets `(uₙ', uₙ'')` gives `2 x` the derivative `2` within `[0, 1]` at every `t ∈ [0, 1]`. -/
example {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x : ℝ ↦ 2 * x) 2 (Icc 0 1) t :=
  (convex_Icc 0 1).hasDerivWithinAt_of_tendstoLocallyUniformlyOn (f' := fun _ _ ↦ 2)
    (tendsto_const_nhds.tendstoUniformlyOn_const _).tendstoLocallyUniformlyOn
    (fun n τ _ ↦ (hasDerivAt_two_mul_add_one_div n τ).hasDerivWithinAt)
    (fun _ _ ↦
      tendstoUniformly_two_mul_add_one_div.tendstoUniformlyOn.tendsto_at (mem_univ _)) ht

/-! ### A corner point of `[0, 1]²` -/

/-- **The derivative of the limit at a corner.** On the square `[0, 1]²`, a closed orthant box,
the functions `(x, y) ↦ x² + x / n` and their derivatives `(2 x + 1 / n) dx` converge uniformly to
`(x, y) ↦ x²` and `2 x dx`. The limit theorem gives `(x, y) ↦ x²` the derivative `2 p.1 dx` within
the square at every point `p` of it, including the corner `(0, 0)`. -/
example {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    HasFDerivWithinAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) (Icc 0 1 ×ˢ Icc 0 1) p := by
  -- The square maps into `[0, 1]` under the first projection.
  have hfst : MapsTo Prod.fst (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    fun _ hq ↦ hq.1
  -- The derivatives `(2 x + 1 / n) dx` converge uniformly, since `‖dx‖ ≤ 1`.
  have hderiv : TendstoUniformly
      (fun (n : ℕ) (q : ℝ × ℝ) ↦ (2 * q.1 + 1 / n) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (fun q ↦ (2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)]
      with n hn q
    have hsub : (2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (2 * q.1 + 1 / n) • ContinuousLinearMap.fst ℝ ℝ ℝ =
          (-(1 / n : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      module
    rw [dist_eq_norm, hsub, norm_smul, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (one_div_nonneg.2 n.cast_nonneg)]
    exact (mul_le_of_le_one_right (one_div_nonneg.2 n.cast_nonneg)
      (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)).trans_lt hn
  refine ((convex_Icc (0 : ℝ) 1).prod
    (convex_Icc (0 : ℝ) 1)).hasFDerivWithinAt_of_tendstoLocallyUniformlyOn
    (f := fun n q ↦ perturbedSquare n q.1)
    hderiv.tendstoUniformlyOn.tendstoLocallyUniformlyOn (fun n q _ ↦ ?_)
    (fun q hq ↦ tendstoUniformlyOn_perturbedSquare.tendsto_at (hfst hq)) hp
  -- The derivative of `(x, y) ↦ uₙ x` is `uₙ' x dx`, by the chain rule through `Prod.fst`.
  refine (((hasDerivAt_perturbedSquare n q.1).hasFDerivAt.comp q
    hasFDerivAt_fst).congr_fderiv ?_).hasFDerivWithinAt
  ext <;> simp [mul_comm]

/-! ### Limits of values and derivatives must be compatible -/

/-- **The jets `u = 0`, `v = 1` violate the fundamental theorem of calculus on `[0, 1]`:**
`u 1 - u 0 = 0`, while `∫₀¹ v = 1`. -/
example :
    (fun _ : ℝ ↦ (0 : ℝ)) 1 - (fun _ : ℝ ↦ (0 : ℝ)) 0 ≠ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
  simp

/-- **Separate uniform limits of values and derivatives need not form a jet.** No family of
functions with derivatives within `[0, 1]` converges uniformly on `[0, 1]` to `0` while its
derivatives converge uniformly on `[0, 1]` to `1`: the limit theorem would give `0` the
derivative `1` within `[0, 1]`, against the uniqueness of derivatives within an interval. -/
theorem not_tendstoUniformlyOn_zero_and_deriv_one {ι : Type*} {l : Filter ι} [l.NeBot]
    (f f' : ι → ℝ → ℝ) (hf : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (f i) (f' i x) (Icc 0 1) x)
    (hf' : TendstoUniformlyOn f' 1 l (Icc 0 1)) :
    ¬TendstoUniformlyOn f 0 l (Icc 0 1) := by
  intro h0
  have hx : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hlim : HasDerivWithinAt (0 : ℝ → ℝ) 1 (Icc 0 1) 0 :=
    (convex_Icc 0 1).hasDerivWithinAt_of_tendstoLocallyUniformlyOn
      hf'.tendstoLocallyUniformlyOn hf (fun _ hτ ↦ h0.tendsto_at hτ) hx
  have h10 : (1 : ℝ) = 0 :=
    ((uniqueDiffOn_Icc zero_lt_one) 0 hx).eq_deriv _ hlim (hasDerivWithinAt_const _ _ 0)
  exact one_ne_zero h10

end TauCeti.Examples.UniformLimitsDeriv
