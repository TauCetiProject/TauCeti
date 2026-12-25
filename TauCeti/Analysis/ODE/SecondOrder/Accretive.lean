/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Deriv.Growth
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.ODE.Wronskian

/-!
# Growth of solutions of `w'' = q w` with `Re q ≥ 0`

Let `w` be a function of a real variable with values in a real inner product space. If
`⟪w, w''⟫ ≥ 0` near `+∞`, then `‖w‖²` is convex there, since its second derivative is
`2 (‖w'‖² + ⟪w, w''⟫)`. So `‖w‖` either tends to `+∞` or is eventually nonincreasing, and in
particular `w` is either bounded near `+∞` or unbounded in the strong sense that `‖w‖ → +∞`.

For a real or complex scalar equation `w'' = q w` the condition is `Re q ≥ 0`. The bounded solutions
of such an equation are then pairwise proportional: the Wronskian `W` of two of them vanishes.
Indeed `|W|² ≤ 2 C² (|u'|² + |v'|²)` when `|u|, |v| ≤ C`, so if `W ≠ 0` then the second derivative
of `|u|² + |v|²` is bounded below by a positive constant, and `|u|² + |v|²` is unbounded.

Together these say that at most one solution, up to a constant factor, is bounded at `+∞`, and that
the norm of every other solution tends to `+∞`. A bounded solution is thus recessive at `+∞`. No
asymptotic form of the solutions is needed, and nothing is assumed about the size or the regularity
of `q`.

## Main results

* `TauCeti.tendsto_norm_atTop_or_exists_antitoneOn_norm`: if `⟪w, w''⟫ ≥ 0` near `+∞`, then
  `‖w‖ → +∞` or `‖w‖` is nonincreasing on some `[M, ∞)`.
* `TauCeti.isBigO_one_or_tendsto_norm_atTop`: under the same hypothesis, `w` is bounded near `+∞`
  or `‖w‖ → +∞`. `TauCeti.isBigO_one_or_tendsto_norm_atTop_of_hasDerivAt_mul` is the case of a
  scalar equation `w'' = q w` with `Re q ≥ 0`.
* `TauCeti.eventually_wronskian_eq_zero_of_isBigO_one`: two solutions of `w'' = q w`, `Re q ≥ 0`,
  that are bounded near `+∞` have Wronskian `0` there.

## References

* P. Hartman, *Ordinary Differential Equations*, 2nd ed., SIAM, 2002, Chapter XI, §6 (principal
  solutions and nonoscillatory equations).
-/

public section

open Asymptotics Filter Set
open scoped InnerProductSpace Topology

namespace TauCeti

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w w' w'' : ℝ → E}

/-- The derivative of `⟪w, w'⟫`, which is half the second derivative of `‖w‖²`. -/
private theorem hasDerivAt_inner_deriv {x : ℝ} (hw : HasDerivAt w (w' x) x)
    (hw' : HasDerivAt w' (w'' x) x) :
    HasDerivAt (fun x => ⟪w x, w' x⟫_ℝ) (‖w' x‖ ^ 2 + ⟪w x, w'' x⟫_ℝ) x := by
  simpa only [real_inner_self_eq_norm_sq, add_comm] using hw.inner ℝ hw'

/-- If `w` is twice differentiable near `+∞` and `⟪w, w''⟫ ≥ 0` there, then either `‖w‖ → +∞` or
`‖w‖` is nonincreasing on some half-line `[M, ∞)`. -/
theorem tendsto_norm_atTop_or_exists_antitoneOn_norm
    (hw : ∀ᶠ x in atTop, HasDerivAt w (w' x) x) (hw' : ∀ᶠ x in atTop, HasDerivAt w' (w'' x) x)
    (hpos : ∀ᶠ x in atTop, 0 ≤ ⟪w x, w'' x⟫_ℝ) :
    Tendsto (fun x => ‖w x‖) atTop atTop ∨ ∃ M, AntitoneOn (fun x => ‖w x‖) (Ici M) := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hw.and (hw'.and hpos))
  have hmono : MonotoneOn (fun x => ⟪w x, w' x⟫_ℝ) (Ici M) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ici M)
      (fun x hx => hasDerivAt_inner_deriv (hM x hx).1 (hM x hx).2.1)
      fun x hx => add_nonneg (sq_nonneg _) (hM x (interior_subset hx)).2.2
  by_cases h : ∃ x₀ ∈ Ici M, 0 < ⟪w x₀, w' x₀⟫_ℝ
  · -- the convex function `‖w‖²` has a positive slope at `x₀`
    obtain ⟨x₀, hx₀, hc⟩ := h
    have hsq : Tendsto (fun x => ‖w x‖ ^ 2) atTop atTop := by
      refine tendsto_atTop_atTop_of_hasDerivAt_le (g := fun x => 2 * ⟪w x₀, w' x₀⟫_ℝ * x)
        (hw.mono fun x hx => hx.norm_sq)
        (.of_forall fun x => by simpa using (hasDerivAt_id x).const_mul (2 * ⟪w x₀, w' x₀⟫_ℝ)) ?_
        (tendsto_id.const_mul_atTop (by positivity))
      filter_upwards [eventually_ge_atTop x₀] with x hx
      exact mul_le_mul_of_nonneg_left (hmono hx₀ (hx₀.out.trans hx) hx) zero_le_two
    exact .inl (by simpa [Function.comp_def] using Real.tendsto_sqrt_atTop.comp hsq)
  · push Not at h
    have hanti : AntitoneOn (fun x => ‖w x‖ ^ 2) (Ici M) :=
      antitoneOn_of_hasDerivAt_nonpos (convex_Ici M) (fun x hx => (hM x hx).1.norm_sq)
        fun x hx => by linarith [h x (interior_subset hx)]
    exact .inr ⟨M, fun x hx y hy hxy =>
      (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (hanti hx hy hxy)⟩

/-- If `w` is twice differentiable near `+∞` and `⟪w, w''⟫ ≥ 0` there, then `w` is either bounded
near `+∞` or satisfies `‖w‖ → +∞`. -/
theorem isBigO_one_or_tendsto_norm_atTop
    (hw : ∀ᶠ x in atTop, HasDerivAt w (w' x) x) (hw' : ∀ᶠ x in atTop, HasDerivAt w' (w'' x) x)
    (hpos : ∀ᶠ x in atTop, 0 ≤ ⟪w x, w'' x⟫_ℝ) :
    w =O[atTop] (1 : ℝ → ℝ) ∨ Tendsto (fun x => ‖w x‖) atTop atTop := by
  refine (tendsto_norm_atTop_or_exists_antitoneOn_norm hw hw' hpos).symm.imp_left ?_
  rintro ⟨M, hM⟩
  refine .of_bound ‖w M‖ ((eventually_ge_atTop M).mono fun x hx => ?_)
  simpa using hM self_mem_Ici hx hx

end InnerProductSpace

section Scalar

variable {𝕜 : Type*} [RCLike 𝕜] {q u u' v v' : ℝ → 𝕜}

/-- For `Re c ≥ 0`, multiplication by `c` is accretive. -/
private theorem inner_mul_self_nonneg {c : 𝕜} (hc : 0 ≤ RCLike.re c) (z : 𝕜) :
    0 ≤ ⟪z, c * z⟫_ℝ := by
  rw [real_inner_eq_re_inner 𝕜, ← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, RCLike.re_mul_ofReal]
  positivity

/-- If `Re q ≥ 0` near `+∞`, then a solution `u` of `w'' = q w` is either bounded near `+∞` or
satisfies `‖u‖ → +∞`. -/
theorem isBigO_one_or_tendsto_norm_atTop_of_hasDerivAt_mul
    (hq : ∀ᶠ x in atTop, 0 ≤ RCLike.re (q x)) (hu : ∀ᶠ x in atTop, HasDerivAt u (u' x) x)
    (hu' : ∀ᶠ x in atTop, HasDerivAt u' (q x * u x) x) :
    u =O[atTop] (1 : ℝ → ℝ) ∨ Tendsto (fun x => ‖u x‖) atTop atTop :=
  isBigO_one_or_tendsto_norm_atTop hu hu' (hq.mono fun x hx => inner_mul_self_nonneg hx (u x))

/-- The Cauchy–Schwarz bound for a Wronskian. -/
private theorem norm_mul_sub_mul_sq_le {a b : 𝕜} {C D : ℝ} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ D)
    (a' b' : 𝕜) : ‖a * b' - a' * b‖ ^ 2 ≤ (‖a'‖ ^ 2 + ‖b'‖ ^ 2) * (C ^ 2 + D ^ 2) := by
  have h : ‖a * b' - a' * b‖ ≤ C * ‖b'‖ + ‖a'‖ * D := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
  calc ‖a * b' - a' * b‖ ^ 2 ≤ (C * ‖b'‖ + ‖a'‖ * D) ^ 2 := by gcongr
    _ ≤ _ := by linarith [sq_nonneg (C * ‖a'‖ - D * ‖b'‖)]

/-- **Bounded solutions are proportional.** If `Re q ≥ 0` near `+∞`, then two solutions `u`, `v` of
`w'' = q w` that are bounded near `+∞` have vanishing Wronskian `u v' - u' v` there. -/
theorem eventually_wronskian_eq_zero_of_isBigO_one (hq : ∀ᶠ x in atTop, 0 ≤ RCLike.re (q x))
    (hu : ∀ᶠ x in atTop, HasDerivAt u (u' x) x)
    (hu' : ∀ᶠ x in atTop, HasDerivAt u' (q x * u x) x)
    (hv : ∀ᶠ x in atTop, HasDerivAt v (v' x) x)
    (hv' : ∀ᶠ x in atTop, HasDerivAt v' (q x * v x) x)
    (hub : u =O[atTop] (1 : ℝ → ℝ)) (hvb : v =O[atTop] (1 : ℝ → ℝ)) :
    ∀ᶠ x in atTop, u x * v' x - u' x * v x = 0 := by
  obtain ⟨C, hC, hub⟩ := hub.exists_pos
  obtain ⟨D, hD, hvb⟩ := hvb.exists_pos
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hu.and <| hu'.and <| hv.and <| hv'.and hq)
  refine (eventually_gt_atTop M).mono fun x₀ hx₀ => by_contra fun hW => ?_
  set W := u x₀ * v' x₀ - u' x₀ * v x₀ with hWdef
  -- the Wronskian is constant, and its value `W` bounds `‖u'‖² + ‖v'‖²` below
  have hconst : ∀ x > M, u x * v' x - u' x * v x = W := fun x hx => by
    have h := wronskian_eq_of_hasDerivAt isOpen_Ioi isPreconnected_Ioi
      (fun t ht => (hM t (mem_Ioi.1 ht).le).2.2.1) (fun t ht => (hM t (mem_Ioi.1 ht).le).2.2.2.1)
      (fun t ht => (hM t (mem_Ioi.1 ht).le).1) (fun t ht => (hM t (mem_Ioi.1 ht).le).2.1)
      (mem_Ioi.2 hx) (mem_Ioi.2 hx₀)
    rw [hWdef, mul_comm (u' x), h, mul_comm (v x₀)]
  set c := ‖W‖ ^ 2 / (C ^ 2 + D ^ 2)
  have hc : 0 < c := by positivity
  have hlow : ∀ᶠ x in atTop, c ≤ ‖u' x‖ ^ 2 + ‖v' x‖ ^ 2 := by
    filter_upwards [eventually_gt_atTop M, hub.bound, hvb.bound] with x hx hux hvx
    rw [div_le_iff₀ (by positivity), ← hconst x hx]
    exact norm_mul_sub_mul_sq_le (by simpa using hux) (by simpa using hvx) _ _
  -- so the derivative of `‖u‖² + ‖v‖²` tends to `+∞`, and with it `‖u‖² + ‖v‖²`
  have hderiv : Tendsto (fun x => ⟪u x, u' x⟫_ℝ + ⟪v x, v' x⟫_ℝ) atTop atTop := by
    refine tendsto_atTop_atTop_of_hasDerivAt_le (g := fun x => c * x) (g' := fun _ => c)
      (((hu.and hu').and (hv.and hv')).mono fun x hx =>
        (hasDerivAt_inner_deriv (w'' := fun x => q x * u x) hx.1.1 hx.1.2).add
          (hasDerivAt_inner_deriv (w'' := fun x => q x * v x) hx.2.1 hx.2.2))
      (.of_forall fun x => by simpa using (hasDerivAt_id x).const_mul c) ?_
      (tendsto_id.const_mul_atTop hc)
    filter_upwards [hlow, hq] with x hx hqx
    linarith [inner_mul_self_nonneg hqx (u x), inner_mul_self_nonneg hqx (v x)]
  have hsum : Tendsto (fun x => ‖u x‖ ^ 2 + ‖v x‖ ^ 2) atTop atTop :=
    tendsto_atTop_atTop_of_hasDerivAt_le
      ((hu.and hv).mono fun x hx => hx.1.norm_sq.add hx.2.norm_sq) (.of_forall hasDerivAt_id)
      ((hderiv.eventually_ge_atTop 1).mono fun x hx => by linarith) tendsto_id
  obtain ⟨x, hx, hux, hvx⟩ :=
    ((hsum.eventually_gt_atTop (C ^ 2 + D ^ 2)).and (hub.bound.and hvb.bound)).exists
  simp only [Pi.one_apply, norm_one, mul_one] at hux hvx
  exact hx.not_ge (by gcongr)

end Scalar

end TauCeti
