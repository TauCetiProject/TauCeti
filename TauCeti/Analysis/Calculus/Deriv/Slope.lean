/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.AffineSpace.Ordered

/-!
# Convergence of slopes in topological modules

For a function with a derivative along a filter at a fixed base point, its slopes converge to
that derivative after removing the base point from the filter. This applies to topological
modules, including seminormed spaces where distinct points can have zero distance, and supplies
the difference-quotient limit used to identify metric speed with the norm of a derivative.

More generally, along any filter of pairs the slopes between two distinct points converge to the
derivative along that filter. At a point of strict differentiability this says that the slope of
`f` between two distinct points tends to `f'` as both points tend to `x`; this is the limit of the
difference quotients used by the secant method.

Sampling these slopes along `x + t / n` gives the sequential form: if `f` has derivative `f'` at
`x`, then `n • (f (x + t / n) - f x)` tends to `t • f'`. The scalar field has characteristic
zero and continuous nonnegative-rational scalar multiplication, so that `t / n` tends to zero;
both real and complex scalars qualify. This limit feeds the exponential power limit behind the
Trotter product formula.

The centered difference quotients `(2 * r)⁻¹ • (f (x + r) - f (x - r))` are means of the slopes on
the two sides of `x`, so they converge to the derivative too as `r → 0`.

For a real function, a positive one-sided derivative at `a` fixes the sign of `f x - f a` for
`x` near `a` on that side: if the right derivative at `a` is positive, then `f a < f x` for every
`x > a` close to `a`, and if the left derivative at `a` is positive, then `f x < f a` for every
`x < a` close to `a`. Likewise, if `g` lies above its chord over `[0, 1]`, then its right
derivative at `0` is at least the slope of that chord. More globally, if `b f'` is positive on an
interval containing `a` and `t`, then `f a < f t` when `b (t - a) > 0` and `f t < f a` when
`b (t - a) < 0`; this needs only continuity of `f` on the interval and the derivative condition
on its interior
(`TauCeti.lt_and_lt_of_hasDerivAt_of_mul_pos`).

Comparing the slopes of two curves leaving a common point with the same right derivative shows
that they do not separate linearly: their distance is `o(s - t)` at parameter `s`.

A negative right derivative at `x` forces nearby values to the right to lie strictly below `f x`.
So an antitone function with negative derivative at `a` takes values close to `f a` only near `a`
(`Antitone.comap_nhds_le_nhds_of_hasDerivAt_neg`), and likewise for a monotone function with
positive derivative (`Monotone.comap_nhds_le_nhds_of_hasDerivAt_pos`).

A curve `c : 𝕜 → X` in a topological vector space whose difference quotients converge at `t` is
continuous at `t`, since `c s - c t = (s - t) • slope c t s` and `s - t → 0`. In a normed space
this is `HasDerivAt.continuousAt`; the statement here needs no norm on `X`, and applies for
instance to curves in spaces of smooth functions or sections with the topology of compact
convergence of all derivatives.

By the mean value inequality, if the derivative of `f` on a convex set stays within `C` of a
vector `v`, then so does every slope of `f` between two distinct points of the set. Applied
uniformly in a parameter, this shows that the difference quotients of a family `f t r` in `t`
converge uniformly in `r` when its derivatives in `t` do.

A real function squeezed between two functions with a common value and a common derivative at a
point has that derivative too: its slopes lie between theirs.

A function vanishing at `0` has derivative `a` at `0` within `s` exactly when `f(t) / t → a` as
`t → 0` within `s \ {0}`; in particular a right derivative `a` gives `f(t) / t → a` as `t → 0⁺`.

If `f d + q = 0` near `x`, where `f` vanishes at `x`, `q` has derivative `κ` at `x` and `d` tends
to `a ≠ 0`, then near `x` the slope of `f` is `-(slope of q) / d`, so `f` has derivative `-κ / a`
at `x`.

## Main results

* `HasDerivAtFilter.tendsto_slope_snd_fst`: slopes between two distinct points converge to the
  derivative along a filter of pairs.
* `HasDerivAtFilter.tendsto_slope`: slopes converge to the derivative away from the base point.
* `HasStrictDerivAt.tendsto_slope`: at a point of strict differentiability, slopes between two
  distinct nearby points converge to the derivative.
* `HasDerivAt.tendsto_nsmul_sub_add_div`: `n • (f (x + t / n) - f x)` tends to `t • f'`.
* `HasDerivAt.tendsto_centered_difference_quotient`: `(2 * r)⁻¹ • (f (x + r) - f (x - r))` tends
  to `f'` as `r → 0`.
* `HasDerivWithinAt.eventually_nhdsGT_lt_of_pos`,
  `HasDerivWithinAt.eventually_nhdsLT_lt_of_pos`: a positive right (left) derivative at `a`
  makes `f` larger (smaller) than `f a` just to the right (left) of `a`.
* `HasDerivWithinAt.eventually_nhdsLT_lt_of_neg`: a negative left derivative at `a` makes `f` larger
  than `f a` just to the left of `a`.
* `HasDerivWithinAt.sub_le_of_chord_le`: a function above its chord over `[0, 1]` has right
  derivative at `0` at least the slope of the chord.
* `HasDerivWithinAt.nonpos_of_mul_le_norm_sub`: two curves with the same right derivative at a
  common point do not separate linearly.
* `HasDerivWithinAt.eventually_lt_of_neg`: `f t < f x` eventually for `t` to the right of `x`.
* `TauCeti.continuousAt_of_tendsto_slope`: a curve in a topological vector space whose
  difference quotients converge is continuous, without a norm.
* `TauCeti.hasDerivWithinAt_zero_iff_tendsto_div`: for `f 0 = 0`, the derivative at `0` within
  `s` is the limit of `f(t) / t` within `s \ {0}`.
* `TauCeti.lt_and_lt_of_hasDerivAt_of_mul_pos`: if `f` is continuous on an interval and `b f'` is
  positive on its interior, then `f a < f t` when `b (t - a) > 0` and `f t < f a` when
  `b (t - a) < 0` there.
* `HasDerivWithinAt.tendsto_div_nhdsGT_zero`: `f(t) / t → a` at `0⁺` when `f 0 = 0` and
  `a` is the right derivative at `0`.
* `TauCeti.hasDerivWithinAt_of_le_of_le`: a real function squeezed near `x` between two functions
  that agree with it at `x` and have the same derivative there has that derivative too.
* `TauCeti.hasDerivAt_neg_div_of_mul_add_eq_zero`: if `f d + q = 0` near `x`, with `f x = 0`,
  `q' (x) = κ` and `d → a ≠ 0` at `x`, then `f' (x) = -κ / a`.
* `Convex.norm_slope_sub_le_of_norm_hasDerivWithin_sub_le`: a slope of `f` on a convex set is
  within `C` of `v` when the derivative of `f` there is.
* `TauCeti.tendstoUniformlyOn_slope_of_tendstoUniformlyOn`: if the derivatives `f' t r` of a family
  `f t r` in `t` converge to `f' x r` uniformly in `r ∈ U` as `t → x`, then so do the slopes of
  `t ↦ f t r` at `x`.
-/

public section

open Filter Set Topology

/-- The slopes of a function with a derivative along a filter `L` of pairs converge to that
derivative along `L` restricted to pairs of distinct points. -/
theorem HasDerivAtFilter.tendsto_slope_snd_fst {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [SeparatelyContinuousAdd E]
    [ContinuousSMul 𝕜 E]
    {γ : 𝕜 → E} {v : E} {L : Filter (𝕜 × 𝕜)} (h : HasDerivAtFilter γ v L) :
    Tendsto (fun p : 𝕜 × 𝕜 ↦ slope γ p.2 p.1) (L ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 v) := by
  have hlim := h.hasFDerivAtFilter.isLittleOTVS.tendsto_inv_smul
  have hlim' := (hlim.mono_left (inf_le_left (a := L) (b := 𝓟 {p | p.1 ≠ p.2}))).add_const v
  simp only [zero_add] at hlim'
  refine hlim'.congr' <| eventually_inf_principal.2 <| Eventually.of_forall fun p hp ↦ ?_
  simp [slope_def_module, smul_sub, inv_smul_smul₀ (sub_ne_zero.2 hp)]

/-- The slopes of a function with a derivative along a filter converge to that derivative away
from the base point. -/
theorem HasDerivAtFilter.tendsto_slope {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [SeparatelyContinuousAdd E]
    [ContinuousSMul 𝕜 E]
    {γ : 𝕜 → E} {v : E} {t : 𝕜} {L : Filter 𝕜}
    (h : HasDerivAtFilter γ v (L ×ˢ pure t)) :
    Tendsto (slope γ t) (L ⊓ 𝓟 {t}ᶜ) (𝓝 v) :=
  h.tendsto_slope_snd_fst.comp <| (tendsto_id.prodMk (tendsto_const_pure (b := t))).inf <|
    tendsto_principal_principal.2 fun _ hs ↦ hs

/-- **Slopes at a point of strict differentiability.** If `f` has strict derivative `f'` at `x`,
then the slope of `f` between two distinct points tends to `f'` as both points tend to `x`. For
instance the difference quotients `(f b_k - f a_k) / (b_k - a_k)` of the secant method tend to
`f'` whenever `a_k ≠ b_k` and both sequences tend to `x`. -/
theorem HasStrictDerivAt.tendsto_slope {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [SeparatelyContinuousAdd E]
    [ContinuousSMul 𝕜 E] {f : 𝕜 → E} {f' : E} {x : 𝕜} (h : HasStrictDerivAt f f' x) :
    Tendsto (fun p : 𝕜 × 𝕜 ↦ slope f p.1 p.2) (𝓝 (x, x) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 f') := by
  simpa only [slope_comm f] using HasDerivAtFilter.tendsto_slope_snd_fst h

/-- If `f` has derivative `f'` at `x`, then the rescaled increments `n • (f (x + t / n) - f x)`
tend to `t • f'` as `n → ∞`. -/
theorem HasDerivAt.tendsto_nsmul_sub_add_div {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] [ContinuousSMul ℚ≥0 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [SeparatelyContinuousAdd E]
    [ContinuousSMul 𝕜 E] {f : 𝕜 → E} {f' : E} {x : 𝕜} (hf : HasDerivAt f f' x) (t : 𝕜) :
    Tendsto (fun n : ℕ ↦ n • (f (x + t / n) - f x)) atTop (𝓝 (t • f')) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using tendsto_const_nhds
  have hlim : Tendsto (fun n : ℕ ↦ x + t / n) atTop (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, (eventually_ne_atTop 0).mono fun n hn ↦ ?_⟩
    · simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat t)
    · simp [ht, hn]
  -- `HasDerivAt` and `𝓝[≠] x` are by definition the filter forms used by `tendsto_slope`.
  refine (((HasDerivAtFilter.tendsto_slope hf).comp hlim).const_smul t).congr' ?_
  filter_upwards with n
  simp [slope_def_module, smul_smul, mul_div_cancel₀ _ ht, Nat.cast_smul_eq_nsmul]

/-- If `f` has derivative `f'` at `x`, then the centered difference quotients
`(2 * r)⁻¹ • (f (x + r) - f (x - r))` tend to `f'` as `r → 0`. In characteristic two these
quotients are all zero, so `2 ≠ 0` is needed. -/
theorem HasDerivAt.tendsto_centered_difference_quotient {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NeZero (2 : 𝕜)] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul 𝕜 E] {f : 𝕜 → E} {f' : E} {x : 𝕜} (hf : HasDerivAt f f' x) :
    Tendsto (fun r ↦ (2 * r)⁻¹ • (f (x + r) - f (x - r))) (𝓝[≠] 0) (𝓝 f') := by
  -- `HasDerivAt` and `𝓝[≠] x` are by definition the filter forms used by `tendsto_slope`.
  have hs : Tendsto (slope f x) (𝓝[≠] x) (𝓝 f') := HasDerivAtFilter.tendsto_slope hf
  have ha : Tendsto (fun r ↦ x + r) (𝓝[≠] 0) (𝓝[≠] x) := by
    simp [Tendsto]
  have hb : Tendsto (fun r ↦ x - r) (𝓝[≠] 0) (𝓝[≠] x) := by
    simp [Tendsto]
  have h := ((hs.comp ha).add (hs.comp hb)).const_smul (2⁻¹ : 𝕜)
  rw [← two_smul 𝕜 f', inv_smul_smul₀ (NeZero.ne (2 : 𝕜))] at h
  refine h.congr fun r ↦ ?_
  simp only [Function.comp_apply, slope_def_module, add_sub_cancel_left, sub_sub_cancel_left,
    inv_neg, neg_smul, ← sub_eq_add_neg, ← smul_sub, sub_sub_sub_cancel_right, smul_smul, mul_inv]

/-- If `f : ℝ → ℝ` has positive right derivative at `a`, then `f a < f x` for every `x > a`
close to `a`. -/
theorem HasDerivWithinAt.eventually_nhdsGT_lt_of_pos {f : ℝ → ℝ} {f' a : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi a) a) (hf' : 0 < f') : ∀ᶠ x in 𝓝[>] a, f a < f x := by
  filter_upwards [((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hf).eventually
    (lt_mem_nhds hf'), self_mem_nhdsWithin] with x hx hax
  exact (slope_pos_iff hax).mp hx

/-- If `f : ℝ → ℝ` has positive left derivative at `a`, then `f x < f a` for every `x < a`
close to `a`. -/
theorem HasDerivWithinAt.eventually_nhdsLT_lt_of_pos {f : ℝ → ℝ} {f' a : ℝ}
    (hf : HasDerivWithinAt f f' (Iio a) a) (hf' : 0 < f') : ∀ᶠ x in 𝓝[<] a, f x < f a := by
  filter_upwards [((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp hf).eventually
    (lt_mem_nhds hf'), self_mem_nhdsWithin] with x hx hxa
  exact (slope_pos_iff_gt hxa).mp hx

/-- If `f : ℝ → ℝ` has negative left derivative at `a`, then `f a < f x` for every `x < a`
close to `a`. -/
theorem HasDerivWithinAt.eventually_nhdsLT_lt_of_neg {f : ℝ → ℝ} {f' a : ℝ}
    (hf : HasDerivWithinAt f f' (Iio a) a) (hf' : f' < 0) : ∀ᶠ x in 𝓝[<] a, f a < f x := by
  simpa using hf.neg.eventually_nhdsLT_lt_of_pos (neg_pos.2 hf')

/-- If `g : ℝ → ℝ` lies above its chord over `[0, 1]`, that is, `(1 - t) g(0) + t A ≤ g(t)` for
`t ∈ (0, 1)`, then its right derivative at `0` is at least the slope `A - g(0)` of the chord. -/
theorem HasDerivWithinAt.sub_le_of_chord_le {g : ℝ → ℝ} {g' A : ℝ}
    (hd : HasDerivWithinAt g g' (Ioi 0) 0)
    (hc : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) * g 0 + t * A ≤ g t) : A - g 0 ≤ g' := by
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  rw [slope_def_field, sub_zero, le_div_iff₀ ht.1]
  linarith [hc t ht]

/-- Two curves leaving a common point with the same right derivative do not separate linearly:
if `(s - t) * a ≤ ‖γ₁ s - γ₂ s‖` for all `s > t` close to `t`, then `a ≤ 0`. -/
theorem HasDerivWithinAt.nonpos_of_mul_le_norm_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ₁ γ₂ : ℝ → E} {u : E} {t a : ℝ}
    (h₁ : HasDerivWithinAt γ₁ u (Ioi t) t) (h₂ : HasDerivWithinAt γ₂ u (Ioi t) t)
    (h0 : γ₁ t = γ₂ t) (hle : ∀ᶠ s in 𝓝[>] t, (s - t) * a ≤ ‖γ₁ s - γ₂ s‖) : a ≤ 0 := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp (h₁.sub h₂)
  rw [sub_self] at hslope
  refine ge_of_tendsto (by simpa using hslope.norm) ?_
  filter_upwards [hle, self_mem_nhdsWithin] with s hs (hst : t < s)
  simpa [slope_def_module, h0, norm_smul, abs_of_pos (sub_pos.2 hst),
    le_inv_mul_iff₀ (sub_pos.2 hst)] using hs

namespace TauCeti

/-- A curve in a topological vector space whose difference quotients at `t` converge is
continuous at `t`. -/
theorem continuousAt_of_tendsto_slope {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]
    {c : 𝕜 → X} {c' : X} {t : 𝕜}
    (h : Tendsto (slope c t) (𝓝[≠] t) (𝓝 c')) : ContinuousAt c t := by
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
  have hsub : Tendsto (fun s : 𝕜 ↦ s - t) (𝓝[≠] t) (𝓝 (t - t)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.sub continuous_const).tendsto t)
  have h' := (tendsto_const_nhds (x := c t)).add (hsub.smul h)
  simp only [sub_self, zero_smul, add_zero, sub_smul_slope, vsub_eq_sub, add_sub_cancel] at h'
  exact h'

/-- A function vanishing at `0` has derivative `a` at `0` within `s` if and only if `f(t) / t → a`
as `t → 0` within `s \ {0}`. -/
theorem hasDerivWithinAt_zero_iff_tendsto_div {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} {a : 𝕜} {s : Set 𝕜} (hf0 : f 0 = 0) :
    HasDerivWithinAt f a s 0 ↔ Tendsto (fun t ↦ f t / t) (𝓝[s \ {0}] 0) (𝓝 a) := by
  simp [hasDerivWithinAt_iff_tendsto_slope, slope_fun_def_field, hf0]

/-- If `f` is continuous on an interval `D` and `b f'` is positive on its interior, where `f'` is
the derivative of `f`, then for `a, t ∈ D` we have `f a < f t` when `b (t - a) > 0` and
`f t < f a` when `b (t - a) < 0`. -/
theorem lt_and_lt_of_hasDerivAt_of_mul_pos {D : Set ℝ} {f f' : ℝ → ℝ} {a b t : ℝ}
    (hD : D.OrdConnected) (hc : ContinuousOn f D) (hd : ∀ s ∈ interior D, HasDerivAt f (f' s) s)
    (hpos : ∀ s ∈ interior D, 0 < b * f' s) (ha : a ∈ D) (ht : t ∈ D) :
    (0 < b * (t - a) → f a < f t) ∧ (b * (t - a) < 0 → f t < f a) := by
  have hmono : StrictMonoOn (fun s => b * f s) D := by
    refine strictMonoOn_of_deriv_pos hD.convex (continuousOn_const.mul hc) fun s hs => ?_
    rw [((hd s hs).const_mul b).deriv]
    exact hpos s hs
  have key : t ≠ a → 0 < b * (t - a) * (f t - f a) := by
    intro hta
    rw [show b * (t - a) * (f t - f a) = (t - a) * (b * f t - b * f a) by ring]
    rcases hta.lt_or_gt with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 (hmono ht ha h))
    · exact mul_pos (sub_pos.2 h) (sub_pos.2 (hmono ha ht h))
  refine ⟨fun hbt => ?_, fun hbt => ?_⟩
  · exact sub_pos.1 ((pos_iff_pos_of_mul_pos (key (by rintro rfl; simp at hbt))).1 hbt)
  · exact sub_neg.1 ((neg_iff_neg_of_mul_pos (key (by rintro rfl; simp at hbt))).1 hbt)

/-- If `f s * d s + q s = 0` for `s` near `x`, where `f x = 0`, `q` has derivative `κ` at `x` and
`d` tends to `a ≠ 0` at `x`, then `f` has derivative `-κ / a` at `x`: near `x` the slope of `f`
is `-(slope q x s) / d s`. -/
theorem hasDerivAt_neg_div_of_mul_add_eq_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f d q : 𝕜 → 𝕜} {x κ a : 𝕜}
    (hid : ∀ᶠ s in 𝓝 x, f s * d s + q s = 0) (hf : f x = 0) (hq : HasDerivAt q κ x)
    (hd : Tendsto d (𝓝 x) (𝓝 a)) (ha : a ≠ 0) : HasDerivAt f (-κ / a) x := by
  have hq0 : q x = 0 := by simpa [hf] using hid.self_of_nhds
  refine hasDerivAt_iff_tendsto_slope.2 ((((hasDerivAt_iff_tendsto_slope.1 hq).neg).div
    (hd.mono_left nhdsWithin_le_nhds) ha).congr' ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hid,
    nhdsWithin_le_nhds (hd.eventually_ne ha)] with s hs hsid hds
  have hs : s - x ≠ 0 := sub_ne_zero.2 (mem_compl_singleton_iff.1 hs)
  rw [Pi.div_apply, slope_def_field, slope_def_field, hq0, hf]
  field_simp
  linear_combination -hsid

end TauCeti

/-- A function vanishing at `0` with right derivative `a` there has `f(t) / t → a` as `t → 0⁺`. -/
theorem HasDerivWithinAt.tendsto_div_nhdsGT_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [PartialOrder 𝕜] {f : 𝕜 → 𝕜} {a : 𝕜} (hfa : HasDerivWithinAt f a (Ici 0) 0)
    (hf0 : f 0 = 0) : Tendsto (fun t ↦ f t / t) (𝓝[>] 0) (𝓝 a) := by
  simpa [Ici_sdiff_left] using (TauCeti.hasDerivWithinAt_zero_iff_tendsto_div hf0).1 hfa

/-- A negative right derivative at `x` forces `f t < f x` for all `t > x` sufficiently close
to `x`. -/
theorem HasDerivWithinAt.eventually_lt_of_neg {f : ℝ → ℝ} {a x : ℝ}
    (hf : HasDerivWithinAt f a (Ioi x) x) (ha : a < 0) :
    ∀ᶠ t in 𝓝[>] x, f t < f x := by
  filter_upwards [hf.limsup_slope_le' (lt_irrefl x) ha, self_mem_nhdsWithin]
    with t ht hxt
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hxt), zero_mul] at ht
  exact sub_neg.mp ht

/-- **An antitone function passes close to a value only at nearby points.** If `g : ℝ → ℝ` is
antitone and has negative derivative at `a`, then `g x → g a` forces `x → a`. -/
theorem Antitone.comap_nhds_le_nhds_of_hasDerivAt_neg {g : ℝ → ℝ} {g' a : ℝ} (hg : Antitone g)
    (hd : HasDerivAt g g' a) (hg' : g' < 0) : comap g (𝓝 (g a)) ≤ 𝓝 a := by
  intro S hS
  obtain ⟨c, d, ⟨hca, had⟩, hS⟩ := mem_nhds_iff_exists_Ioo_subset.1 hS
  obtain ⟨t₁, ht₁, hct₁⟩ :=
    ((hd.hasDerivWithinAt.eventually_nhdsLT_lt_of_neg hg').and (Ioo_mem_nhdsLT hca)).exists
  obtain ⟨t₂, ht₂, htd₂⟩ :=
    ((hd.hasDerivWithinAt.eventually_lt_of_neg hg').and (Ioo_mem_nhdsGT had)).exists
  -- A value strictly between `g t₂` and `g t₁` is taken only strictly between `t₁` and `t₂`.
  refine mem_comap.2 ⟨Ioo (g t₂) (g t₁), Ioo_mem_nhds ht₂ ht₁, fun x hx ↦ hS ⟨?_, ?_⟩⟩
  · exact hct₁.1.trans (lt_of_not_ge fun h ↦ hx.2.not_ge (hg h))
  · exact (lt_of_not_ge fun h ↦ hx.1.not_ge (hg h)).trans htd₂.2

/-- **A monotone function passes close to a value only at nearby points.** If `g : ℝ → ℝ` is
monotone and has positive derivative at `a`, then `g x → g a` forces `x → a`. -/
theorem Monotone.comap_nhds_le_nhds_of_hasDerivAt_pos {g : ℝ → ℝ} {g' a : ℝ} (hg : Monotone g)
    (hd : HasDerivAt g g' a) (hg' : 0 < g') : comap g (𝓝 (g a)) ≤ 𝓝 a :=
  ((comap_mono continuous_neg.continuousAt.le_comap).trans_eq comap_comap).trans <|
    hg.neg.comap_nhds_le_nhds_of_hasDerivAt_neg hd.neg (neg_lt_zero.2 hg')

/-- A function bounded above by a differentiable comparison function to the right of `t`,
with equality at `t`, eventually has forward slopes below any strict upper bound on the
comparison function's right derivative. -/
theorem HasDerivWithinAt.eventually_slope_lt_of_eventually_le {g W : ℝ → ℝ} {t d c : ℝ}
    (hd : HasDerivWithinAt g d (Ioi t) t) (ht : W t = g t)
    (hle : ∀ᶠ s in 𝓝[>] t, W s ≤ g s) (hc : d < c) :
    ∀ᶠ s in 𝓝[>] t, slope W t s < c := by
  filter_upwards [hd.limsup_slope_le' (lt_irrefl t) hc, hle, self_mem_nhdsWithin]
    with s hs hws hts
  simp only [slope_def_field] at hs ⊢
  rw [ht]
  exact (div_le_div_of_nonneg_right (sub_le_sub_right hws _)
    (sub_nonneg.mpr hts.le)).trans_lt hs

/-- **Mean value estimate for slopes.** If `f` has derivative `f' s` within a convex set `D` at
every `s ∈ D`, and `f' s` is within `C` of `v` on `D`, then every slope of `f` between two distinct
points of `D` is within `C` of `v`. -/
theorem Convex.norm_slope_sub_le_of_norm_hasDerivWithin_sub_le {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {D : Set 𝕜} (hD : Convex ℝ D) {f f' : 𝕜 → E} {v : E}
    {C : ℝ} (hf : ∀ s ∈ D, HasDerivWithinAt f (f' s) D s) (hC : ∀ s ∈ D, ‖f' s - v‖ ≤ C)
    {a b : 𝕜} (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b) : ‖slope f a b - v‖ ≤ C := by
  -- `s ↦ f s - s • v` has derivative `f' s - v`, of norm at most `C` on `D`
  have h := hD.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ ((hf s hs).sub ((hasDerivWithinAt_id s D).smul_const v)).congr_deriv (by simp))
    hC ha hb
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 (sub_ne_zero.2 hab.symm))
  rw [mul_comm, ← norm_smul, smul_sub, sub_smul_slope, vsub_eq_sub]
  convert h using 2
  simp only [Pi.sub_apply, id, sub_smul]
  abel

namespace TauCeti

open Metric

/-- **Squeeze theorem for derivatives.** If `l ≤ f ≤ u` near `x` within `s`, the three functions
agree at `x`, and `l` and `u` both have derivative `c` at `x` within `s`, then so does `f`. -/
theorem hasDerivWithinAt_of_le_of_le {f l u : ℝ → ℝ} {s : Set ℝ} {x c : ℝ}
    (hl : HasDerivWithinAt l c s x) (hu : HasDerivWithinAt u c s x)
    (hlf : ∀ᶠ y in 𝓝[s] x, l y ≤ f y) (hfu : ∀ᶠ y in 𝓝[s] x, f y ≤ u y)
    (hlx : l x = f x) (hux : u x = f x) : HasDerivWithinAt f c s x := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hl hu ⊢
  have hmono : 𝓝[s \ {x}] x ≤ 𝓝[s] x := nhdsWithin_mono x sdiff_subset
  have hev : ∀ᶠ y in 𝓝[s \ {x}] x, min (slope l x y) (slope u x y) ≤ slope f x y ∧
      slope f x y ≤ max (slope l x y) (slope u x y) := by
    filter_upwards [hmono hlf, hmono hfu, self_mem_nhdsWithin] with y hly hyu hy
    have hyx : y - x ≠ 0 := sub_ne_zero.2 hy.2
    simp only [slope_def_field, hlx, hux]
    rcases hyx.lt_or_gt with hneg | hpos
    · have h1 := div_le_div_of_nonpos_of_le hneg.le (sub_le_sub_right hly (f x))
      have h2 := div_le_div_of_nonpos_of_le hneg.le (sub_le_sub_right hyu (f x))
      exact ⟨(min_le_right _ _).trans h2, h1.trans (le_max_left _ _)⟩
    · have h1 := div_le_div_of_nonneg_right (sub_le_sub_right hly (f x)) hpos.le
      have h2 := div_le_div_of_nonneg_right (sub_le_sub_right hyu (f x)) hpos.le
      exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
  have hmin := hl.min hu
  have hmax := hl.max hu
  rw [min_self] at hmin
  rw [max_self] at hmax
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax (hev.mono fun _ h ↦ h.1)
    (hev.mono fun _ h ↦ h.2)


/-- Let `f t r` depend on a variable `t` with derivative `f' t r` near `x`, and let `f' t`
converge to `f' x` uniformly on `U` as `t → x`. Then the difference quotients
`(t - x)⁻¹ • (f t r - f x r)` converge to `f' x r` uniformly in `r ∈ U` as `t → x`. -/
theorem tendstoUniformlyOn_slope_of_tendstoUniformlyOn {𝕜 α E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f f' : 𝕜 → α → E} {U : Set α} {x : 𝕜} {δ : ℝ}
    (hδ : 0 < δ) (hf : ∀ r ∈ U, ∀ t ∈ ball x δ, HasDerivAt (f · r) (f' t r) t)
    (hf' : TendstoUniformlyOn f' (f' x) (𝓝 x) U) :
    TendstoUniformlyOn (fun t r ↦ slope (f · r) x t) (f' x) (𝓝[≠] x) U := by
  rw [Metric.tendstoUniformlyOn_iff] at hf' ⊢
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := Metric.eventually_nhds_iff_ball.1 (hf' (ε / 2) (half_pos hε))
  have hball : ball x (min δ η) ∈ 𝓝[≠] x :=
    nhdsWithin_le_nhds (ball_mem_nhds x (by positivity))
  filter_upwards [hball, self_mem_nhdsWithin] with t ht htx r hr
  rw [dist_comm, dist_eq_norm]
  -- mean value inequality on `ball x (min δ η)`, where `f' s r` is within `ε / 2` of `f' x r`
  refine ((convex_ball x (min δ η)).norm_slope_sub_le_of_norm_hasDerivWithin_sub_le
    (fun s hs ↦ (hf r hr s (ball_subset_ball (min_le_left δ η) hs)).hasDerivWithinAt)
    (fun s hs ↦ ?_) (mem_ball_self (by positivity)) ht (Ne.symm htx)).trans_lt (half_lt_self hε)
  rw [← dist_eq_norm, dist_comm]
  exact (hηε s (ball_subset_ball (min_le_right δ η) hs) r hr).le

end TauCeti
