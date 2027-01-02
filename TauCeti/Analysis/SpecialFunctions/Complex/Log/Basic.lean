/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecificLimits.RCLike
import Mathlib.Topology.Bornology.BoundedOperation
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Basic identities for the complex principal logarithm

The real part of `log (x / y)` is always `log ‖x‖ - log ‖y‖`, so the quotient rule
`log (x / y) = log x - log y` for the principal logarithm holds exactly when the corresponding
rule `arg (x / y) = arg x - arg y` holds for the principal argument, that is, when
`arg x - arg y ∈ (-π, π]`.

When `p₀` lies in `Complex.slitPlane`, its argument lies strictly in `(-π, π)`. Multiplying `p₀`
by a perturbation `1 + u x` with `u → 0` shifts the argument by an amount tending to `0`, so the
sum of arguments eventually stays in `(-π, π]` and the principal logarithm splits locally as
`Complex.log (p₀ * (1 + u x)) = Complex.log p₀ + Complex.log (1 + u x)`.

Where `log` is continuous within a set, it maps punctured neighbourhoods to punctured
neighbourhoods. This supports identity theorems after lifting an accumulating set to logarithmic
coordinates, including one-sided approaches to the branch cut.

As `z → ∞`, the real part of `log z` tends to `+∞`, and `log` carries sectors to horizontal strips.
So a limit in the logarithmic coordinate `ζ = log z` pulls back to one in `z`. Conversely, `exp`
carries horizontal strips to sectors as `Re ζ → +∞`, so a limit in `z` pulls back to one in `ζ`.

## Main results

* `Complex.continuousAt_log_iff`: the principal logarithm is continuous exactly on the slit plane.
* `Complex.log_div_eq_sub_log_iff`: `log (x / y) = log x - log y` exactly when
  `arg x - arg y ∈ (-π, π]`.
* `Complex.log_div_of_re_pos`: if `0 < x.re` and `0 < y.re`, then `log (x / y) = log x - log y`.
* `Complex.log_mul_of_re_pos`: if `0 < x.re` and `0 < y.re`, then `log (x * y) = log x + log y`;
  for example `log (1 + z ^ 2) = log (z + I) + log (z - I)` for `0 < z.re`
  (`Complex.log_one_add_sq_of_re_pos`).
* `Complex.log_sq`: `log (z ^ 2) = 2 * log z` for `-π/2 < arg z ≤ π/2`.
* `Complex.log_div_ofReal`: `log (x / r) = log x - Real.log r` for `x ≠ 0` and `r > 0`.
* `Complex.log_sq_div_two`: `log (z²/2) = 2 log z − log 2` for `z ≠ 0` with `−π/2 < arg z ≤ π/2`.
* `Complex.log_ofReal_mul_exp_mul_I`: `log (r e^{iθ}) = Real.log r + θ i` for `r > 0` and
  `-π < θ ≤ π`.
* `Complex.log_neg_eq_log_sub_pi_mul_I_iff`: `log (-z) = log z - π I` exactly when `z` lies in
  the open upper half-plane or on the negative real axis.
* `Real.re_log_one_sub_exp_ofReal_mul_I` gives the real part of the logarithm of a chord from
  `1` using `Complex.norm_exp_I_mul_ofReal_sub_one`.
* `Complex.eq_mul_one_add_cexp_neg_log_mul_sub_one`: scalar reconstruction
  `y = p₀ * (1 + (exp (-log p₀) * y - 1))` for `p₀ ≠ 0`.
* `Complex.exp_neg_natCast_mul_log_mul_pow`: `exp (-(n * log z)) * z ^ n = 1` for `z ≠ 0`, the
  cancellation of `z ^ (-n)` against `z ^ n` written through the logarithm.
* `Complex.eventually_log_mul_one_add`: for `p₀ ∈ Complex.slitPlane` and `u → 0` along a filter,
  eventually `Complex.log (p₀ * (1 + u x)) = Complex.log p₀ + Complex.log (1 + u x)`.
* `Complex.tendsto_log_nhdsWithin_inter_compl`: continuity within a set gives convergence of
  `log` from punctured neighbourhoods to punctured neighbourhoods.
* `Complex.tendsto_log_cobounded`: `Re (log z) → +∞` as `z → ∞`.
* `Complex.tendsto_re_log_add_ofReal_atTop`, `Complex.tendsto_im_log_add_ofReal_atTop`: along a
  horizontal ray `z + t`, `t → +∞`, the real part of `log` tends to `+∞` and its imaginary part
  tends to `0`.
* `Complex.tendsto_log_cobounded_strip`: as `z → ∞`, `log z` also stays in every strip
  `|Im ζ| ≤ β` with `π ≤ β`.
* `Real.tendsto_ofReal_add_ofReal_mul_log_cobounded_sector`: for `r > 0`, as `z → ∞` in the
  sector `|r arg z + θ| ≤ β`, `c + r log z` stays in the strip `|Im ζ + θ| ≤ β` and its real part
  tends to `+∞`.
* `Complex.tendsto_log_cobounded_sector`: as `z → ∞` in the sector `|arg z + θ| ≤ β`, `log z` stays
  in the strip `|Im ζ + θ| ≤ β` and `Re (log z) → +∞`.
* `Complex.tendsto_exp_add_mul_I_cobounded_sector`: as `Re ζ → +∞` in the strip
  `|Im ζ + θ| ≤ β`, `exp (ζ + iθ)` tends to infinity in the sector `|arg z| ≤ β`.
-/

public section

open Bornology Filter Topology
open scoped Real

namespace Complex

/-- The principal logarithm of `iz` is `log z + πi/2` for `z ≠ 0` with `arg z ≤ π/2`. -/
theorem log_I_mul {z : ℂ} (hz : z ≠ 0) (harg : arg z ≤ π / 2) :
    log (I * z) = log z + π / 2 * I := by
  rw [log_mul I_ne_zero hz ⟨by rw [arg_I]; linarith [neg_pi_lt_arg z], by rw [arg_I]; linarith⟩,
    log_I, add_comm]

/-- The principal logarithm of `−iz` is `log z − πi/2` for `z ≠ 0` with `−π/2 < arg z`. -/
theorem log_neg_I_mul {z : ℂ} (hz : z ≠ 0) (harg : -(π / 2) < arg z) :
    log (-I * z) = log z - π / 2 * I := by
  rw [log_mul (neg_ne_zero.2 I_ne_zero) hz
    ⟨by rw [arg_neg_I]; linarith, by rw [arg_neg_I]; linarith [arg_le_pi z, Real.pi_pos]⟩,
    log_neg_I]
  ring

/-- `e^{log z + πi/2} = iz` for `z ≠ 0`. -/
theorem exp_log_add_pi_div_two_mul_I {z : ℂ} (hz : z ≠ 0) :
    exp (log z + π / 2 * I) = I * z := by
  rw [exp_add, exp_log hz, exp_pi_div_two_mul_I, mul_comm]

/-- `e^{log z − πi/2} = −iz` for `z ≠ 0`. -/
theorem exp_log_sub_pi_div_two_mul_I {z : ℂ} (hz : z ≠ 0) :
    exp (log z - π / 2 * I) = -I * z := by
  rw [exp_sub, exp_log hz, exp_pi_div_two_mul_I, div_I]
  ring

/-- The principal logarithm is continuous exactly off the nonpositive real axis. -/
theorem continuousAt_log_iff {z : ℂ} : ContinuousAt log z ↔ z ∈ slitPlane := by
  refine ⟨fun h ↦ mem_slitPlane_iff_arg.mpr ⟨?_, ?_⟩, continuousAt_clog⟩
  · intro hπ
    obtain ⟨hre, him⟩ := arg_eq_pi_iff.mp hπ
    have : NeBot (𝓝[{w : ℂ | w.im < 0}] z) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_setOfPred_im_lt]
      exact him.le
    have ha : ContinuousAt arg z :=
      (continuous_im.continuousAt.comp h).congr (Eventually.of_forall log_im)
    have he := tendsto_nhds_unique ha.continuousWithinAt.tendsto
      (tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him)
    linarith [Real.pi_pos]
  · rintro rfl
    have hr : ContinuousAt Real.log 0 :=
      (continuous_re.continuousAt.comp
        (h.comp_of_eq continuous_ofReal.continuousAt ofReal_zero)).congr
          (Eventually.of_forall log_ofReal_re)
    exact Real.continuousAt_log_iff.mp hr rfl

/-- The principal logarithm of a quotient is the difference of the principal logarithms exactly
when the difference of the arguments lies in `(-π, π]`. -/
theorem log_div_eq_sub_log_iff {x y : ℂ} (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) :
    log (x / y) = log x - log y ↔ arg x - arg y ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [← arg_div_eq_sub_arg_iff hx₀ hy₀, Complex.ext_iff]
  simp only [log_re, log_im, norm_div, sub_re, sub_im,
    Real.log_div (norm_ne_zero_iff.mpr hx₀) (norm_ne_zero_iff.mpr hy₀), true_and]

/-- The principal logarithm of the quotient of two points of the open right half-plane is the
difference of their principal logarithms. -/
theorem log_div_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    log (x / y) = log x - log y := by
  have hx₀ : x ≠ 0 := fun h ↦ hx.ne' (by rw [h, zero_re])
  have hy₀ : y ≠ 0 := fun h ↦ hy.ne' (by rw [h, zero_re])
  exact (log_div_eq_sub_log_iff hx₀ hy₀).2 <|
    (arg_div_eq_sub_arg_iff hx₀ hy₀).1 (arg_div_of_re_pos hx hy)

/-- The principal logarithm of the product of two points of the open right half-plane is the sum of
their principal logarithms. -/
theorem log_mul_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    log (x * y) = log x + log y := by
  have hx' := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl hx))
  have hy' := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl hy))
  exact log_mul (ne_zero_of_re_pos hx) (ne_zero_of_re_pos hy)
    ⟨by linarith [hx'.1, hy'.1], by linarith [hx'.2, hy'.2]⟩

/-- For `z` in the open right half-plane, the factorization `1 + z² = (z + i)(z - i)` splits the
principal logarithm. -/
theorem log_one_add_sq_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    log (1 + z ^ 2) = log (z + I) + log (z - I) := by
  rw [← log_mul_of_re_pos (by simpa using hz) (by simpa using hz)]
  congr 1
  linear_combination I_sq

/-- The principal logarithm of `-z` is that of `z` minus `π I` exactly when the argument drops by
`π`, that is, when `z` lies in the open upper half-plane or on the negative real axis. -/
theorem log_neg_eq_log_sub_pi_mul_I_iff {z : ℂ} :
    log (-z) = log z - π * I ↔ 0 < z.im ∨ z.im = 0 ∧ z.re < 0 := by
  rw [← arg_neg_eq_arg_sub_pi_iff, Complex.ext_iff]
  simp [log_re, log_im]

/-- On the negative imaginary axis, the principal logarithm has imaginary part `-π / 2`. -/
theorem log_ofReal_mul_neg_I {r : ℝ} (hr : 0 < r) :
    log ((r : ℂ) * (-I)) = Real.log r - π / 2 * I := by
  rw [log_ofReal_mul hr (neg_ne_zero.mpr I_ne_zero), log_neg_I, neg_mul, sub_eq_add_neg]

/-- The point `r e^{iθ}` with `r > 0` and `-π < θ ≤ π` has principal logarithm `log r + θ i`. -/
theorem log_ofReal_mul_exp_mul_I {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioc (-π) π) :
    log (r * exp (θ * I)) = Real.log r + θ * I := by
  rw [log_ofReal_mul hr (exp_ne_zero _), log_exp (by simpa using hθ.1) (by simpa using hθ.2)]

/-- The principal logarithm of a square is twice the principal logarithm for `-π/2 < arg z ≤ π/2`,
the arguments for which `2 arg z` stays in `(-π, π]`. At `z = 0` both sides are `0`. -/
theorem log_sq {z : ℂ} (h₁ : -(π / 2) < arg z) (h₂ : arg z ≤ π / 2) :
    log (z ^ 2) = 2 * log z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have him : (2 * log z).im = 2 * arg z := by simp [log_im]
  have hexp : exp (2 * log z) = z ^ 2 := by rw [two_mul, exp_add, exp_log hz, sq]
  rw [← hexp, log_exp (by rw [him]; linarith) (by rw [him]; linarith)]

/-- Dividing a nonzero complex number by a positive real number subtracts the real logarithm from
its principal logarithm. -/
theorem log_div_ofReal {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : x ≠ 0) :
    log (x / r) = log x - Real.log r := by
  rw [div_eq_mul_inv, ← ofReal_inv, log_mul_ofReal _ (inv_pos.2 hr) _ hx, Real.log_inv, ofReal_neg,
    neg_add_eq_sub]

/-- For `z ≠ 0` with `−π/2 < arg z ≤ π/2`, the principal logarithm of `z²/2` is
`2 log z − log 2`. -/
theorem log_sq_div_two {z : ℂ} (hz : z ≠ 0) (h₁ : -(π / 2) < arg z) (h₂ : arg z ≤ π / 2) :
    log (z ^ 2 / 2) = 2 * log z - log 2 := by
  have h := log_div_ofReal two_pos (pow_ne_zero 2 hz)
  rwa [ofReal_log zero_le_two, ofReal_ofNat, log_sq h₁ h₂] at h

/-- Scalar reconstruction of `y : ℂ` relative to a nonzero base point `p₀ : ℂ`:
`y = p₀ * (1 + (Complex.exp (-Complex.log p₀) * y - 1))`. -/
theorem eq_mul_one_add_cexp_neg_log_mul_sub_one (p₀ : ℂ) (hp₀ : p₀ ≠ 0) (y : ℂ) :
    y = p₀ * (1 + (exp (-log p₀) * y - 1)) := by
  rw [exp_neg, exp_log hp₀]
  field_simp [hp₀]
  ring

/-- `exp (-(n * log z)) * z ^ n = 1` for `z ≠ 0` and `n : ℕ`: `exp (-(n * log z))` is the
inverse of `z ^ n`. -/
theorem exp_neg_natCast_mul_log_mul_pow {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    exp (-(n * log z)) * z ^ n = 1 := by
  rw [exp_neg, exp_natCast_mul, exp_log hz, inv_mul_cancel₀ (pow_ne_zero _ hz)]

/-- Local branch law for the principal complex logarithm: when `p₀ ∈ Complex.slitPlane` and
`u → 0` along `l`, eventually
`Complex.log (p₀ * (1 + u x)) = Complex.log p₀ + Complex.log (1 + u x)`. -/
theorem eventually_log_mul_one_add {α : Type*} {l : Filter α} (p₀ : ℂ)
    (hp₀ : p₀ ∈ slitPlane) {u : α → ℂ} (hu : Tendsto u l (𝓝 0)) :
    ∀ᶠ x in l, log (p₀ * (1 + u x)) = log p₀ + log (1 + u x) := by
  have harg_ne : p₀.arg ≠ π := (mem_slitPlane_iff_arg.mp hp₀).1
  have hp₀_ne : p₀ ≠ 0 := (mem_slitPlane_iff_arg.mp hp₀).2
  have harg_lt : p₀.arg < π := lt_of_le_of_ne (arg_le_pi p₀) harg_ne
  have harg_gt : -π < p₀.arg := neg_pi_lt_arg p₀
  set ε : ℝ := min (π - p₀.arg) (p₀.arg + π)
  have hε : 0 < ε := lt_min (sub_pos.mpr harg_lt) (by linarith)
  have h1u : Tendsto (fun x => 1 + u x) l (𝓝 (1 : ℂ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hu
  have harg1u : Tendsto (fun x => (1 + u x).arg) l (𝓝 0) := by
    simpa only [arg_one, Function.comp_def] using
      (continuousAt_arg one_mem_slitPlane).tendsto.comp h1u
  filter_upwards [h1u.eventually_ne one_ne_zero, harg1u.eventually (Metric.ball_mem_nhds 0 hε)]
    with x hxne hxarg
  rw [log_mul_eq_add_log_iff hp₀_ne hxne]
  rw [Real.dist_eq, sub_zero, abs_lt] at hxarg
  have hε1 : ε ≤ π - p₀.arg := min_le_left _ _
  have hε2 : ε ≤ p₀.arg + π := min_le_right _ _
  exact ⟨by linarith, by linarith⟩

open Set in
/-- Where `log` is continuous within `S` at `z₀`, it maps `S ∖ {z₀}` near `z₀` to points near
`log z₀` other than `log z₀`, since `exp ∘ log` is the identity on nonzero numbers. -/
theorem tendsto_log_nhdsWithin_inter_compl {z₀ : ℂ} {S : Set ℂ}
    (hS : ContinuousWithinAt log S z₀) : Tendsto log (𝓝[S ∩ {z₀}ᶜ] z₀) (𝓝[≠] (log z₀)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(hS.mono inter_subset_left).tendsto, ?_⟩
  -- near `z₀` and off it, `z` avoids every given point, in particular `0` and `exp (log z₀)`
  have hne (w : ℂ) : ∀ᶠ z in 𝓝[S ∩ {z₀}ᶜ] z₀, z ≠ w := by
    rcases eq_or_ne w z₀ with rfl | hw
    · exact eventually_nhdsWithin_of_forall fun z hz => mem_compl_singleton_iff.1 hz.2
    · exact eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hw.symm)
  filter_upwards [hne 0, hne (exp (log z₀))] with z hz0 hz
  exact mem_compl_singleton_iff.2 fun hlog => hz (by rw [← hlog, exp_log hz0])

/-- The real part of `log z` tends to `+∞` as `z → ∞`. -/
theorem tendsto_log_cobounded : Tendsto log (cobounded ℂ) (comap re atTop) := by
  rw [← comap_exp_cobounded, tendsto_comap_iff]
  exact tendsto_id.congr' ((eventually_ne_cobounded 0).mono fun z hz => (exp_log hz).symm)

/-- The real part of `log (z + t)` tends to `+∞` as `t → +∞`. -/
theorem tendsto_re_log_add_ofReal_atTop (z : ℂ) :
    Tendsto (fun t : ℝ ↦ (log (z + t)).re) atTop atTop := by
  have h : Tendsto (fun t : ℝ ↦ z + t) atTop (cobounded ℂ) :=
    (tendsto_const_add_cobounded z).comp (RCLike.tendsto_ofReal_atTop_cobounded ℂ)
  exact tendsto_comap_iff.1 (tendsto_log_cobounded.comp h)

/-- The imaginary part of `log (z + t)` tends to `0` as `t → +∞`. -/
theorem tendsto_im_log_add_ofReal_atTop (z : ℂ) :
    Tendsto (fun t : ℝ ↦ (log (z + t)).im) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ ↦ 1 + z * ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa using (((continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).const_mul
      z).const_add 1
  simp only [log_im]
  rw [← arg_one]
  refine tendsto_arg_of_tendsto_ofReal_mul (c := fun t ↦ t⁻¹) one_mem_slitPlane
    ((eventually_gt_atTop 0).mono fun _ ht ↦ inv_pos.mpr ht) (h.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  rw [ofReal_inv]
  field_simp
  ring

/-- As `z → ∞` without restriction, `log z` tends to `∞` in every strip `|Im ζ| ≤ β` with
`π ≤ β`. -/
theorem tendsto_log_cobounded_strip {β : ℝ} (hβ : π ≤ β) :
    Tendsto log (cobounded ℂ) (comap re atTop ⊓ 𝓟 {ζ | |ζ.im| ≤ β}) :=
  tendsto_inf.2 ⟨tendsto_log_cobounded, tendsto_principal.2 <| .of_forall fun z => by
    rw [Set.mem_ofPred_eq, log_im]
    exact (abs_arg_le_pi z).trans hβ⟩

/-- For real `c` and `r > 0`, the map `z ↦ c + r log z`, a logarithm of `e^c z^r`, carries the
sector `|r arg z + θ| ≤ β` at infinity to the strip `|Im ζ + θ| ≤ β` as `Re ζ → ∞`. -/
theorem _root_.Real.tendsto_ofReal_add_ofReal_mul_log_cobounded_sector (c : ℝ) {r : ℝ}
    (hr : 0 < r) (θ β : ℝ) :
    Tendsto (fun z => (c + r * log z : ℂ)) (cobounded ℂ ⊓ 𝓟 {z | |r * arg z + θ| ≤ β})
      (comap re atTop ⊓ 𝓟 {ζ | |ζ.im + θ| ≤ β}) := by
  refine Tendsto.inf (tendsto_comap_iff.2 ?_) (tendsto_principal_principal.2 fun z hz => ?_)
  · refine (tendsto_atTop_add_const_left _ c
      ((tendsto_comap_iff.1 tendsto_log_cobounded).const_mul_atTop hr)).congr fun z => ?_
    simp
  · simpa [log_im] using hz

/-- The logarithm carries the sector `|arg z + θ| ≤ β` at infinity to the strip
`|Im ζ + θ| ≤ β` as `Re ζ → ∞`. -/
theorem tendsto_log_cobounded_sector (θ β : ℝ) :
    Tendsto log (cobounded ℂ ⊓ 𝓟 {z | |arg z + θ| ≤ β})
      (comap re atTop ⊓ 𝓟 {ζ | |ζ.im + θ| ≤ β}) := by
  simpa using Real.tendsto_ofReal_add_ofReal_mul_log_cobounded_sector 0 one_pos θ β

/-- The map `ζ ↦ exp (ζ + iθ)` carries the strip `|Im ζ + θ| ≤ β` as `Re ζ → ∞` to the sector
`|arg z| ≤ β` at infinity. For `β ≥ π` the sector is the whole plane. -/
theorem tendsto_exp_add_mul_I_cobounded_sector (θ β : ℝ) :
    Tendsto (fun ζ : ℂ => exp (ζ + θ * I)) (comap re atTop ⊓ 𝓟 {ζ | |ζ.im + θ| ≤ β})
      (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ β}) := by
  refine Tendsto.inf (tendsto_exp_comap_re_atTop.comp (tendsto_comap_iff.2 ?_))
    (tendsto_principal_principal.2 fun ζ (hζ : |ζ.im + θ| ≤ β) => ?_)
  · simpa [Function.comp_def] using tendsto_comap (f := re) (x := atTop)
  · rcases lt_or_ge β π with hβ | hβ
    · have him : (ζ + θ * I).im = ζ.im + θ := by simp
      have := abs_le.1 hζ
      rwa [Set.mem_ofPred_eq, ← log_im, log_exp (by linarith) (by linarith), him]
    · exact (abs_arg_le_pi _).trans hβ

end Complex

namespace Real

/-- For any real angle `θ`, the real part of `log (1 - exp (θ i))` is the logarithm of the
chord length `|2 * sin (θ / 2)|`. The absolute value may be omitted by `Real.log_abs`.
The identity includes the zero chord because `Real.log 0 = 0`. -/
theorem re_log_one_sub_exp_ofReal_mul_I (θ : ℝ) :
    (Complex.log (1 - Complex.exp (θ * Complex.I))).re = log (2 * sin (θ / 2)) := by
  rw [Complex.log_re, norm_sub_rev, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, log_abs]

end Real
