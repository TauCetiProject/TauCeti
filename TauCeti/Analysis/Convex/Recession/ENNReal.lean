/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import TauCeti.Analysis.Convex.Recession.Constant
import Mathlib.Order.Filter.ENNReal
import Mathlib.Tactic.FieldSimp
import TauCeti.Topology.Instances.ENNReal.NhdsTop

/-!
# The slope at infinity of a function on `[0, ∞]`

The *slope at infinity* of `f : ℝ≥0∞ → ℝ≥0∞` is the upper limit `f'(∞)` of `f y / y` as `y → ∞`
through finite values, an element of `ℝ≥0∞`. It is the weight that an `f`-divergence
`∫⁻ f (dμ/dν) dν + f'(∞) * μₛ(X)` gives to the part `μₛ` of `μ` singular to `ν`.

For a function which is convex, with weights in `ℝ≥0`, the upper limit is a limit, and `f` grows at
most at the rate `f'(∞)`: `f x ≤ f y + f'(∞) * (x - y)` for `y ≤ x < ∞`. The function `f` may be
infinite at finite points; its slope at infinity is then `∞` as soon as `f` is finite somewhere
below.

Convexity over `ℝ≥0` does not control the value `f ∞` by the finite values: the function equal to
`0` on `[0, ∞)` and to `∞` at `∞` is convex, and its slope at infinity is `0`. The bounds on `f` are
therefore about finite points, and the one which includes `∞` assumes that `f` is continuous there.

The slope at infinity of a real function is `TauCeti.recessionConstant`, with values in `EReal`.
`TauCeti.derivAtTop_eq_toENNReal_recessionConstant` compares the two.

## Main definitions

* `TauCeti.derivAtTop f`: the upper limit of `f y / y` as `y → ∞`, `y ≠ ∞`.

## Main results

* `ConvexOn.tendsto_div_derivAtTop`, `ConvexOn.tendsto_div_sub_derivAtTop`: for a convex `f`,
  `f y / y` and `f y / (y - a)`, for `a ≠ ∞`, tend to the slope at infinity.
* `ConvexOn.tendsto_ofReal_rightDeriv_derivAtTop`: so does the right derivative of the real function
  of `f`, if `f` is finite at large finite points. Without this hypothesis the real function is `0`
  where `f` is infinite, and its right derivative tends to `0` while the slope can be `∞`.
* `ConvexOn.apply_le_add_derivAtTop_mul_sub`, `ConvexOn.apply_add_le_add_derivAtTop_mul`: growth at
  most at the rate of the slope at infinity.
* `ConvexOn.derivAtTop_eq_top`, `ConvexOn.derivAtTop_eq_zero_iff`: the extreme values of the slope.
* `TauCeti.derivAtTop_const_mul`, `ConvexOn.derivAtTop_add`, `TauCeti.derivAtTop_mono`: linearity
  and monotonicity in `f`.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne:
file `Statlib/Divergence/FDiv/DivFunction/DerivAtTop.lean` by Rémy Degenne and Lorenzo Luccioli,
declarations `DivFunction.derivAtTop`, `DivFunction.tendsto_div_sub_nhdsLT_top`,
`DivFunction.le_add_derivAtTop`, `DivFunction.apply_add_le` and the lemmas on sums, multiples and
order. That file is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds). The statements are made here for any convex
function, not only for one that vanishes at `1`, with different proofs.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {f g : ℝ≥0∞ → ℝ≥0∞}

/-- The slope at infinity `f'(∞)` of a function `f : ℝ≥0∞ → ℝ≥0∞`: the upper limit of `f y / y` as
`y → ∞` through finite values. It does not depend on the value `f ∞`. For a convex `f` it is a limit
(`ConvexOn.tendsto_div_derivAtTop`). -/
noncomputable def derivAtTop (f : ℝ≥0∞ → ℝ≥0∞) : ℝ≥0∞ := limsup (fun y ↦ f y / y) (𝓝[<] ∞)

theorem derivAtTop_def (f : ℝ≥0∞ → ℝ≥0∞) :
    derivAtTop f = limsup (fun y ↦ f y / y) (𝓝[<] ∞) :=
  (rfl)

/-- If `f y / y` has a limit as `y → ∞`, this limit is the slope at infinity of `f`. -/
theorem derivAtTop_eq_of_tendsto {L : ℝ≥0∞} (h : Tendsto (fun y ↦ f y / y) (𝓝[<] ∞) (𝓝 L)) :
    derivAtTop f = L :=
  h.limsup_eq

/-- The slope at infinity is monotone in the function. -/
theorem derivAtTop_mono (h : f ≤ᶠ[𝓝[<] ∞] g) : derivAtTop f ≤ derivAtTop g :=
  limsup_le_limsup (h.mono fun y hy ↦ ENNReal.div_le_div_right hy y)

/-- The slope at infinity depends only on the values of the function near `∞`. -/
theorem derivAtTop_congr (h : f =ᶠ[𝓝[<] ∞] g) : derivAtTop f = derivAtTop g :=
  le_antisymm (derivAtTop_mono h.le) (derivAtTop_mono h.symm.le)

@[simp]
theorem derivAtTop_zero : derivAtTop 0 = 0 := derivAtTop_eq_of_tendsto (by simp)

/-- The slope at infinity is homogeneous. -/
theorem derivAtTop_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞) (f : ℝ≥0∞ → ℝ≥0∞) :
    derivAtTop (fun y ↦ c * f y) = c * derivAtTop f := by
  simp only [derivAtTop_def, mul_div_assoc, ENNReal.limsup_const_mul_of_ne_top hc]

/-- If `f` is given for large `x` by a real function `φ`, truncated at `0`, then the slope at
infinity of `f` is that of `φ`, truncated at `0`. -/
theorem derivAtTop_eq_toENNReal_recessionConstant {φ : ℝ → ℝ}
    (h : ∀ᶠ x in atTop, f (ENNReal.ofReal x) = ENNReal.ofReal (φ x)) :
    derivAtTop f = (recessionConstant φ).toENNReal := by
  rw [recessionConstant_def, Monotone.map_limsup_of_continuousAt
    (fun _ _ ↦ EReal.toENNReal_le_toENNReal) _ EReal.continuous_toENNReal.continuousAt,
    derivAtTop_def, ← ENNReal.map_ofReal_atTop, ← limsup_comp]
  refine limsup_congr ?_
  filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
  simp [hx, ENNReal.ofReal_div_of_pos hx0]

end TauCeti

open TauCeti

namespace ConvexOn

variable {f g : ℝ≥0∞ → ℝ≥0∞}

/-- The three-point inequality for a function on `[0, ∞]` which is convex with weights in `ℝ≥0`: at
finite points, the graph of `f` lies below its chords. -/
theorem sub_mul_apply_le (hf : ConvexOn ℝ≥0 univ f) {x y z : ℝ≥0∞} (hyx : y ≤ x) (hxz : x ≤ z)
    (hz : z ≠ ∞) : (z - y) * f x ≤ (z - x) * f y + (x - y) * f z := by
  lift z to ℝ≥0 using hz
  lift x to ℝ≥0 using ne_top_of_le_ne_top ENNReal.coe_ne_top hxz
  lift y to ℝ≥0 using ne_top_of_le_ne_top ENNReal.coe_ne_top hyx
  norm_cast at hyx hxz
  rcases (hyx.trans hxz).eq_or_lt with rfl | hyz
  · simp
  have hd : z - y ≠ 0 := (tsub_pos_of_lt hyz).ne'
  have hsum : (z - x) / (z - y) + (x - y) / (z - y) = 1 := by
    rw [← add_div, tsub_add_tsub_cancel hxz hyx, div_self hd]
  have hx : ((z - x) / (z - y)) • (y : ℝ≥0∞) + ((x - y) / (z - y)) • (z : ℝ≥0∞) = x := by
    simp only [ENNReal.smul_def, smul_eq_mul]
    norm_cast
    rw [← NNReal.coe_inj]
    push_cast [NNReal.coe_sub hxz, NNReal.coe_sub hyx, NNReal.coe_sub hyz.le]
    have : (z : ℝ) - y ≠ 0 := sub_ne_zero.2 (mod_cast hyz.ne')
    field_simp
    ring
  have h := hf.2 (mem_univ (y : ℝ≥0∞)) (mem_univ (z : ℝ≥0∞)) zero_le zero_le hsum
  rw [hx] at h
  calc ((z : ℝ≥0∞) - y) * f x
      ≤ ((z - y : ℝ≥0) : ℝ≥0∞) *
          (((z - x) / (z - y)) • f y + ((x - y) / (z - y)) • f z) := by
        rw [ENNReal.coe_sub]
        gcongr
    _ = (z - x) * f y + (x - y) * f z := by
        simp only [ENNReal.smul_def, smul_eq_mul, mul_add, ← mul_assoc]
        norm_cast
        rw [mul_div_cancel₀ _ hd, mul_div_cancel₀ _ hd]

/-- The growth bound with the lower limit of `f z / z`; the upper limit is then the same. -/
private theorem apply_le_add_liminf_mul_sub (hf : ConvexOn ℝ≥0 univ f) {x y : ℝ≥0∞} (hyx : y ≤ x)
    (hx : x ≠ ∞) : f x ≤ f y + liminf (fun z ↦ f z / z) (𝓝[<] ∞) * (x - y) := by
  set L := liminf (fun z ↦ f z / z) (𝓝[<] ∞)
  rcases hyx.eq_or_lt with rfl | hlt
  · simp
  by_cases hL : L = ∞
  · simp [hL, ENNReal.top_mul (tsub_pos_of_lt hlt).ne']
  have key : ∀ l > L, f x ≤ f y + l * (x - y) := by
    intro l hl
    have hlim : Tendsto (fun z ↦ (z - y) / z * f x) (𝓝[<] ∞) (𝓝 (f x)) := by
      simpa using ENNReal.Tendsto.mul_const (b := f x)
        (ENNReal.tendsto_sub_div_self_nhdsLT_top (ne_top_of_le_ne_top hx hyx)) (Or.inl one_ne_zero)
    refine le_of_tendsto_of_frequently hlim ?_
    refine ((frequently_lt_of_liminf_lt (by isBoundedDefault) hl).and_eventually
      (Ioo_mem_nhdsLT hx.lt_top)).mono ?_
    rintro z ⟨hzl, hxz, hz⟩
    calc (z - y) / z * f x = (z - y) * f x / z := ENNReal.mul_div_right_comm.symm
      _ ≤ ((z - x) * f y + (x - y) * f z) / z := by
        gcongr
        exact hf.sub_mul_apply_le hyx hxz.le hz.ne
      _ = (z - x) / z * f y + f z / z * (x - y) := by
        rw [ENNReal.add_div, ENNReal.mul_div_right_comm, mul_comm (x - y),
          ENNReal.mul_div_right_comm]
      _ ≤ 1 * f y + l * (x - y) := by
        gcongr
        exact ENNReal.div_le_of_le_mul (by simp)
      _ = f y + l * (x - y) := by rw [one_mul]
  have : (𝓝[>] L).NeBot := nhdsGT_neBot_of_exists_gt ⟨∞, lt_top_iff_ne_top.2 hL⟩
  have hlim : Tendsto (fun l ↦ f y + l * (x - y)) (𝓝[>] L) (𝓝 (f y + L * (x - y))) :=
    tendsto_const_nhds.add <| ENNReal.Tendsto.mul_const
      (tendsto_id.mono_left nhdsWithin_le_nhds) (Or.inr (ENNReal.sub_ne_top hx))
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono key)

/-- For a convex `f`, `f y / y` tends to the slope at infinity of `f` as `y → ∞`. -/
theorem tendsto_div_derivAtTop (hf : ConvexOn ℝ≥0 univ f) :
    Tendsto (fun y ↦ f y / y) (𝓝[<] ∞) (𝓝 (derivAtTop f)) := by
  by_cases h : ∃ y, y ≠ ∞ ∧ f y ≠ ∞
  · obtain ⟨y, hy, hfy⟩ := h
    set L := liminf (fun z ↦ f z / z) (𝓝[<] ∞) with hL
    have hlim : Tendsto (fun z ↦ f y / z + L) (𝓝[<] ∞) (𝓝 L) := by
      simpa using ((ENNReal.Tendsto.const_div (tendsto_id (α := ℝ≥0∞) (x := 𝓝 ∞))
        (Or.inr hfy)).mono_left nhdsWithin_le_nhds).add_const L
    have hle : ∀ᶠ z in 𝓝[<] ∞, f z / z ≤ f y / z + L := by
      filter_upwards [Ioo_mem_nhdsLT hy.lt_top] with z hz
      calc f z / z ≤ (f y + L * (z - y)) / z := by
            gcongr
            exact hf.apply_le_add_liminf_mul_sub hz.1.le hz.2.ne
        _ = f y / z + L * ((z - y) / z) := by rw [ENNReal.add_div, mul_div_assoc]
        _ ≤ f y / z + L * 1 := by
            gcongr
            exact ENNReal.div_le_of_le_mul (by simp)
        _ = f y / z + L := by rw [mul_one]
    have hsup : derivAtTop f ≤ L := (limsup_le_limsup hle).trans_eq hlim.limsup_eq
    exact tendsto_of_le_liminf_of_limsup_le (hsup.trans_eq hL) (derivAtTop_def f).ge
  · push Not at h
    have htop : Tendsto (fun y ↦ f y / y) (𝓝[<] ∞) (𝓝 ∞) := by
      refine tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun y hy ↦ ?_)
      simp [h y (ne_of_lt hy), ENNReal.top_div_of_ne_top (ne_of_lt hy)]
    rwa [derivAtTop_eq_of_tendsto htop]

/-- For a convex `f` and any `a ≠ ∞`, `f y / (y - a)` tends to the slope at infinity of `f`. -/
theorem tendsto_div_sub_derivAtTop (hf : ConvexOn ℝ≥0 univ f) {a : ℝ≥0∞} (ha : a ≠ ∞) :
    Tendsto (fun y ↦ f y / (y - a)) (𝓝[<] ∞) (𝓝 (derivAtTop f)) := by
  have h : Tendsto (fun y ↦ f y / y / ((y - a) / y)) (𝓝[<] ∞) (𝓝 (derivAtTop f)) := by
    simpa using ENNReal.Tendsto.div hf.tendsto_div_derivAtTop (Or.inr one_ne_zero)
      (ENNReal.tendsto_sub_div_self_nhdsLT_top ha) (Or.inl ENNReal.one_ne_top)
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ha.lt_top] with y hy
  have hy0 : y ≠ 0 := (bot_le.trans_lt hy.1).ne'
  rw [div_eq_mul_inv, ENNReal.inv_div (Or.inl hy.2.ne) (Or.inl hy0),
    ENNReal.div_mul_div_cancel hy0 hy.2.ne]

/-- A convex function grows at most at the rate of its slope at infinity. -/
theorem apply_le_add_derivAtTop_mul_sub (hf : ConvexOn ℝ≥0 univ f) {x y : ℝ≥0∞} (hyx : y ≤ x)
    (hx : x ≠ ∞) : f x ≤ f y + derivAtTop f * (x - y) := by
  simpa only [hf.tendsto_div_derivAtTop.liminf_eq] using hf.apply_le_add_liminf_mul_sub hyx hx

/-- A convex function grows at most at the rate of its slope at infinity, up to the point `∞` if the
function is continuous there. -/
theorem apply_le_add_derivAtTop_mul_sub_of_continuousAt (hf : ConvexOn ℝ≥0 univ f)
    (hc : ContinuousAt f ∞) {x y : ℝ≥0∞} (hyx : y ≤ x) :
    f x ≤ f y + derivAtTop f * (x - y) := by
  rcases eq_or_ne x ∞ with rfl | hx
  swap
  · exact hf.apply_le_add_derivAtTop_mul_sub hyx hx
  rcases eq_or_ne y ∞ with rfl | hy
  · simp
  rcases eq_or_ne (derivAtTop f) 0 with h0 | h0
  · refine le_of_tendsto (hc.mono_left nhdsWithin_le_nhds : Tendsto f (𝓝[<] ∞) _) ?_
    filter_upwards [Ioo_mem_nhdsLT hy.lt_top] with z hz
    simpa [h0] using hf.apply_le_add_derivAtTop_mul_sub hz.1.le hz.2.ne
  · simp [ENNReal.top_sub hy, ENNReal.mul_top h0]

/-- A convex function grows at most at the rate of its slope at infinity. -/
theorem apply_add_le_add_derivAtTop_mul (hf : ConvexOn ℝ≥0 univ f) {x y : ℝ≥0∞} (hx : x ≠ ∞)
    (hy : y ≠ ∞) : f (x + y) ≤ f x + derivAtTop f * y := by
  simpa [ENNReal.add_sub_cancel_left hx] using
    hf.apply_le_add_derivAtTop_mul_sub (le_self_add : x ≤ x + y) (ENNReal.add_ne_top.2 ⟨hx, hy⟩)

/-- The slope at infinity is additive on convex functions. -/
theorem derivAtTop_add (hf : ConvexOn ℝ≥0 univ f) (hg : ConvexOn ℝ≥0 univ g) :
    derivAtTop (f + g) = derivAtTop f + derivAtTop g := by
  refine derivAtTop_eq_of_tendsto ?_
  simpa only [Pi.add_apply, ENNReal.add_div] using
    hf.tendsto_div_derivAtTop.add hg.tendsto_div_derivAtTop

/-- If a convex function is finite at `y` and infinite at a finite `x ≥ y`, its slope at infinity is
`∞`. -/
theorem derivAtTop_eq_top (hf : ConvexOn ℝ≥0 univ f) {x y : ℝ≥0∞} (hyx : y ≤ x) (hx : x ≠ ∞)
    (hfy : f y ≠ ∞) (hfx : f x = ∞) : derivAtTop f = ∞ := by
  by_contra h
  exact ENNReal.add_ne_top.2 ⟨hfy, ENNReal.mul_ne_top h (ENNReal.sub_ne_top hx)⟩
    (top_le_iff.1 (hfx ▸ hf.apply_le_add_derivAtTop_mul_sub hyx hx))

/-- The slope at infinity of a convex function which is finite at some finite point vanishes if and
only if the function is nonincreasing on `[0, ∞)`. -/
theorem derivAtTop_eq_zero_iff (hf : ConvexOn ℝ≥0 univ f) {y : ℝ≥0∞} (hy : y ≠ ∞)
    (hfy : f y ≠ ∞) : derivAtTop f = 0 ↔ AntitoneOn f (Iio ∞) := by
  refine ⟨fun h x _ z hz hxz ↦ ?_, fun h ↦ derivAtTop_eq_of_tendsto ?_⟩
  · simpa [h] using hf.apply_le_add_derivAtTop_mul_sub hxz hz.ne
  · have hlim : Tendsto (fun z ↦ f y / z) (𝓝[<] ∞) (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_div (tendsto_id (α := ℝ≥0∞) (x := 𝓝 ∞))
        (Or.inr hfy)).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [Ioo_mem_nhdsLT hy.lt_top] with z hz
    exact ENNReal.div_le_div_right (h hy.lt_top hz.2 hz.1.le) z

/-- The real function of a convex function on `[0, ∞]` is convex where the function is finite. -/
private theorem convexOn_toReal_comp_ofReal (hf : ConvexOn ℝ≥0 univ f) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x, a ≤ x → f (ENNReal.ofReal x) ≠ ∞) :
    ConvexOn ℝ (Ici a) fun x ↦ (f (ENNReal.ofReal x)).toReal := by
  refine ⟨convex_Ici a, fun x hx y hy u v hu hv huv ↦ ?_⟩
  lift u to ℝ≥0 using hu
  lift v to ℝ≥0 using hv
  have hxy : ENNReal.ofReal ((u : ℝ) • x + (v : ℝ) • y) =
      u • ENNReal.ofReal x + v • ENNReal.ofReal y := by
    rw [smul_eq_mul, smul_eq_mul, ENNReal.ofReal_add (mul_nonneg u.coe_nonneg (ha.trans hx))
      (mul_nonneg v.coe_nonneg (ha.trans hy)), ENNReal.ofReal_mul u.coe_nonneg,
      ENNReal.ofReal_mul v.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    simp only [ENNReal.smul_def, smul_eq_mul]
  have hle := hf.2 (mem_univ (ENNReal.ofReal x)) (mem_univ (ENNReal.ofReal y)) zero_le
    zero_le (mod_cast huv)
  have hfin (w : ℝ≥0) {z : ℝ} (hz : z ∈ Ici a) : (w : ℝ≥0∞) * f (ENNReal.ofReal z) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (h z hz)
  rw [← hxy] at hle
  simp only [ENNReal.smul_def, smul_eq_mul] at hle
  simpa [ENNReal.toReal_add (hfin u hx) (hfin v hy)] using
    ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin u hx, hfin v hy⟩) hle

/-- If a convex function is finite at large finite points, its right derivative tends to its slope
at infinity. -/
theorem tendsto_ofReal_rightDeriv_derivAtTop (hf : ConvexOn ℝ≥0 univ f)
    (h : ∀ᶠ x in atTop, f (ENNReal.ofReal x) ≠ ∞) :
    Tendsto (fun x ↦ ENNReal.ofReal
      (derivWithin (fun y ↦ (f (ENNReal.ofReal y)).toReal) (Ioi x) x)) atTop
      (𝓝 (derivAtTop f)) := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 0))
  have hconv := hf.convexOn_toReal_comp_ofReal (ha a le_rfl).2 fun x hx ↦ (ha x hx).1
  rw [derivAtTop_eq_toENNReal_recessionConstant
    (h.mono fun x hx ↦ (ENNReal.ofReal_toReal hx).symm)]
  exact (EReal.continuous_toENNReal.tendsto _).comp hconv.tendsto_rightDeriv_recessionConstant

end ConvexOn
