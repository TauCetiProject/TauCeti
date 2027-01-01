/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
import TauCeti.Topology.Algebra.Order.Floor

/-!
# Periodization in the second variable and by `round`

For a map `h : X × ℝ → W`, the periodization `TauCeti.periodizeSnd h` is the sum
`(x, t) ↦ Σₖ h (x, t + k)` of the integer translates of `h` in the second variable
(`TauCeti.periodizeSnd_apply`). It has period one in `t` (`TauCeti.periodizeSnd_add_one`).

When `h` is supported in a band `X × (a, b)`, near every point only finitely many translates are
nonzero (`TauCeti.periodizeSnd_eq_sum`), so the periodization of a `C^n` map is `C^n`
(`TauCeti.contDiff_periodizeSnd`). For `h` supported in `X × (-1, 2)`, on `X × [0, 1]` only the
translates by `-1`, `0` and `1` contribute (`TauCeti.periodizeSnd_eq_of_mem_Icc`).

A `C^n` map which already has period one in the second variable over a set `s` of first
coordinates agrees on `s × ℝ` with a `C^n` map of period one everywhere
(`TauCeti.exists_contDiff_eqOn_prod_univ_of_periodic`): periodize its product with a cutoff whose
integer translates sum to one.

Periodizing by `fract` instead (`TauCeti.apply_fract_snd_eventuallyEq`) needs a map that is already
periodic near the seam; summing translates produces periodic maps from arbitrary ones supported in
a band, for instance from mollifications of sections of the strip. The two agree for a map with
closed support in `X × (0, 1)`, so `(x, t) ↦ h (x, fract t)` is then `C^n` when `h` is
(`TauCeti.contDiff_comp_fract_snd`).

A function `g : ℝ → W` vanishing off `(-r, r)` with `r < 1 / 2` is periodized without sums as
`x ↦ g (x - round x)`, which has period one for any `g` (`TauCeti.periodic_comp_sub_round`).
Near each `x₀` this is the translate `x ↦ g (x - round x₀)`
(`TauCeti.comp_sub_round_eventuallyEq`), so it is `C^n` when `g` is
(`TauCeti.contDiff_comp_sub_round`), and its derivative at `x₀` is that of `g` at
`x₀ - round x₀` (`TauCeti.hasDerivAt_comp_sub_round`).

Rescaled to period `d > 0`, this is the `d`-periodic extension `t ↦ Y (toIcoMod hd 0 t)` of
`Y : ℝ → W` from `[0, d)`, which agrees with `Y` on `[0, d]` when `Y d = Y 0`
(`TauCeti.comp_toIcoMod_eq_of_mem_Icc`). For maps vanishing near the ends of `[0, d]` it is
locally a translate, uniformly over a family (`TauCeti.comp_toIcoMod_eventuallyEq`), so it
preserves joint continuity of a family (`TauCeti.continuous_uncurry_comp_toIcoMod`) and `C^n`
smoothness (`TauCeti.contDiff_comp_toIcoMod`).
-/

public section

noncomputable section

open Set Filter
open scoped Topology

namespace TauCeti

variable {X W : Type*} [AddCommMonoid W] [TopologicalSpace W]

/-- The periodization `z ↦ Σₖ h(z.1, z.2 + k)` of a map on `X × ℝ` in the second variable. -/
def periodizeSnd (h : X × ℝ → W) (z : X × ℝ) : W :=
  ∑' k : ℤ, h (z.1, z.2 + k)

/-- The periodization is the sum of the integer translates in the second variable. -/
theorem periodizeSnd_apply (h : X × ℝ → W) (z : X × ℝ) :
    periodizeSnd h z = ∑' k : ℤ, h (z.1, z.2 + k) := by
  rw [periodizeSnd]

/-- The periodization has period one in the second variable. -/
theorem periodizeSnd_add_one (h : X × ℝ → W) (x : X) (t : ℝ) :
    periodizeSnd h (x, t + 1) = periodizeSnd h (x, t) := by
  have := (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ ↦ h (x, t + k))
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one] at this
  rw [periodizeSnd, periodizeSnd, ← this]
  exact tsum_congr fun k ↦ by rw [add_assoc, add_comm (1 : ℝ)]

/-- Near a point with second coordinate `t₀`, the periodization of a map supported in the band
`X × (a, b)` is a sum over a fixed finite set of translates. -/
theorem periodizeSnd_eq_sum {h : X × ℝ → W} {a b : ℝ} (hh : ∀ z, h z ≠ 0 → z.2 ∈ Ioo a b)
    {t₀ : ℝ} {z : X × ℝ} (hz : |z.2 - t₀| < 1) :
    periodizeSnd h z = ∑ k ∈ Finset.Ioo ⌊a - 1 - t₀⌋ ⌈b + 1 - t₀⌉, h (z.1, z.2 + k) := by
  refine tsum_eq_sum fun k hk ↦ ?_
  by_contra hne
  obtain ⟨h₁, h₂⟩ := hh _ hne
  obtain ⟨hz₁, hz₂⟩ := abs_lt.1 hz
  have hfl := Int.floor_le (a - 1 - t₀)
  have hce := Int.le_ceil (b + 1 - t₀)
  refine hk (Finset.mem_Ioo.2 ⟨?_, ?_⟩)
  · exact_mod_cast (show ((⌊a - 1 - t₀⌋ : ℤ) : ℝ) < k by simp only at h₁; linarith)
  · exact_mod_cast (show (k : ℝ) < ⌈b + 1 - t₀⌉ by simp only at h₂; linarith)

/-- On `X × [0, 1]`, the periodization of a map supported in `X × (-1, 2)` only sees the map and
its two translates by `±1` in the second variable. -/
theorem periodizeSnd_eq_of_mem_Icc {h : X × ℝ → W}
    (hh : ∀ z, h z ≠ 0 → z.2 ∈ Ioo (-1 : ℝ) 2) {x : X} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    periodizeSnd h (x, t) = h (x, t + 1) + h (x, t) + h (x, t - 1) := by
  rw [periodizeSnd, tsum_eq_sum (s := {1, 0, -1}) fun k hk ↦ ?_]
  · simp [add_assoc, sub_eq_add_neg]
  by_contra hne
  obtain ⟨h₁, h₂⟩ := hh _ hne
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rcases (by omega : k ≤ -2 ∨ 2 ≤ k) with hk' | hk'
  · have : (k : ℝ) ≤ -2 := by exact_mod_cast hk'
    simp only at h₁
    linarith [ht.2]
  · have : (2 : ℝ) ≤ k := by exact_mod_cast hk'
    simp only at h₂
    linarith [ht.1]

/-- The periodization of a `C^n` map supported in a band `E × (a, b)` is `C^n`. -/
theorem contDiff_periodizeSnd {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {n : WithTop ℕ∞} {h : E × ℝ → W} {a b : ℝ}
    (hc : ContDiff ℝ n h) (hh : ∀ z, h z ≠ 0 → z.2 ∈ Ioo a b) :
    ContDiff ℝ n (periodizeSnd h) := by
  refine contDiff_iff_contDiffAt.2 fun z₀ ↦ ?_
  have hev : periodizeSnd h =ᶠ[nhds z₀]
      fun z ↦ ∑ k ∈ Finset.Ioo ⌊a - 1 - z₀.2⌋ ⌈b + 1 - z₀.2⌉, h (z.1, z.2 + k) := by
    filter_upwards [Metric.ball_mem_nhds z₀ one_pos] with z hz
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] at hz
    exact periodizeSnd_eq_sum hh ((le_max_right _ _).trans_lt hz)
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact (ContDiff.sum fun k _ ↦
    hc.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))).contDiffAt

/-- **Periodization by the fractional part.** A `C^n` map `h` whose closed support lies in
`E × (0, 1)`, read through the fractional part of its second variable, is `C^n`. -/
theorem contDiff_comp_fract_snd {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {n : WithTop ℕ∞} {h : E × ℝ → W}
    (hc : ContDiff ℝ n h) (hh : tsupport h ⊆ univ ×ˢ Ioo (0 : ℝ) 1) :
    ContDiff ℝ n fun z : E × ℝ ↦ h (z.1, Int.fract z.2) := by
  -- After an integer translation, the second coordinate of the point lies in `[0, 1)`.
  suffices H : ∀ z : E × ℝ, z.2 ∈ Ico (0 : ℝ) 1 →
      ContDiffAt ℝ n (fun w : E × ℝ ↦ h (w.1, Int.fract w.2)) z from
    contDiff_iff_contDiffAt.2 fun z ↦ by
      simpa [Function.comp_def] using (H (z.1, z.2 - ⌊z.2⌋)
        ⟨Int.fract_nonneg z.2, Int.fract_lt_one z.2⟩).comp z
          (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffAt
  rintro ⟨x, t⟩ ⟨ht₀, ht₁⟩
  rcases ht₀.eq_or_lt with rfl | ht₀
  · -- Near `(x, 0)` the fractional part is close to `0` or to `1`, where `h` vanishes.
    have hev {s : ℝ} (hs : s ∉ Ioo (0 : ℝ) 1) : ∀ᶠ w in 𝓝 (x, s), h w = 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 fun hx ↦ hs (hh hx).2)
    have hshift : Tendsto (fun w : E × ℝ ↦ (w.1, w.2 + 1)) (𝓝 (x, 0)) (𝓝 (x, 1)) :=
      (by fun_prop : Continuous fun w : E × ℝ ↦ (w.1, w.2 + 1)).tendsto' _ _ (by simp)
    refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    filter_upwards [hev (s := 0) (by simp), hshift.eventually (hev (s := 1) (by simp)),
      (isOpen_Ioo.preimage continuous_snd).mem_nhds
        (show ((x, 0) : E × ℝ).2 ∈ Ioo (-1 : ℝ) 1 by simp)] with w h₀ h₁ hw
    rcases le_or_gt 0 w.2 with hw₀ | hw₀
    · rwa [Int.fract_eq_self.2 ⟨hw₀, hw.2⟩]
    · rwa [← Int.fract_add_one, Int.fract_eq_self.2 ⟨by linarith [hw.1], by linarith⟩]
  · exact hc.contDiffAt.congr_of_eventuallyEq (apply_fract_snd_eventuallyEq_self ⟨ht₀, ht₁⟩)

/-- **Periodic extension.** A `C^n` map `h` with period one in the second variable over a set `s`
of first coordinates agrees on `s × ℝ` with a `C^n` map of period one in the second variable
everywhere. -/
theorem exists_contDiff_eqOn_prod_univ_of_periodic {E W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ∞} {h : E × ℝ → W}
    (hc : ContDiff ℝ n h) {s : Set E} (hs : ∀ x ∈ s, Function.Periodic (fun t ↦ h (x, t)) 1) :
    ∃ g : E × ℝ → W, ContDiff ℝ n g ∧ EqOn g h (s ×ˢ univ) ∧
      ∀ x, Function.Periodic (fun t ↦ g (x, t)) 1 := by
  set k : E × ℝ → W := fun z ↦ latticeBump₁ z.2 • h z
  have hk : ∀ z, k z ≠ 0 → z.2 ∈ Ioo (-1 : ℝ) 1 := fun z hz ↦
    abs_lt.1 (abs_lt_one_of_latticeBump₁_ne_zero (left_ne_zero_of_smul hz))
  refine ⟨periodizeSnd k, contDiff_periodizeSnd ((contDiff_latticeBump₁.comp contDiff_snd).smul hc)
    hk, ?_, periodizeSnd_add_one k⟩
  rintro ⟨x, t⟩ ⟨hx, -⟩
  -- Over `x ∈ s` every translate `h (x, t + j)` is `h (x, t)`, and the bumps sum to one.
  have hsum : HasSum (fun j : ℤ ↦ latticeBump₁ (t + j)) 1 := by
    simpa [Function.comp_def] using (Equiv.neg ℤ).hasSum_iff.2 (hasSum_latticeBump₁_sub t)
  have hj (j : ℤ) : h (x, t + j) = h (x, t) := by simpa using (hs x hx).int_mul j t
  rw [periodizeSnd_apply]
  simp only [k, hj]
  rw [(hsum.smul_const (h (x, t))).tsum_eq, one_smul]

/-! ### Periodizing by `round` -/

section Round

variable {r : ℝ}

/-- The periodization `x ↦ g (x - round x)` has period one, for any `g`. -/
theorem periodic_comp_sub_round {Y : Type*} (g : ℝ → Y) :
    Function.Periodic (fun x ↦ g (x - round x)) 1 :=
  fun x ↦ by simp [round_add_one]

/-- If `g` vanishes off `(-r, r)` with `r < 1 / 2`, then near each `x₀` the periodization
`x ↦ g (x - round x)` agrees with the translate `x ↦ g (x - round x₀)`. -/
theorem comp_sub_round_eventuallyEq {Y : Type*} [Zero Y] {g : ℝ → Y} (hr : r < 1 / 2)
    (hg : ∀ u, r ≤ |u| → g u = 0) (x₀ : ℝ) :
    (fun x ↦ g (x - round x)) =ᶠ[𝓝 x₀] fun x ↦ g (x - round x₀) := by
  filter_upwards [Metric.ball_mem_nhds x₀ (sub_pos.2 hr)] with x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  by_cases hround : round x = round x₀
  · simp [hround]
  -- Otherwise `x` is close to a half-integer, where both expressions vanish.
  have h₀ : (1 : ℝ) ≤ |(round x : ℝ) - round x₀| := by
    have : (1 : ℤ) ≤ |round x - round x₀| := Int.one_le_abs (sub_ne_zero.2 hround)
    exact_mod_cast this
  have h₁ := abs_sub_round x
  have h₂ := abs_sub_round x₀
  have h₃ := abs_sub_le (round x : ℝ) x (round x₀)
  have h₄ := abs_sub_le x x₀ (round x₀)
  rw [abs_sub_comm (round x : ℝ) x] at h₃
  rw [hg _ (by linarith), hg _ (by linarith)]

/-- The periodization `x ↦ g (x - round x)` of a `C^n` function `g` vanishing off `(-r, r)`, with
`r < 1 / 2`, is `C^n`. -/
theorem contDiff_comp_sub_round {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : WithTop ℕ∞} {g : ℝ → W} (hgc : ContDiff ℝ n g) (hr : r < 1 / 2)
    (hg : ∀ u, r ≤ |u| → g u = 0) : ContDiff ℝ n fun x ↦ g (x - round x) :=
  contDiff_iff_contDiffAt.2 fun x₀ ↦ (hgc.comp (contDiff_id.sub contDiff_const)).contDiffAt
    |>.congr_of_eventuallyEq (comp_sub_round_eventuallyEq hr hg x₀)

/-- The derivative at `x₀` of the periodization `x ↦ g (x - round x)` of a function `g` vanishing
off `(-r, r)`, with `r < 1 / 2`, is the derivative of `g` at `x₀ - round x₀`. -/
theorem hasDerivAt_comp_sub_round {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : ℝ → W} {g' : W} {x₀ : ℝ} (hgd : HasDerivAt g g' (x₀ - round x₀))
    (hr : r < 1 / 2) (hg : ∀ u, r ≤ |u| → g u = 0) :
    HasDerivAt (fun x ↦ g (x - round x)) g' x₀ :=
  (hgd.comp_sub_const x₀ _).congr_of_eventuallyEq (comp_sub_round_eventuallyEq hr hg x₀)

end Round

/-! ### Periodic extension with period `d` -/

section ToIcoMod

variable {X W : Type*} {d c : ℝ}

/-- Reduction into `[0, d)` is the reduction `x ↦ x - round x` read at `x = t / d - 1 / 2`,
rescaled. -/
private theorem toIcoMod_zero_eq_mul_sub_round (hd : 0 < d) (t : ℝ) :
    toIcoMod hd 0 t = d * (t / d - 1 / 2 - round (t / d - 1 / 2)) + d / 2 := by
  rw [toIcoMod_eq_fract_mul, Int.fract, round_eq, sub_add_cancel]
  ring

/-- If `Y` vanishes on `(-∞, c]` and on `[d - c, ∞)`, then `v ↦ Y (d v + d / 2)` vanishes off
`(-r, r)` for `r = 1 / 2 - c / d`. -/
private theorem apply_mul_add_half_eq_zero [Zero W] (hd : 0 < d) {Y : ℝ → W}
    (hY : ∀ u, u ≤ c ∨ d - c ≤ u → Y u = 0) {v : ℝ} (hv : 1 / 2 - c / d ≤ |v|) :
    Y (d * v + d / 2) = 0 := by
  refine hY _ ?_
  rcases le_abs'.1 hv with hv | hv
  · left
    have := mul_le_mul_of_nonneg_left hv hd.le
    rw [mul_neg, mul_sub, mul_div_cancel₀ _ hd.ne'] at this
    linarith
  · right
    have := mul_le_mul_of_nonneg_left hv hd.le
    rw [mul_sub, mul_div_cancel₀ _ hd.ne'] at this
    linarith

/-- Near each `t₀`, the `d`-periodic extensions of a family of maps vanishing near the ends of
`[0, d]` are the translates by `d round (t₀ / d - 1 / 2)`, uniformly in the family. -/
theorem comp_toIcoMod_eventuallyEq [Zero W] {Y : X → ℝ → W} (hd : 0 < d) (hc : 0 < c)
    (hY : ∀ s u, u ≤ c ∨ d - c ≤ u → Y s u = 0) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀, ∀ s, Y s (toIcoMod hd 0 t) = Y s (t - d * round (t₀ / d - 1 / 2)) := by
  have hg (v : ℝ) (hv : 1 / 2 - c / d ≤ |v|) : (fun s ↦ Y s (d * v + d / 2)) = 0 :=
    funext fun s ↦ apply_mul_add_half_eq_zero hd (hY s) hv
  have hx : Continuous fun t : ℝ ↦ t / d - 1 / 2 := (continuous_id.div_const d).sub continuous_const
  filter_upwards [(hx.tendsto t₀).eventually
    (comp_sub_round_eventuallyEq (by linarith [div_pos hc hd]) hg (t₀ / d - 1 / 2))] with t ht s
  rw [toIcoMod_zero_eq_mul_sub_round hd, congrFun ht s]
  congr 1
  field_simp
  ring

/-- The `d`-periodic extension of a jointly continuous family of maps vanishing near the ends of
`[0, d]` is jointly continuous. -/
theorem continuous_uncurry_comp_toIcoMod [TopologicalSpace X] [Zero W] [TopologicalSpace W]
    {Y : X → ℝ → W} (hd : 0 < d) (hc : 0 < c) (hY : ∀ s u, u ≤ c ∨ d - c ≤ u → Y s u = 0)
    (hYc : Continuous (Function.uncurry Y)) :
    Continuous fun p : X × ℝ ↦ Y p.1 (toIcoMod hd 0 p.2) := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  have hev := (continuous_snd.tendsto p₀).eventually (comp_toIcoMod_eventuallyEq hd hc hY p₀.2)
  refine ContinuousAt.congr ?_ (hev.mono fun p hp ↦ (hp p.1).symm)
  exact (hYc.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).continuousAt

/-- The `d`-periodic extension of a `C^n` map vanishing near the ends of `[0, d]` is `C^n`. -/
theorem contDiff_comp_toIcoMod [NormedAddCommGroup W] [NormedSpace ℝ W] {n : WithTop ℕ∞}
    {Y : ℝ → W} (hd : 0 < d) (hc : 0 < c) (hY : ∀ u, u ≤ c ∨ d - c ≤ u → Y u = 0)
    (hYs : ContDiff ℝ n Y) : ContDiff ℝ n fun t ↦ Y (toIcoMod hd 0 t) := by
  have hg := contDiff_comp_sub_round (g := fun v ↦ Y (d * v + d / 2))
    (hYs.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
    (by linarith [div_pos hc hd]) fun v hv ↦ apply_mul_add_half_eq_zero hd hY hv
  have ha : ContDiff ℝ n fun t : ℝ ↦ t / d - 1 / 2 := (contDiff_id.div_const d).sub contDiff_const
  simp only [toIcoMod_zero_eq_mul_sub_round hd]
  exact hg.comp ha

/-- On `[0, d]`, the `d`-periodic extension of a map taking the same value at `0` and `d` is the
map itself. -/
theorem comp_toIcoMod_eq_of_mem_Icc (hd : 0 < d) {Y : ℝ → W} (hYd : Y d = Y 0) {t : ℝ}
    (ht : t ∈ Icc 0 d) : Y (toIcoMod hd 0 t) = Y t := by
  rcases eq_or_lt_of_le ht.2 with rfl | htd
  · have h := toIcoMod_apply_right hd (0 : ℝ)
    rw [zero_add] at h
    rw [h, hYd]
  · rw [(toIcoMod_eq_self hd).2 ⟨ht.1, by rwa [zero_add]⟩]

end ToIcoMod

end TauCeti
