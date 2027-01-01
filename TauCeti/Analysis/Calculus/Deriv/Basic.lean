/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.Linarith
import TauCeti.Topology.Order.Interval.Basic

/-!
# Total derivative and derivative of a function of one variable

For a function `f : 𝕜 → F`, the total derivative `fderiv 𝕜 f x` is
`toSpanSingleton 𝕜 (deriv f x)`, so it vanishes exactly when `deriv f x` does.

For a map from `ℝ` with a right derivative, the linear-approximation error and the displacement
from the base point admit bounds on a common right interval. These bounds allow comparison of
nearby secants using the derivative.

Two functions that agree near `x` within an open set `s` have derivatives that agree near `x`
within `s`; Mathlib's `Filter.EventuallyEq.deriv` and `Filter.EventuallyEq.nhdsNE_deriv` are the
cases `s = univ` and `s = {x}ᶜ`. Likewise, functions of a real variable that agree near `+∞` or near
`-∞` have derivatives that agree there. A function with derivatives within two adjacent closed
intervals has them within their union, which is how solutions of evolution equations on
consecutive time intervals are concatenated.

If a bounded family of operators `B` sends `γ` to `-γ'`, as along a solution of `γ' + B γ = 0`, then
`γ' = O(γ)`. In the reversed coordinate `s ↦ -s`, the curve `s ↦ γ (-s)` solves the equation of the
family `s ↦ -B (-s)`. A bound of the derivative by an inverse power of the variable at one end of
the line is the same bound at the other end for the reversed curve. The image `ξ' + B ξ` of a
section `ξ` is supported in the topological support of `ξ`.

## Main results

* `TauCeti.fderiv_eq_zero_iff_deriv_eq_zero`: `fderiv 𝕜 f x = 0` if and only if `deriv f x = 0`.
* `HasDerivWithinAt.exists_pos_norm_sub_smul_le_and_norm_sub_le`: a right derivative gives
  simultaneous bounds on the linear-approximation error and the displacement.
* `HasDerivWithinAt.isLittleO_const_add_sub`: the first-order expansion at the left end point of
  an interval, along positive increments.
* `Filter.EventuallyEq.deriv_of_isOpen`: functions that agree on `𝓝[s] x` for an open set `s`
  have derivatives that agree on `𝓝[s] x`.
* `Filter.EventuallyEq.deriv_atTop`, `Filter.EventuallyEq.deriv_atBot`: functions that agree near
  `±∞` have derivatives that agree near `±∞`.
* `TauCeti.hasDerivWithinAt_Icc_of_Icc_of_Icc`: derivatives within `[a, b]` and `[b, c]` give the
  derivative within `[a, c]`.
* `TauCeti.deriv_isBigO_of_apply_eq_neg_deriv`: a function controls its derivative when a bounded
  family of operators sends it to minus its derivative.
* `TauCeti.apply_eq_neg_deriv_comp_neg`: the equation `γ' + B γ = 0` in the reversed coordinate.
* `TauCeti.isBigO_deriv_comp_neg_atTop_iff`: a bound `γ' = O(s⁻ⁿ)` at `-∞` in the reversed
  coordinate.
* `TauCeti.tsupport_deriv_add_subset`: `ξ' + B ξ` is supported in the topological support of `ξ`.
-/

public section

namespace TauCeti

/-- The total derivative of a function of one variable vanishes exactly when its derivative does,
since `fderiv 𝕜 f x` is `toSpanSingleton 𝕜 (deriv f x)`. -/
theorem fderiv_eq_zero_iff_deriv_eq_zero {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {x : 𝕜} :
    fderiv 𝕜 f x = 0 ↔ deriv f x = 0 := by
  rw [← toSpanSingleton_deriv, ← ContinuousLinearMap.toSpanSingleton_zero,
    ContinuousLinearMap.toSpanSingleton_inj]

end TauCeti

open Set Filter Topology

/-- If `f₁` and `f` agree near `x` within an open set `s`, then so do their derivatives: at the
points of the open set `s`, `𝓝[s] z` is the full neighbourhood filter of `z`. -/
theorem Filter.EventuallyEq.deriv_of_isOpen {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f₁ f : 𝕜 → F} {x : 𝕜} {s : Set 𝕜} (hs : IsOpen s)
    (h : f₁ =ᶠ[𝓝[s] x] f) : deriv f₁ =ᶠ[𝓝[s] x] deriv f := by
  filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin] with z hz hzs
  exact (hs.nhdsWithin_eq hzs ▸ hz : f₁ =ᶠ[𝓝 z] f).deriv_eq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Functions agreeing near `+∞` have derivatives agreeing near `+∞`. -/
theorem Filter.EventuallyEq.deriv_atTop {f g : ℝ → E} (h : f =ᶠ[atTop] g) :
    deriv f =ᶠ[atTop] deriv g := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 h
  exact (eventually_gt_atTop T).mono fun s hs ↦
    EventuallyEq.deriv_eq ((eventually_gt_nhds hs).mono fun r hr ↦ hT r hr.le)

/-- Functions agreeing near `-∞` have derivatives agreeing near `-∞`. -/
theorem Filter.EventuallyEq.deriv_atBot {f g : ℝ → E} (h : f =ᶠ[atBot] g) :
    deriv f =ᶠ[atBot] deriv g := by
  obtain ⟨T, hT⟩ := eventually_atBot.1 h
  exact (eventually_lt_atBot T).mono fun s hs ↦
    EventuallyEq.deriv_eq ((eventually_lt_nhds hs).mono fun r hr ↦ hT r hr.le)

/-- **Derivatives within adjacent closed intervals.** If `f` has derivative `f'` at `t` within
`[a, b]` when `t ∈ [a, b]`, and within `[b, c]` when `t ∈ [b, c]`, then it has derivative `f'` at
`t` within `[a, c]`. At `t = b` the two one-sided derivatives combine; elsewhere `[a, c]` agrees
near `t` with one of the two intervals. -/
theorem TauCeti.hasDerivWithinAt_Icc_of_Icc_of_Icc {f : ℝ → E} {f' : E} {a b c t : ℝ}
    (hl : t ∈ Icc a b → HasDerivWithinAt f f' (Icc a b) t)
    (hr : t ∈ Icc b c → HasDerivWithinAt f f' (Icc b c) t) (ht : t ∈ Icc a c) :
    HasDerivWithinAt f f' (Icc a c) t := by
  rcases lt_trichotomy t b with htb | rfl | htb
  · exact (hl ⟨ht.1, htb.le⟩).mono_of_mem_nhdsWithin <|
      mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds htb)) fun τ hτ ↦ ⟨hτ.1.1, hτ.2.le⟩
  · rw [← Icc_union_Icc_eq_Icc ht.1 ht.2]
    exact (hl ⟨ht.1, le_rfl⟩).union (hr ⟨le_rfl, ht.2⟩)
  · exact (hr ⟨htb.le, ht.2⟩).mono_of_mem_nhdsWithin <|
      mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds htb)) fun τ hτ ↦ ⟨hτ.2.le, hτ.1.2⟩

/-- If, eventually along a filter `l`, a bounded family `B` sends `γ` to `-γ'`, then `γ' = O(γ)`
along `l`. -/
theorem TauCeti.deriv_isBigO_of_apply_eq_neg_deriv {γ : ℝ → E} {B : ℝ → E →L[ℝ] E} {K : ℝ}
    {l : Filter ℝ} (hBK : ∀ᶠ s in l, ‖B s‖ ≤ K) (hBγ : ∀ᶠ s in l, B s (γ s) = -deriv γ s) :
    deriv γ =O[l] γ :=
  Asymptotics.IsBigO.of_bound K <| by
    filter_upwards [hBK, hBγ] with s hs hsγ
    rw [← norm_neg, ← hsγ]
    exact (B s).le_of_opNorm_le hs _

/-- **The equation `γ' + B γ = 0` in the reversed coordinate.** If a family of operators `B` sends
`γ` to `-γ'` at `-s`, then the family `s ↦ -B (-s)` sends the reversed curve `s ↦ γ (-s)` to minus
its derivative at `s`. -/
theorem TauCeti.apply_eq_neg_deriv_comp_neg {γ : ℝ → E} {B : ℝ → E →L[ℝ] E} {s : ℝ}
    (hBγ : B (-s) (γ (-s)) = -deriv γ (-s)) :
    (-B (-s)) (γ (-s)) = -deriv (fun s ↦ γ (-s)) s := by
  rw [neg_apply, hBγ, deriv_comp_neg]

/-- The image `ξ' + B ξ` of a section `ξ` under a family of operators `B` is supported in the
topological support of `ξ`. -/
theorem TauCeti.tsupport_deriv_add_subset {ξ : ℝ → E} {B : ℝ → E →L[ℝ] E} :
    tsupport (fun s ↦ deriv ξ s + B s (ξ s)) ⊆ tsupport ξ :=
  closure_minimal (fun s hs ↦ by
    by_contra h
    have h₁ : deriv ξ s = 0 := Function.notMem_support.1 fun h' ↦ h (support_deriv_subset h')
    exact hs (by simp [h₁, image_eq_zero_of_notMem_tsupport h])) (isClosed_tsupport ξ)

/-- **Decay of the derivative in the reversed coordinate.** The derivative of the reversed curve
`s ↦ γ (-s)` is `O(s⁻ⁿ)` at `+∞` exactly when the derivative of `γ` is `O(s⁻ⁿ)` at `-∞`. -/
theorem TauCeti.isBigO_deriv_comp_neg_atTop_iff {γ : ℝ → E} {n : ℕ} :
    deriv (fun s ↦ γ (-s)) =O[atTop] (fun s : ℝ ↦ (s ^ n)⁻¹) ↔
      deriv γ =O[atBot] fun s : ℝ ↦ (s ^ n)⁻¹ := by
  rw [show deriv (fun s ↦ γ (-s)) = fun s ↦ -deriv γ (-s) from
    funext fun s ↦ deriv_comp_neg (f := γ) (x := s), Asymptotics.isBigO_neg_left,
    ← map_neg_atTop, Asymptotics.isBigO_map, ← Asymptotics.isBigO_norm_right,
    ← Asymptotics.isBigO_norm_right (g' := (fun s : ℝ ↦ (s ^ n)⁻¹) ∘ Neg.neg)]
  simp [Function.comp_def]

/-- For every positive error tolerance, a right derivative gives a common right interval on
which the linear-approximation error is bounded by the tolerance times the parameter increment
and the displacement is bounded by `(‖v‖ + ε) * (s - x)`.

Adapted from Ayush Khaitan's Meeks–Yau corner formalization. -/
theorem HasDerivWithinAt.exists_pos_norm_sub_smul_le_and_norm_sub_le {γ : ℝ → E} {v : E} {x ε : ℝ}
    (h : HasDerivWithinAt γ v (Ici x) x) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc x (x + δ),
      ‖γ s - γ x - (s - x) • v‖ ≤ ε * (s - x) ∧
      ‖γ s - γ x‖ ≤ (‖v‖ + ε) * (s - x) := by
  obtain ⟨u, hu, hb⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (h.isLittleO.bound hε)
  refine ⟨u - x, sub_pos.2 hu, fun s hs ↦ ?_⟩
  have hsx : 0 ≤ s - x := sub_nonneg.2 hs.1
  have he : ‖γ s - γ x - (s - x) • v‖ ≤ ε * ‖s - x‖ :=
    hb ⟨hs.1, by simpa using hs.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg hsx] at he
  refine ⟨he, ?_⟩
  have hn := norm_le_insert' (γ s - γ x) ((s - x) • v)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsx] at hn
  nlinarith

/-- Let `F` and `V` have derivatives `L` and `M` within `P` at `x`, let the oscillation of `F` about
its value at the right end of an interval with endpoints in `P` be at most the increment of `V`,
and let every `y` near `x` have points of `P` on both sides at distance at most `ε |y - x|`, for
each `ε > 0`. Then `F` has the full derivative `L` at `x`. -/
theorem HasDerivWithinAt.hasDerivAt_of_abs_sub_le {F V : ℝ → ℝ} {P : Set ℝ}
    {x L M : ℝ} (hF : HasDerivWithinAt F L P x)
    (hV : HasDerivWithinAt V M P x)
    (hFV : ∀ u ∈ P, ∀ v ∈ P, ∀ t ∈ Icc u v, |F t - F v| ≤ V v - V u)
    (hP : ∀ ε > 0, ∀ᶠ y in 𝓝 x, (P ∩ Icc (y - ε * |y - x|) y).Nonempty ∧
      (P ∩ Icc y (y + ε * |y - x|)).Nonempty) : HasDerivAt F L x := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hC : 0 < 6 + 2 * |M| + |L| := by positivity
  obtain ⟨η, hη, hη1, hηc⟩ : ∃ η > 0, η ≤ 1 ∧ η * (6 + 2 * |M| + |L|) ≤ c :=
    ⟨min 1 (c / (6 + 2 * |M| + |L|)), by positivity, min_le_left _ _,
      (le_div_iff₀ hC).1 (min_le_right _ _)⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    (((hasDerivWithinAt_iff_isLittleO.1 hF).def hη).and
      ((hasDerivWithinAt_iff_isLittleO.1 hV).def hη)))
  filter_upwards [hP η hη, Metric.ball_mem_nhds x (half_pos hr)] with y hy hyr
  obtain ⟨⟨u, huP, hu⟩, v, hvP, hv⟩ := hy
  rw [Metric.mem_ball, Real.dist_eq] at hyr
  simp only [Real.dist_eq, Real.norm_eq_abs, smul_eq_mul] at hball ⊢
  have hh : η * |y - x| ≤ |y - x| := mul_le_of_le_one_left (abs_nonneg _) hη1
  -- Points of `P` this close to `y` satisfy the two derivative estimates at `x`.
  have key (z : ℝ) (hz : z ∈ P) (hzy : |z - y| ≤ η * |y - x|) :
      |F z - F x - (z - x) * L| ≤ η * (2 * |y - x|) ∧
        |V z - V x - (z - x) * M| ≤ η * (2 * |y - x|) := by
    have hzx : |z - x| ≤ 2 * |y - x| := by linarith [abs_sub_le z y x]
    have h := hball (hzx.trans_lt (by linarith)) hz
    exact ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩
  have huy : |u - y| ≤ η * |y - x| := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
  have hvy : |v - y| ≤ η * |y - x| := by rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
  have hLv : |(v - y) * L| ≤ η * |y - x| * |L| := by rw [abs_mul]; gcongr
  have hMv : |(v - u) * M| ≤ 2 * (η * |y - x|) * |M| := by
    rw [abs_mul]
    gcongr
    linarith [abs_sub_le v y u, abs_sub_comm y u]
  have h₁ := (abs_le.1 (hFV u huP v hvP y ⟨hu.2, hv.1⟩))
  have h₂ := abs_le.1 (key u huP huy).2
  have h₃ := abs_le.1 (key v hvP hvy).2
  have h₄ := abs_le.1 (key v hvP hvy).1
  have h₅ := mul_le_mul_of_nonneg_right hηc (abs_nonneg (y - x))
  rw [abs_le] at hLv hMv ⊢
  constructor <;> linarith

open Asymptotics in
/-- The first order expansion at the left end point of an interval, along increments `h → 0⁺`. -/
theorem HasDerivWithinAt.isLittleO_const_add_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {v : E} {a b : ℝ} (hv : HasDerivWithinAt f v (Icc a b) a)
    (hab : a < b) : (fun h ↦ f (a + h) - f a - h • v) =o[𝓝[>] 0] fun h : ℝ ↦ h := by
  simpa [Function.comp_def] using
    (hasDerivWithinAt_iff_isLittleO.1 hv).comp_tendsto
      (TauCeti.tendsto_const_add_nhdsGT_nhdsWithin_Icc hab)
