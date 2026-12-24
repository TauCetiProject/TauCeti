/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Subdifferential.Nonempty
import TauCeti.Topology.Baire.Lemmas

/-!
# Generic differentiability of convex functions

Let `f` be a real function, convex and continuous on an open subset `U` of a real topological
vector space `E`. This file shows that `f` is differentiable at most points of `U`, in the sense of
Baire category, when `E` or its dual is separable.

* **Mazur's theorem.** If `E` is separable, then `f` is Gâteaux differentiable, with a continuous
  linear derivative, at every point of `U` outside a meagre set.
* If `E` is a normed space with separable dual, then `f` is Fréchet differentiable at every point
  of `U` outside a meagre set.

In both cases the points of differentiability in `U` form a `G_δ` set, which is dense in `U` when
`E` is a Baire space, in particular when `E` is a Banach space. The `G_δ` statement for Fréchet
differentiability needs no separability.

Differentiability of a convex function is detected by its symmetric second differences
`f (x + h) + f (x - h) - 2 f x`, which do not mention a derivative. They are `o(h)` exactly when
`f` is Fréchet differentiable at `x`, and along a line exactly when `f` is differentiable at `x`
along that line.

## Main results

* `ConvexOn.differentiableAt_iff_isLittleO`, `ConvexOn.lineDifferentiableAt_iff_isLittleO`: the
  second-difference criteria.
* `ConvexOn.isClosed_setOf_lineDifferentiableAt`,
  `ConvexOn.exists_forall_hasLineDerivAt_of_dense`: the directions of differentiability at a point
  of continuity form a closed set, and if they are dense then the function is Gâteaux
  differentiable there.
* `ConvexOn.isMeagre_setOf_not_lineDifferentiableAt`: differentiability along one fixed direction
  outside a meagre set, with no separability hypothesis.
* `ConvexOn.isGδ_setOf_exists_forall_hasLineDerivAt`,
  `ConvexOn.isMeagre_setOf_not_exists_forall_hasLineDerivAt`,
  `ConvexOn.subset_closure_setOf_exists_forall_hasLineDerivAt`: **Mazur's theorem**.
* `ConvexOn.isGδ_setOf_differentiableAt`, `ConvexOn.isMeagre_setOf_not_differentiableAt`,
  `ConvexOn.subset_closure_setOf_differentiableAt`: generic Fréchet differentiability when the
  dual is separable.

## References

* J. M. Borwein and J. D. Vanderwerff, *Convex Functions: Constructions, Characterizations and
  Counterexamples*, Cambridge University Press, 2010, Theorems 4.6.3 and 4.6.6.
* D. Preiss and L. Zajíček, *Fréchet differentiation of convex functions in a Banach space with a
  separable dual*, Proc. Amer. Math. Soc. 91 (1984), 202–204.
-/

public section

open Asymptotics Filter Metric Set TopologicalSpace
open scoped Topology

namespace ConvexOn

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {U : Set E} {f : E → ℝ} {x h : E}

/-- The symmetric second differences of a convex function are nonnegative. -/
private theorem secondDiff_nonneg (hf : ConvexOn ℝ U f) (hp : x + h ∈ U) (hm : x - h ∈ U) :
    0 ≤ f (x + h) + f (x - h) - 2 * f x := by
  have key := hf.2 hp hm (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [show (1 / 2 : ℝ) • (x + h) + (1 / 2 : ℝ) • (x - h) = x by module] at key
  simp only [smul_eq_mul] at key
  linarith

/-- The symmetric second differences of a convex function grow at least linearly along rays. -/
private theorem secondDiff_smul_le (hf : ConvexOn ℝ U f) (hp : x + h ∈ U) (hm : x - h ∈ U)
    {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    f (x + s • h) + f (x - s • h) - 2 * f x ≤ s * (f (x + h) + f (x - h) - 2 * f x) := by
  have hx : x ∈ U := by
    have := hf.1 hp hm (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rwa [show (1 / 2 : ℝ) • (x + h) + (1 / 2 : ℝ) • (x - h) = x by module] at this
  have h₁ := hf.2 hx hp (sub_nonneg.2 hs₁) hs₀ (by ring)
  have h₂ := hf.2 hx hm (sub_nonneg.2 hs₁) hs₀ (by ring)
  rw [show (1 - s) • x + s • (x + h) = x + s • h by module] at h₁
  rw [show (1 - s) • x + s • (x - h) = x - s • h by module] at h₂
  simp only [smul_eq_mul] at h₁ h₂
  linarith

/-- The symmetric second differences of a convex function at `x` are convex in the increment. -/
private theorem secondDiff_midpoint_le (hf : ConvexOn ℝ U f) {k : E} (hhp : x + h ∈ U)
    (hhm : x - h ∈ U) (hkp : x + k ∈ U) (hkm : x - k ∈ U) :
    f (x + (1 / 2 : ℝ) • (h + k)) + f (x - (1 / 2 : ℝ) • (h + k)) - 2 * f x ≤
      ((f (x + h) + f (x - h) - 2 * f x) + (f (x + k) + f (x - k) - 2 * f x)) / 2 := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h₁ := hf.2 hhp hkp hhalf hhalf (by norm_num)
  have h₂ := hf.2 hhm hkm hhalf hhalf (by norm_num)
  rw [show (1 / 2 : ℝ) • (x + h) + (1 / 2 : ℝ) • (x + k) = x + (1 / 2 : ℝ) • (h + k) by module]
    at h₁
  rw [show (1 / 2 : ℝ) • (x - h) + (1 / 2 : ℝ) • (x - k) = x - (1 / 2 : ℝ) • (h + k) by module]
    at h₂
  simp only [smul_eq_mul] at h₁ h₂
  linarith

/-- If the second difference of a convex function at `x` is at most `ε s / 2` at `2 s w` and at most
`1` at `c z`, where `c = 4 / ε` and `2 s ≤ c`, then it is at most `ε s` at `s (w + z)`. -/
private theorem secondDiff_smul_add_le (hf : ConvexOn ℝ U f) (hx : x ∈ U) {w z : E} {ε s : ℝ}
    (hε : 0 < ε) (hs : 0 ≤ s) (hsc : 2 * s ≤ 4 / ε) (hwp : x + (2 * s) • w ∈ U)
    (hwm : x - (2 * s) • w ∈ U)
    (hw : f (x + (2 * s) • w) + f (x - (2 * s) • w) - 2 * f x ≤ ε * s / 2)
    (hzp : x + (4 / ε) • z ∈ U) (hzm : x - (4 / ε) • z ∈ U)
    (hz : f (x + (4 / ε) • z) + f (x - (4 / ε) • z) - 2 * f x ≤ 1) :
    f (x + s • (w + z)) + f (x - s • (w + z)) - 2 * f x ≤ ε * s := by
  have hc : 0 < 4 / ε := by positivity
  have hs₀ : 0 ≤ 2 * s / (4 / ε) := by positivity
  have hs₁ : 2 * s / (4 / ε) ≤ 1 := (div_le_one hc).2 hsc
  have hscale : (2 * s / (4 / ε)) • (4 / ε) • z = (2 * s) • z := by
    rw [smul_smul, div_mul_cancel₀ _ hc.ne']
  have hp := hf.1.add_smul_mem hx hzp ⟨hs₀, hs₁⟩
  have hm := hf.1.add_smul_mem hx (sub_eq_add_neg x _ ▸ hzm) ⟨hs₀, hs₁⟩
  rw [smul_neg, ← sub_eq_add_neg] at hm
  have hle := hf.secondDiff_smul_le hzp hzm hs₀ hs₁
  rw [hscale] at hp hm hle
  have hbound : 2 * s / (4 / ε) * (f (x + (4 / ε) • z) + f (x - (4 / ε) • z) - 2 * f x) ≤
      ε * s / 2 :=
    calc _ ≤ 2 * s / (4 / ε) * 1 := mul_le_mul_of_nonneg_left hz hs₀
      _ = ε * s / 2 := by field_simp; ring
  have hmid := hf.secondDiff_midpoint_le hwp hwm hp hm
  rw [show (1 / 2 : ℝ) • ((2 * s) • w + (2 * s) • z) = s • (w + z) by module] at hmid
  linarith [mul_nonneg hε.le hs]

/-- The restriction of a convex function to a line is convex. -/
private theorem comp_add_smul (hf : ConvexOn ℝ U f) (x v : E) :
    ConvexOn ℝ ((fun t : ℝ ↦ x + t • v) ⁻¹' U) fun t ↦ f (x + t • v) := by
  have hline : ⇑(AffineMap.lineMap x (x + v) : ℝ →ᵃ[ℝ] E) = fun t ↦ x + t • v := by
    ext t
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm]
  simpa only [hline, Function.comp_def] using hf.comp_affineMap (AffineMap.lineMap x (x + v))

end Module

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {f : E → ℝ} {x : E}

/-- **Second-difference criterion for Fréchet differentiability.** A function convex on a
neighbourhood of `x` and continuous at `x` is Fréchet differentiable at `x` exactly when
`f (x + h) + f (x - h) - 2 f x = o(h)` as `h → 0`. -/
theorem differentiableAt_iff_isLittleO (hf : ConvexOn ℝ U f) (hU : U ∈ 𝓝 x)
    (hfc : ContinuousAt f x) :
    DifferentiableAt ℝ f x ↔
      (fun h ↦ f (x + h) + f (x - h) - 2 * f x) =o[𝓝 0] fun h ↦ h := by
  have hneg : Tendsto (fun h : E ↦ -h) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := E)).tendsto 0
  refine ⟨fun hd ↦ ?_, fun ho ↦ ?_⟩
  · have h₁ := hasFDerivAt_iff_isLittleO_nhds_zero.1 hd.hasFDerivAt
    have h₂ := (h₁.comp_tendsto hneg).neg_right
    refine (h₁.add (h₂.congr_right fun h ↦ neg_neg h)).congr_left fun h ↦ ?_
    simp only [Function.comp_apply, map_neg, ← sub_eq_add_neg]
    ring
  · obtain ⟨u, hu⟩ := hf.exists_continuousLinearMap_add_le hU hfc
    suffices h : HasFDerivAt f u x from h.differentiableAt
    refine hasFDerivAt_iff_isLittleO_nhds_zero.2 ?_
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) ho
    have hadd : ∀ᶠ h in 𝓝 (0 : E), x + h ∈ U :=
      (continuous_const_add x).continuousAt.eventually_mem (by simpa using hU)
    filter_upwards [hadd, hneg.eventually hadd] with h hp hm
    -- The remainders of the supporting affine function at `h` and `-h` are nonnegative and add up
    -- to the second difference.
    have h₁ := hu _ hp
    have h₂ := hu _ hm
    rw [add_sub_cancel_left] at h₁ h₂
    rw [map_neg, ← sub_eq_add_neg x h] at h₂
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_le_abs_of_nonneg (by linarith) (by linarith)

/-- A convex function is differentiable at `x` as soon as, for every `ε > 0`, its second
differences are at most `ε δ` on some ball of radius `δ > 0`. -/
private theorem differentiableAt_of_forall_exists_le (hf : ConvexOn ℝ U f) (hU : U ∈ 𝓝 x)
    (hfc : ContinuousAt f x)
    (H : ∀ ε > 0, ∃ δ > 0, ∀ h : E, ‖h‖ ≤ δ →
      x + h ∈ U ∧ f (x + h) + f (x - h) - 2 * f x ≤ ε * δ) :
    DifferentiableAt ℝ f x := by
  refine (hf.differentiableAt_iff_isLittleO hU hfc).2 (isLittleO_iff.2 fun ε hε ↦ ?_)
  obtain ⟨δ, hδ, hball⟩ := H ε hε
  have hmem (h : E) (hh : ‖h‖ ≤ δ) : x + h ∈ U ∧ x - h ∈ U :=
    ⟨(hball h hh).1, by simpa [sub_eq_add_neg] using (hball (-h) (by simpa using hh)).1⟩
  filter_upwards [closedBall_mem_nhds (0 : E) hδ] with h hh
  rw [mem_closedBall_zero_iff] at hh
  rw [Real.norm_of_nonneg (hf.secondDiff_nonneg (hmem h hh).1 (hmem h hh).2)]
  rcases eq_or_ne h 0 with rfl | hh₀
  · simp [two_mul]
  -- Rescale `h` to norm `δ`.
  have hpos : 0 < ‖h‖ := norm_pos_iff.2 hh₀
  set k : E := (δ / ‖h‖) • h
  have hk : ‖k‖ ≤ δ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
  have hhk : (‖h‖ / δ) • k = h := by
    rw [smul_smul, div_mul_div_cancel₀ hδ.ne', div_self hpos.ne', one_smul]
  have key := hf.secondDiff_smul_le (hmem k hk).1 (hmem k hk).2 (s := ‖h‖ / δ) (by positivity)
    ((div_le_one hδ).2 hh)
  rw [hhk] at key
  calc f (x + h) + f (x - h) - 2 * f x ≤ ‖h‖ / δ * (ε * δ) :=
        key.trans (mul_le_mul_of_nonneg_left (hball k hk).2 (by positivity))
    _ = ε * ‖h‖ := by field_simp

/-- If a convex function is differentiable at `x`, then for every `ε > 0` each point `y` near `x`
is the centre of a ball, of some radius `δ > 0`, on which the second differences of the function at
`y` are at most `ε δ`. -/
private theorem eventually_exists_forall_secondDiff_le (hf : ConvexOn ℝ U f) (hU : IsOpen U)
    (hfc : ContinuousOn f U) (hx : x ∈ U) (hd : DifferentiableAt ℝ f x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∃ δ > 0, ∀ h : E, ‖h‖ ≤ δ →
      y + h ∈ U ∧ f (y + h) + f (y - h) - 2 * f y ≤ ε * δ := by
  -- Near `x` the function is Lipschitz, so a bound at `x` persists at nearby points.
  obtain ⟨K, t, ht, hK⟩ := (hf.locallyLipschitzOn_iff_continuousOn hU).2 hfc hx
  rw [hU.nhdsWithin_eq hx] at ht
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 (inter_mem ht (hU.mem_nhds hx))
  have ho := ((hf.differentiableAt_iff_isLittleO (hU.mem_nhds hx)
    (hfc.continuousAt (hU.mem_nhds hx))).1 hd).def (half_pos hε)
  obtain ⟨δ₀, hδ₀, hδ₀o⟩ := Metric.eventually_nhds_iff_ball.1 ho
  obtain ⟨δ, hδ, hδlt⟩ := exists_between (lt_min hδ₀ (half_pos hr))
  rw [lt_min_iff] at hδlt
  have hρ : 0 < min (r / 2) (ε * δ / (8 * (K + 1))) := by positivity
  filter_upwards [ball_mem_nhds x hρ] with y hy
  rw [mem_ball, lt_min_iff] at hy
  have hyK : 4 * (K * dist y x) ≤ ε / 2 * δ := by
    have h₁ := (lt_div_iff₀ (by positivity)).1 hy.2
    nlinarith [dist_nonneg (x := y) (y := x), K.coe_nonneg]
  have hball (z : E) (hz : ‖z‖ ≤ δ) : x + z ∈ ball x r ∧ y + z ∈ ball x r := by
    have h₁ : dist (x + z) x = ‖z‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    have h₂ : dist (y + z) x ≤ dist y x + ‖z‖ := by
      rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]
      exact norm_add_le _ _
    rw [mem_ball, mem_ball]
    constructor <;> linarith
  have hlip (z : E) (hz : ‖z‖ ≤ δ) : |f (y + z) - f (x + z)| ≤ K * dist y x := by
    have := hK.dist_le_mul _ (hrt (hball z hz).2).1 _ (hrt (hball z hz).1).1
    rwa [Real.dist_eq, dist_add_right] at this
  refine ⟨δ, hδ, fun h hh ↦ ⟨(hrt (hball h hh).2).2, ?_⟩⟩
  have h₁ := (abs_le.1 (hlip h hh)).2
  have h₂ := (abs_le.1 (hlip (-h) (by rwa [norm_neg]))).2
  have h₃ := (abs_le.1 (hlip 0 (by simpa using hδ.le))).1
  rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h₂
  rw [add_zero, add_zero] at h₃
  have h₄ := (le_abs_self _).trans (hδ₀o h (mem_ball_zero_iff.2 (hh.trans_lt hδlt.1)))
  have h₅ : ε / 2 * ‖h‖ ≤ ε / 2 * δ := by gcongr
  linarith

/-- The points of an open set `U` at which a function convex and continuous on `U` is Fréchet
differentiable form a `G_δ` set. -/
theorem isGδ_setOf_differentiableAt (hf : ConvexOn ℝ U f) (hU : IsOpen U)
    (hfc : ContinuousOn f U) : IsGδ {x ∈ U | DifferentiableAt ℝ f x} := by
  -- `V ε` is the set of points with second differences at most `ε δ` on some ball of radius `δ`.
  let V (ε : ℝ) : Set E := {x | ∃ δ > 0, ∀ h : E, ‖h‖ ≤ δ →
    x + h ∈ U ∧ f (x + h) + f (x - h) - 2 * f x ≤ ε * δ}
  have hV : {x ∈ U | DifferentiableAt ℝ f x} = U ∩ ⋂ n : ℕ, interior (V (1 / (n + 1))) := by
    ext x
    refine ⟨fun ⟨hx, hd⟩ ↦ ⟨hx, mem_iInter.2 fun n ↦ mem_interior_iff_mem_nhds.2 <|
      hf.eventually_exists_forall_secondDiff_le hU hfc hx hd Nat.one_div_pos_of_nat⟩,
      fun ⟨hx, hxV⟩ ↦ ⟨hx, hf.differentiableAt_of_forall_exists_le (hU.mem_nhds hx)
        (hfc.continuousAt (hU.mem_nhds hx)) fun ε hε ↦ ?_⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨δ, hδ, hball⟩ := interior_subset (mem_iInter.1 hxV n)
    exact ⟨δ, hδ, fun h hh ↦ ⟨(hball h hh).1, (hball h hh).2.trans (by gcongr)⟩⟩
  rw [hV]
  exact hU.isGδ.inter (.iInter_of_isOpen fun _ ↦ isOpen_interior)

/-- Fix a continuous linear functional `d` and `η > 0`. The points `x` of `U` at which `f` has a
subgradient `u` with `‖u - d‖ < η / 2` whose remainder `f y - f x - u (y - x)` exceeds
`η ‖y - x‖` for some `y` arbitrarily close to `x` form a nowhere dense set. -/
private theorem isNowhereDense_setOf_frequently_lt (hU : IsOpen U) (hfc : ContinuousOn f U)
    (d : StrongDual ℝ E) (η : ℝ) :
    IsNowhereDense {x ∈ U | ∃ u : StrongDual ℝ E, (∀ y ∈ U, f x + u (y - x) ≤ f y) ∧
      ‖u - d‖ < η / 2 ∧ ∃ᶠ y in 𝓝 x, η * ‖y - x‖ < f y - f x - u (y - x)} := by
  refine isNowhereDense_iff_forall_notMem_nhds.2 fun x ⟨hx, u, _, hud, hfreq⟩ hcl ↦ ?_
  obtain ⟨y, hy, hycl, hyU⟩ := (hfreq.and_eventually
    ((eventually_mem_nhds_iff.2 hcl).and (hU.mem_nhds hx))).exists
  -- The strict inequality at `y` persists nearby, in particular at some point `z` of the set.
  have hcont : ContinuousAt (fun z ↦ f z - f x - u (z - x) - η * ‖z - x‖) y := by
    have := hfc.continuousAt (hU.mem_nhds hyU)
    fun_prop
  have hW : ∀ᶠ z in 𝓝 y, 0 < f z - f x - u (z - x) - η * ‖z - x‖ :=
    hcont.eventually_const_lt (sub_pos.2 hy)
  obtain ⟨z, ⟨_, w, hw, hwd, _⟩, hz⟩ :=
    ((mem_closure_iff_frequently.1 (mem_of_mem_nhds hycl)).and_eventually hW).exists
  -- Subgradients `u` at `x` and `w` at `z` this close to each other contradict it.
  have h₁ : f z + w (x - z) ≤ f x := hw x hx
  have h₂ : (w - u) (z - x) ≤ η * ‖z - x‖ := by
    refine (le_abs_self _).trans ((w - u).le_of_opNorm_le ?_ _)
    have := norm_sub_le_norm_sub_add_norm_sub w d u
    rw [norm_sub_rev d u] at this
    linarith
  rw [← neg_sub z x, map_neg] at h₁
  rw [sub_apply] at h₂
  linarith

/-- **Generic Fréchet differentiability.** Let `E` be a real normed space with separable dual. A
function convex and continuous on an open set `U` is Fréchet differentiable at every point of `U`
outside a meagre set. -/
theorem isMeagre_setOf_not_differentiableAt [SeparableSpace (StrongDual ℝ E)]
    (hf : ConvexOn ℝ U f) (hU : IsOpen U) (hfc : ContinuousOn f U) :
    IsMeagre {x ∈ U | ¬ DifferentiableAt ℝ f x} := by
  let d := denseSeq (StrongDual ℝ E)
  refine (isMeagre_iUnion fun p : ℕ × ℕ ↦
    (isNowhereDense_setOf_frequently_lt hU hfc (d p.2) (1 / (p.1 + 1))).isMeagre).mono
      fun x ⟨hx, hd⟩ ↦ ?_
  obtain ⟨u, hu⟩ := hf.exists_continuousLinearMap_add_le (hU.mem_nhds hx)
    (hfc.continuousAt (hU.mem_nhds hx))
  have hnot : ¬ (fun y ↦ f y - f x - u (y - x)) =o[𝓝 x] fun y ↦ y - x := fun h ↦
    hd (HasFDerivAt.of_isLittleO h).differentiableAt
  simp only [isLittleO_iff, not_forall] at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨k, hk⟩ := (denseRange_denseSeq (StrongDual ℝ E)).exists_dist_lt u
    (half_pos (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))
  refine mem_iUnion.2 ⟨(n, k), hx, u, hu, by rwa [← dist_eq_norm], ?_⟩
  refine ((not_eventually.1 hfreq).and_eventually (hU.mem_nhds hx)).mono fun y ⟨hy, hyU⟩ ↦ ?_
  rw [not_le, Real.norm_of_nonneg (by linarith [hu y hyU])] at hy
  exact lt_of_le_of_lt (by gcongr) hy

/-- **Generic Fréchet differentiability in a Baire space.** Let `E` be a real normed space that is
a Baire space, such as a Banach space, and whose dual is separable. A function convex and
continuous on an open set `U` is Fréchet differentiable on a dense subset of `U`. This subset is a
`G_δ` set by `ConvexOn.isGδ_setOf_differentiableAt`. -/
theorem subset_closure_setOf_differentiableAt [BaireSpace E] [SeparableSpace (StrongDual ℝ E)]
    (hf : ConvexOn ℝ U f) (hU : IsOpen U) (hfc : ContinuousOn f U) :
    U ⊆ closure {x ∈ U | DifferentiableAt ℝ f x} := by
  refine hU.subset_closure_of_isMeagre_sdiff
    ((hf.isMeagre_setOf_not_differentiableAt hU hfc).mono ?_)
  exact fun _ hx ↦ ⟨hx.1, fun hd ↦ hx.2 ⟨hx.1, hd⟩⟩

end Normed

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {U : Set E} {f : E → ℝ} {x v : E}

/-- **Second-difference criterion for directional differentiability.** A function convex on a
neighbourhood of `x` and continuous at `x` is differentiable at `x` along `v` exactly when
`f (x + t v) + f (x - t v) - 2 f x = o(t)` as `t → 0`. -/
theorem lineDifferentiableAt_iff_isLittleO (hf : ConvexOn ℝ U f) (hU : U ∈ 𝓝 x)
    (hfc : ContinuousAt f x) :
    LineDifferentiableAt ℝ f x v ↔
      (fun t : ℝ ↦ f (x + t • v) + f (x - t • v) - 2 * f x) =o[𝓝 0] fun t ↦ t := by
  have hline : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := by fun_prop
  have hfc₀ : ContinuousAt (fun t : ℝ ↦ f (x + t • v)) 0 :=
    ContinuousAt.comp (f := fun t : ℝ ↦ x + t • v) (by simpa using hfc) hline
  have h := (hf.comp_add_smul x v).differentiableAt_iff_isLittleO
    (hline.preimage_mem_nhds (by simpa using hU)) hfc₀
  simpa only [LineDifferentiableAt, zero_add, zero_sub, neg_smul, ← sub_eq_add_neg, zero_smul,
    add_zero] using h

/-- A convex function is differentiable at `x` along `v` as soon as, for every `ε > 0`, its second
difference at some `t v` with `t > 0` is at most `ε t`. -/
private theorem lineDifferentiableAt_of_forall_exists_le (hf : ConvexOn ℝ U f) (hU : U ∈ 𝓝 x)
    (hfc : ContinuousAt f x)
    (H : ∀ ε > 0, ∃ t > (0 : ℝ), x + t • v ∈ U ∧ x - t • v ∈ U ∧
      f (x + t • v) + f (x - t • v) - 2 * f x ≤ ε * t) :
    LineDifferentiableAt ℝ f x v := by
  refine (hf.lineDifferentiableAt_iff_isLittleO hU hfc).2 (isLittleO_iff.2 fun ε hε ↦ ?_)
  obtain ⟨t, ht, hp, hm, hle⟩ := H ε hε
  -- By symmetry only `0 ≤ s` matters, and there convexity compares `s v` with `t v`.
  have key (s : ℝ) (hs₀ : 0 ≤ s) (hs : s ≤ t) :
      ‖f (x + s • v) + f (x - s • v) - 2 * f x‖ ≤ ε * s := by
    have hsv : (s / t) • t • v = s • v := by rw [smul_smul, div_mul_cancel₀ _ ht.ne']
    have h₁ := hf.secondDiff_smul_le hp hm (div_nonneg hs₀ ht.le) ((div_le_one ht).2 hs)
    have hmem (y : E) (hy : x + t • y ∈ U) : x + s • y ∈ U := by
      have := hf.1 (mem_of_mem_nhds hU) hy (sub_nonneg.2 ((div_le_one ht).2 hs))
        (div_nonneg hs₀ ht.le) (by ring)
      rwa [show (1 - s / t) • x + (s / t) • (x + t • y) = x + ((s / t) * t) • y by module,
        div_mul_cancel₀ _ ht.ne'] at this
    have h₂ : x - s • v ∈ U := by
      simpa [sub_eq_add_neg] using hmem (-v) (by simpa [sub_eq_add_neg] using hm)
    rw [hsv] at h₁
    rw [Real.norm_of_nonneg (hf.secondDiff_nonneg (hmem v hp) h₂)]
    calc _ ≤ s / t * (ε * t) := h₁.trans (mul_le_mul_of_nonneg_left hle (div_nonneg hs₀ ht.le))
      _ = ε * s := by field_simp
  filter_upwards [closedBall_mem_nhds (0 : ℝ) ht] with s hs
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hs
  rw [Real.norm_eq_abs s]
  rcases abs_cases s with ⟨h, h₀⟩ | ⟨h, h₀⟩
  · rw [h] at hs ⊢
    exact key s h₀ hs
  · rw [h] at hs ⊢
    simpa [add_comm, ← sub_eq_add_neg] using key (-s) (by linarith) hs

/-- The directions along which a convex function is differentiable at a point of continuity form a
closed set. -/
theorem isClosed_setOf_lineDifferentiableAt (hf : ConvexOn ℝ U f) (hU : U ∈ 𝓝 x)
    (hfc : ContinuousAt f x) : IsClosed {v | LineDifferentiableAt ℝ f x v} := by
  refine isClosed_of_closure_subset fun v hv ↦
    hf.lineDifferentiableAt_of_forall_exists_le hU hfc fun ε hε ↦ ?_
  -- The second differences are at most `1` near `0`. Approximate `v` by a direction `w` of
  -- differentiability so well that this applies to `c (v - w)` with `c = 4 / ε`.
  have hp : Tendsto (fun h ↦ x + h) (𝓝 0) (𝓝 x) := by
    simpa using (continuous_const_add x).tendsto 0
  have hm : Tendsto (fun h ↦ x - h) (𝓝 0) (𝓝 x) := by
    simpa using (continuous_sub_left x).tendsto 0
  have hsum : Tendsto (fun h ↦ f (x + h) + f (x - h) - 2 * f x) (𝓝 0) (𝓝 0) := by
    simpa [two_mul] using ((hfc.tendsto.comp hp).add (hfc.tendsto.comp hm)).sub_const (2 * f x)
  have hW := (hp.eventually hU).and ((hm.eventually hU).and (hsum.eventually_le_const one_pos))
  have hcv : Tendsto (fun w ↦ (4 / ε) • (v - w)) (𝓝 v) (𝓝 0) := by
    have : Continuous fun w ↦ (4 / ε) • (v - w) := by fun_prop
    simpa using this.tendsto v
  obtain ⟨w, hwd, hzp, hzm, hz⟩ :=
    ((mem_closure_iff_frequently.1 hv).and_eventually (hcv.eventually hW)).exists
  -- For small `s > 0`, the second difference at `2 s w` is at most `ε s / 2`.
  have hline (k : ℝ) (y : E) : Tendsto (fun s : ℝ ↦ (k * s) • y) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ ↦ (k * s) • y := by fun_prop
    simpa using this.tendsto 0
  have hdouble : Tendsto (fun s : ℝ ↦ 2 * s) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul (2 : ℝ)).tendsto 0
  have ho := hdouble.eventually (((hf.lineDifferentiableAt_iff_isLittleO hU hfc).1 hwd).def
    (show 0 < ε / 4 by positivity))
  have hev := ho.and (((hline 2 w).eventually hW).and (((hline 1 v).eventually hW).and
    (hdouble.eventually_le_const (show 0 < 4 / ε by positivity))))
  obtain ⟨s, ⟨hwo, ⟨hwp, hwm, -⟩, ⟨hvp, hvm, -⟩, hsc⟩, hs : 0 < s⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  replace hwo := (le_abs_self _).trans hwo
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2 * s)] at hwo
  rw [one_mul] at hvp hvm
  have key := hf.secondDiff_smul_add_le (mem_of_mem_nhds hU) hε hs.le hsc hwp hwm (by linarith)
    hzp hzm hz
  rw [add_sub_cancel] at key
  exact ⟨s, hs, hvp, hvm, key⟩

/-- **Gâteaux differentiability from a dense set of directions.** A function convex on a
neighbourhood of `x`, continuous at `x`, and differentiable at `x` along every direction in a dense
set is Gâteaux differentiable at `x`, with a continuous linear derivative. -/
theorem exists_forall_hasLineDerivAt_of_dense (hf : ConvexOn ℝ U f) (hU : U ∈ 𝓝 x)
    (hfc : ContinuousAt f x) {D : Set E} (hD : Dense D)
    (hd : ∀ v ∈ D, LineDifferentiableAt ℝ f x v) :
    ∃ L : StrongDual ℝ E, ∀ v, HasLineDerivAt ℝ f (L v) x v := by
  obtain ⟨u, hu⟩ := hf.exists_continuousLinearMap_add_le hU hfc
  refine ⟨u, fun v ↦ ?_⟩
  have hall : closure D ⊆ {v | LineDifferentiableAt ℝ f x v} :=
    closure_minimal hd (hf.isClosed_setOf_lineDifferentiableAt hU hfc)
  have hv : LineDifferentiableAt ℝ f x v := hall (hD v)
  -- By Fermat's rule the derivative along `v` is the slope `u v` of the supporting function.
  have hmin : IsLocalMin (fun t : ℝ ↦ f (x + t • v) - t * u v) 0 := by
    have hline : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := by fun_prop
    filter_upwards [hline.preimage_mem_nhds (by simpa using hU)] with t ht
    have h := hu _ ht
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h
    simp only [zero_smul, add_zero, zero_mul, sub_zero]
    linarith
  have hzero := hmin.hasDerivAt_eq_zero
    (HasDerivAt.fun_sub hv.hasLineDerivAt (hasDerivAt_mul_const (u v)))
  rw [← sub_eq_zero.1 hzero]
  exact hv.hasLineDerivAt

/-- The points of an open set `U` at which a function convex and continuous on `U` is
differentiable along a fixed direction form a `G_δ` set. -/
theorem isGδ_setOf_lineDifferentiableAt (hf : ConvexOn ℝ U f) (hU : IsOpen U)
    (hfc : ContinuousOn f U) (v : E) : IsGδ {x ∈ U | LineDifferentiableAt ℝ f x v} := by
  -- `V ε` is the set of points whose second difference at some `t v`, `t > 0`, is below `ε t`.
  let V (ε : ℝ) : Set E := {x ∈ U | ∃ t > (0 : ℝ), x + t • v ∈ U ∧ x - t • v ∈ U ∧
    f (x + t • v) + f (x - t • v) - 2 * f x < ε * t}
  have hVo (ε : ℝ) : IsOpen (V ε) := by
    refine isOpen_iff_mem_nhds.2 fun x ⟨hx, t, ht, hp, hm, hlt⟩ ↦ ?_
    have hcp : ContinuousAt (fun y ↦ y + t • v) x := by fun_prop
    have hcm : ContinuousAt (fun y ↦ y - t • v) x := by fun_prop
    have hcont : ContinuousAt (fun y ↦ f (y + t • v) + f (y - t • v) - 2 * f y) x :=
      ((ContinuousAt.comp (f := fun y ↦ y + t • v) (hfc.continuousAt (hU.mem_nhds hp)) hcp).add
        (ContinuousAt.comp (f := fun y ↦ y - t • v) (hfc.continuousAt (hU.mem_nhds hm)) hcm)).sub
        ((hfc.continuousAt (hU.mem_nhds hx)).const_mul 2)
    filter_upwards [hU.mem_nhds hx, hcp.preimage_mem_nhds (hU.mem_nhds hp),
      hcm.preimage_mem_nhds (hU.mem_nhds hm), hcont.eventually_lt_const hlt] with y h₁ h₂ h₃ h₄
    exact ⟨h₁, t, ht, h₂, h₃, h₄⟩
  have hV : {x ∈ U | LineDifferentiableAt ℝ f x v} = U ∩ ⋂ n : ℕ, V (1 / (n + 1)) := by
    ext x
    refine ⟨fun ⟨hx, hd⟩ ↦ ⟨hx, mem_iInter.2 fun n ↦ ⟨hx, ?_⟩⟩, fun ⟨hx, hxV⟩ ↦
      ⟨hx, hf.lineDifferentiableAt_of_forall_exists_le (hU.mem_nhds hx)
        (hfc.continuousAt (hU.mem_nhds hx)) fun ε hε ↦ ?_⟩⟩
    · have hε : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
      have ho := ((hf.lineDifferentiableAt_iff_isLittleO (hU.mem_nhds hx)
        (hfc.continuousAt (hU.mem_nhds hx))).1 hd).def (half_pos hε)
      have hcp : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := by fun_prop
      have hcm : ContinuousAt (fun t : ℝ ↦ x - t • v) 0 := by fun_prop
      have hev := ho.and ((hcp.eventually_mem (by simpa using hU.mem_nhds hx)).and
        (hcm.eventually_mem (by simpa using hU.mem_nhds hx)))
      obtain ⟨t, ⟨hle, hp, hm⟩, ht : 0 < t⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
      have hle := (le_abs_self _).trans hle
      rw [Real.norm_of_nonneg ht.le] at hle
      exact ⟨t, ht, hp, hm, hle.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) ht)⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨-, t, ht, hp, hm, hlt⟩ := mem_iInter.1 hxV n
      exact ⟨t, ht, hp, hm, hlt.le.trans (by gcongr)⟩
  rw [hV]
  exact hU.isGδ.inter (.iInter_of_isOpen fun _ ↦ hVo _)

/-- A function convex on an open set `U` is differentiable along a fixed direction on a dense
subset of `U`. -/
theorem subset_closure_setOf_lineDifferentiableAt (hf : ConvexOn ℝ U f) (hU : IsOpen U) (v : E) :
    U ⊆ closure {x ∈ U | LineDifferentiableAt ℝ f x v} := by
  intro x hx
  have hline : Continuous fun t : ℝ ↦ x + t • v := by fun_prop
  refine mem_closure_iff_nhds.2 fun W hW ↦ ?_
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ W :=
    hline.continuousAt.eventually_mem (by simpa using hW)
  have hmemU : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ U :=
    hline.continuousAt.eventually_mem (by simpa using hU.mem_nhds hx)
  -- The restriction of `f` to the line through `x` is differentiable almost everywhere.
  have hae := (hf.comp_add_smul x v).ae_differentiableAt_of_mem_interior
    (μ := MeasureTheory.volume)
  rw [(hU.preimage hline).interior_eq] at hae
  obtain ⟨t, hd, htW, htU⟩ := ((mem_closure_iff_frequently.1
    (MeasureTheory.Measure.dense_of_ae hae 0)).and_eventually (hmem.and hmemU)).exists
  refine ⟨x + t • v, htW, htU, HasLineDerivAt.lineDifferentiableAt <|
    (hd htU).hasDerivAt.hasLineDerivAt_of_add_smul (.of_forall fun s ↦ ?_)⟩
  rw [add_smul, add_assoc]

/-- A function convex and continuous on an open set `U` is differentiable along a fixed direction
at every point of `U` outside a meagre set. -/
theorem isMeagre_setOf_not_lineDifferentiableAt (hf : ConvexOn ℝ U f) (hU : IsOpen U)
    (hfc : ContinuousOn f U) (v : E) : IsMeagre {x ∈ U | ¬ LineDifferentiableAt ℝ f x v} := by
  refine ((hf.isGδ_setOf_lineDifferentiableAt hU hfc v).isMeagre_sdiff
    (hf.subset_closure_setOf_lineDifferentiableAt hU v)).mono ?_
  exact fun _ hx ↦ ⟨hx.1, fun h ↦ hx.2 h.2⟩

/-- A function convex on a neighbourhood of `x` and continuous at `x` is Gâteaux differentiable at
`x`, with a continuous linear derivative, exactly when it is differentiable at `x` along every
term of a dense sequence of directions. -/
private theorem exists_forall_hasLineDerivAt_iff_denseSeq [SeparableSpace E]
    (hf : ConvexOn ℝ U f) (hU : U ∈ 𝓝 x) (hfc : ContinuousAt f x) :
    (∃ L : StrongDual ℝ E, ∀ v, HasLineDerivAt ℝ f (L v) x v) ↔
      ∀ k, LineDifferentiableAt ℝ f x (denseSeq E k) :=
  ⟨fun ⟨_, hL⟩ k ↦ (hL (denseSeq E k)).lineDifferentiableAt, fun h ↦
    hf.exists_forall_hasLineDerivAt_of_dense hU hfc (denseRange_denseSeq E)
      (forall_mem_range.2 h)⟩

/-- The points of an open set `U` at which a function convex and continuous on `U` is Gâteaux
differentiable, with a continuous linear derivative, form a `G_δ` set when the space is
separable. -/
theorem isGδ_setOf_exists_forall_hasLineDerivAt [SeparableSpace E] (hf : ConvexOn ℝ U f)
    (hU : IsOpen U) (hfc : ContinuousOn f U) :
    IsGδ {x ∈ U | ∃ L : StrongDual ℝ E, ∀ v, HasLineDerivAt ℝ f (L v) x v} := by
  have h : {x ∈ U | ∃ L : StrongDual ℝ E, ∀ v, HasLineDerivAt ℝ f (L v) x v} =
      ⋂ k, {x ∈ U | LineDifferentiableAt ℝ f x (denseSeq E k)} := by
    ext x
    rw [mem_iInter]
    refine ⟨fun ⟨hx, hL⟩ k ↦ ⟨hx, (hf.exists_forall_hasLineDerivAt_iff_denseSeq (hU.mem_nhds hx)
      (hfc.continuousAt (hU.mem_nhds hx))).1 hL k⟩, fun h ↦ ?_⟩
    have hx : x ∈ U := (h 0).1
    exact ⟨hx, (hf.exists_forall_hasLineDerivAt_iff_denseSeq (hU.mem_nhds hx)
      (hfc.continuousAt (hU.mem_nhds hx))).2 fun k ↦ (h k).2⟩
  rw [h]
  exact .iInter fun k ↦ hf.isGδ_setOf_lineDifferentiableAt hU hfc _

/-- **Mazur's theorem.** Let `E` be a separable real topological vector space. A function convex
and continuous on an open set `U` is Gâteaux differentiable, with a continuous linear derivative,
at every point of `U` outside a meagre set. -/
theorem isMeagre_setOf_not_exists_forall_hasLineDerivAt [SeparableSpace E] (hf : ConvexOn ℝ U f)
    (hU : IsOpen U) (hfc : ContinuousOn f U) :
    IsMeagre {x ∈ U | ¬ ∃ L : StrongDual ℝ E, ∀ v, HasLineDerivAt ℝ f (L v) x v} := by
  refine (isMeagre_iUnion fun k ↦
    hf.isMeagre_setOf_not_lineDifferentiableAt hU hfc (denseSeq E k)).mono fun x ⟨hx, hL⟩ ↦ ?_
  rw [hf.exists_forall_hasLineDerivAt_iff_denseSeq (hU.mem_nhds hx)
    (hfc.continuousAt (hU.mem_nhds hx)), not_forall] at hL
  exact mem_iUnion.2 (hL.imp fun _ hk ↦ ⟨hx, hk⟩)

/-- **Mazur's theorem in a Baire space.** Let `E` be a separable real topological vector space that
is a Baire space, such as a separable Banach space. A function convex and continuous on an open set
`U` is Gâteaux differentiable, with a continuous linear derivative, on a dense subset of `U`. This
subset is a `G_δ` set by `ConvexOn.isGδ_setOf_exists_forall_hasLineDerivAt`. -/
theorem subset_closure_setOf_exists_forall_hasLineDerivAt [BaireSpace E] [SeparableSpace E]
    (hf : ConvexOn ℝ U f) (hU : IsOpen U) (hfc : ContinuousOn f U) :
    U ⊆ closure {x ∈ U | ∃ L : StrongDual ℝ E, ∀ v, HasLineDerivAt ℝ f (L v) x v} := by
  refine hU.subset_closure_of_isMeagre_sdiff
    ((hf.isMeagre_setOf_not_exists_forall_hasLineDerivAt hU hfc).mono ?_)
  exact fun _ hx ↦ ⟨hx.1, fun hd ↦ hx.2 ⟨hx.1, hd⟩⟩

end TopologicalVectorSpace

end ConvexOn
