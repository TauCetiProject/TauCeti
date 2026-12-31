/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.AnalyticCorner
public import TauCeti.Topology.JordanCurve.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.Conformal.Jordan.Strip
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.Strip.Basic
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.Analysis.Complex.UpperHalfPlane.Log
import TauCeti.Analysis.Complex.UpperLogContinuity

/-!
# Corner asymptotics of the strip map of a bigon

Let `u` be a conformal map of the open strip `0 < Im z < 1` into `Ω ⊆ ℂ`, continuous and injective
up to the boundary lines, which it sends to `frontier Ω`, with limits `x` and `y` at the two ends.
If `Ω` has analytic corners (`TauCeti.HasAnalyticCornerAt`) of openings `θ₁` at `x` and `θ₂` at `y`,
and its frontier is an analytic arc near each other point, then `u` extends holomorphically to a
strip `-ε < Im z < 1 + ε`, on which

`c * exp (min (θ₁ Re z) (-θ₂ Re z)) ≤ |u' z| ≤ C * exp (min (θ₁ Re z) (-θ₂ Re z))`

for some `c > 0`. The width `ε` and the constants do not depend on `z`. These bounds are the
hypotheses under which the strip is a regular solution of the Cauchy–Riemann equation in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Bigon`.

Near the negative end the coordinate `w = exp (π z)` turns `u` into a conformal map of a half-disc
at an analytic corner, so `u z = φ (h (exp (π z)) ^ (θ₁ / π))` with `h` and `φ` conformal at `0`, by
`TauCeti.HasAnalyticCornerAt.exists_eqOn_comp_cpow`. The right-hand side is holomorphic for
`-1/4 < Im z < 5/4` near the end, with derivative of size `exp (θ₁ Re z)`. The reflection
`z ↦ I - z` gives the other end. At a point of a boundary line the same theorem, with opening `π`,
extends `u` to a disc. A bounded part of the line is compact, so the radii may be chosen equal, and
the extensions to discs centred on the line agree on overlaps by the identity theorem.

## Main results

* `TauCeti.exists_eqOn_closedStrip_bounds_deriv_of_hasAnalyticCornerAt`: the extension of a strip
  map past the boundary lines, with the asymptotics of its derivative.
* `TauCeti.exists_bijOn_strip_bounds_deriv_of_isJordanCurve_frontier`: existence of a strip map with
  these asymptotics for a Jordan domain with two marked analytic corners.

## References

* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer, 1992, Ch. 3.
* V. de Silva, J. Robbin and D. Salamon, *Combinatorial Floer homology*, Mem. Amer. Math. Soc.
  **230** (2014), no. 1080.
-/

public section

open Complex Filter Metric Set
open scoped Real Topology

namespace TauCeti

/-! ### The end of the strip at a corner -/

/-- Let `h` be holomorphic at `0` with a simple zero and derivative on the negative imaginary axis.
Then `h (exp (π z))` is off the closed negative real axis for `-1/4 < Im z < 5/4`, when `exp (π z)`
is small. -/
private theorem eventually_mem_slitPlane {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h₀ : h 0 = 0)
    (hre : (deriv h 0).re = 0) (him : (deriv h 0).im < 0) :
    ∀ᶠ w in 𝓝[≠] 0, ∀ z : ℂ, z.im ∈ Ioo (-1 / 4) (5 / 4) → cexp (π * z) = w →
      h w ∈ slitPlane := by
  set d := deriv h 0
  have hd₀ : d ≠ 0 := fun h => by simp [h] at him
  have hq : Tendsto (fun w => h w / w / d) (𝓝[≠] 0) (𝓝 1) := by
    have h₁ := hh.differentiableAt.hasDerivAt.tendsto_slope_zero.div_const d
    rw [div_self hd₀] at h₁
    exact h₁.congr fun w => by simp [h₀, div_eq_inv_mul]
  have harg := (continuousAt_arg one_mem_slitPlane).abs.tendsto.comp hq
  rw [arg_one, abs_zero] at harg
  filter_upwards [harg.eventually (gt_mem_nhds (show 0 < π / 4 by positivity)),
    hq.eventually_ne one_ne_zero, self_mem_nhdsWithin] with w hw hw₁ hw₀ z hz hzw
  -- the leading term `w * d` has argument `π * z.im - π / 2`
  have hwd : w * d = ((-d.im : ℝ) : ℂ) * cexp (π * z - π / 2 * I) := by
    have hdI : d = ((-d.im : ℝ) : ℂ) * -I := Complex.ext (by simp [hre]) (by simp)
    rw [Complex.exp_sub, exp_pi_div_two_mul_I, hzw, div_I]
    nth_rw 1 [hdI]
    ring
  have him' : (π * z - π / 2 * I : ℂ).im = π * z.im - π / 2 := by
    simp [← ofReal_ofNat, ← ofReal_div]
  have hlt : |π * z.im - π / 2| < 3 * π / 4 := by
    rw [abs_lt]
    constructor <;> nlinarith [Real.pi_pos, hz.1, hz.2]
  have hwarg : |(w * d).arg| < 3 * π / 4 := by
    rwa [hwd, arg_ofReal_mul (neg_pos.2 him),
      abs_arg_exp_of_abs_im_le (him' ▸ hlt.le.trans (by linarith [Real.pi_pos])), him']
  have hfac : h w = w * d * (h w / w / d) := by field_simp [show w ≠ 0 from hw₀]
  have h₁ := abs_lt.1 hwarg
  have h₂ : -(π / 4) < (h w / w / d).arg ∧ (h w / w / d).arg < π / 4 := abs_lt.1 hw
  have hwd₀ : w * d ≠ 0 := mul_ne_zero hw₀ hd₀
  rw [mem_slitPlane_iff_arg, hfac,
    arg_mul hwd₀ hw₁ ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩]
  exact ⟨by linarith [h₁.2, h₂.2], mul_ne_zero hwd₀ hw₁⟩

/-- **Asymptotics at an end of the strip.** If `h` is holomorphic at `0` with a simple zero and
derivative on the negative imaginary axis, and `φ` is holomorphic at `0` with nonzero derivative,
then for `-1/4 < Im z < 5/4` and small `exp (π z)` the function `z ↦ φ (h (exp (π z)) ^ β)` is
holomorphic with derivative comparable to `exp (π β Re z)`. -/
private theorem exists_bounds_deriv_comp_cpow_exp {h φ : ℂ → ℂ} {β : ℝ} (hβ : 0 < β)
    (hh : AnalyticAt ℂ h 0) (h₀ : h 0 = 0) (hre : (deriv h 0).re = 0) (him : (deriv h 0).im < 0)
    (hφ : AnalyticAt ℂ φ 0) (hφ' : deriv φ 0 ≠ 0) :
    ∃ c > 0, ∃ C : ℝ, ∀ᶠ w in 𝓝[≠] 0, ∀ z : ℂ, z.im ∈ Ioo (-1 / 4) (5 / 4) → cexp (π * z) = w →
      DifferentiableAt ℂ (fun z => φ (h (cexp (π * z)) ^ (β : ℂ))) z ∧
      c * rexp (π * β * z.re) ≤ ‖deriv (fun z => φ (h (cexp (π * z)) ^ (β : ℂ))) z‖ ∧
      ‖deriv (fun z => φ (h (cexp (π * z)) ^ (β : ℂ))) z‖ ≤ C * rexp (π * β * z.re) := by
  have hd₀ : deriv h 0 ≠ 0 := fun h => by simp [h] at him
  have hq : Tendsto (fun w => ‖h w / w‖) (𝓝[≠] 0) (𝓝 ‖deriv h 0‖) :=
    (hh.differentiableAt.hasDerivAt.tendsto_slope_zero.congr
      fun w => by simp [h₀, div_eq_inv_mul]).norm
  have hpow : Tendsto (fun w => h w ^ (β : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    have h₁ : ContinuousAt (fun w => h w ^ (β : ℂ)) 0 :=
      (continuousAt_cpow_const_of_re_pos (by simp [h₀]) (by simpa using hβ)).comp hh.continuousAt
    have h₂ := h₁.tendsto
    rw [h₀, zero_cpow (ofReal_ne_zero.2 hβ.ne')] at h₂
    exact h₂.mono_left nhdsWithin_le_nhds
  -- the derivative divided by `exp (π β Re z)` depends on `w = exp (π z)` only, and has a limit
  set G : ℂ → ℝ := fun w => ‖deriv φ (h w ^ (β : ℂ))‖ * (β * ‖h w / w‖ ^ (β - 1) *
    (‖deriv h w‖ * π))
  set G₀ : ℝ := ‖deriv φ 0‖ * (β * ‖deriv h 0‖ ^ (β - 1) * (‖deriv h 0‖ * π))
  have hd : 0 < ‖deriv h 0‖ := norm_pos_iff.2 hd₀
  have _hφd : 0 < ‖deriv φ 0‖ := norm_pos_iff.2 hφ'
  have hG₀ : 0 < G₀ := by positivity
  have hG : Tendsto G (𝓝[≠] 0) (𝓝 G₀) :=
    ((hφ.deriv.continuousAt.tendsto.comp hpow).norm).mul
      (((hq.rpow_const (.inl hd.ne')).const_mul β).mul
        ((hh.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm.mul_const π))
  refine ⟨G₀ / 2, half_pos hG₀, 2 * G₀, ?_⟩
  filter_upwards [hG.eventually (lt_mem_nhds (half_lt_self hG₀)),
    hG.eventually (gt_mem_nhds (show G₀ < 2 * G₀ by linarith)),
    eventually_mem_slitPlane hh h₀ hre him, hpow.eventually hφ.eventually_analyticAt,
    nhdsWithin_le_nhds hh.eventually_analyticAt] with w hw₁ hw₂ hslit hφw hhw z hz hzw
  have hexp : HasDerivAt (fun z : ℂ => cexp (π * z)) (cexp (π * z) * π) z := by
    simpa using ((hasDerivAt_id z).const_mul (π : ℂ)).cexp
  subst hzw
  have hder := hφw.differentiableAt.hasDerivAt.comp z
    ((hhw.differentiableAt.hasDerivAt.comp z hexp).cpow_const (c := (β : ℂ)) (hslit z hz rfl))
  have hn : ‖cexp (π * z)‖ = rexp (π * z.re) := by simp [norm_exp]
  have hnorm : ‖deriv (fun z => φ (h (cexp (π * z)) ^ (β : ℂ))) z‖ =
      G (cexp (π * z)) * rexp (π * β * z.re) := by
    have hw : ‖h (cexp (π * z))‖ = ‖h (cexp (π * z)) / cexp (π * z)‖ * ‖cexp (π * z)‖ := by
      rw [← norm_mul, div_mul_cancel₀ _ (exp_ne_zero _)]
    have hβ' : rexp (π * β * z.re) = ‖cexp (π * z)‖ ^ (β - 1) * ‖cexp (π * z)‖ := by
      rw [← Real.rpow_add_one (norm_ne_zero_iff.2 (exp_ne_zero _)), sub_add_cancel, hn,
        ← Real.exp_mul]
      ring_nf
    rw [show (fun z => φ (h (cexp (π * z)) ^ (β : ℂ))) =
      φ ∘ fun z => (h ∘ fun z => cexp (π * z)) z ^ (β : ℂ) from rfl, hder.deriv, hβ']
    simp only [norm_mul, G, Function.comp_apply]
    rw [show (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real, hw,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_real, norm_real,
      Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg Real.pi_pos.le]
    ring
  refine ⟨hder.differentiableAt, ?_, ?_⟩ <;> rw [hnorm] <;> gcongr

/-! ### Strip maps with corners at the ends -/

/-- A conformal map `u` of the strip into `Ω`, continuous and injective up to the boundary lines,
which it sends to analytic boundary points, with analytic corners at the limits of both ends. -/
private structure IsCornerStrip (Ω : Set ℂ) (θ₁ θ₂ : ℝ) (x y : ℂ) (u : ℂ → ℂ) : Prop where
  left_mem : θ₁ ∈ Ioo 0 (2 * π)
  right_mem : θ₂ ∈ Ioo 0 (2 * π)
  left_corner : HasAnalyticCornerAt Ω θ₁ x
  right_corner : HasAnalyticCornerAt Ω θ₂ y
  edge : ∀ z : ℂ, z.im = 0 ∨ z.im = 1 → HasAnalyticCornerAt Ω π (u z)
  continuousOn : ContinuousOn u {z | z.im ∈ Icc 0 1}
  differentiableOn : DifferentiableOn ℂ u {z | z.im ∈ Ioo 0 1}
  injOn : InjOn u {z | z.im ∈ Icc 0 1}
  mapsTo : MapsTo u {z | z.im ∈ Ioo 0 1} Ω
  mem_frontier : ∀ z : ℂ, z.im = 0 ∨ z.im = 1 → u z ∈ frontier Ω
  notMem : ∀ z : ℂ, z.im ∈ Icc 0 1 → u z ∉ ({x, y} : Set ℂ)
  tendsto_left : Tendsto u (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 x)
  tendsto_right : Tendsto u (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 y)

namespace IsCornerStrip

variable {Ω : Set ℂ} {θ₁ θ₂ : ℝ} {x y : ℂ} {u : ℂ → ℂ}

/-- The reflection `z ↦ I - z` exchanges the two boundary lines and the two ends. -/
private theorem reflect (h : IsCornerStrip Ω θ₁ θ₂ x y u) :
    IsCornerStrip Ω θ₂ θ₁ y x fun z => u (I - z) where
  left_mem := h.right_mem
  right_mem := h.left_mem
  left_corner := h.right_corner
  right_corner := h.left_corner
  edge z hz := h.edge _ (by rcases hz with hz | hz <;> simp [hz])
  continuousOn := h.continuousOn.comp (by fun_prop) bijOn_I_sub_closedStrip.mapsTo
  differentiableOn := h.differentiableOn.comp (by fun_prop) bijOn_I_sub_strip.mapsTo
  injOn := h.injOn.comp bijOn_I_sub_closedStrip.injOn bijOn_I_sub_closedStrip.mapsTo
  mapsTo := h.mapsTo.comp bijOn_I_sub_strip.mapsTo
  mem_frontier z hz := h.mem_frontier _ (by rcases hz with hz | hz <;> simp [hz])
  notMem z hz := pair_comm x y ▸ h.notMem _ (bijOn_I_sub_closedStrip.mapsTo hz)
  tendsto_left := h.tendsto_right.comp (tendsto_comap_re_inf_principal (by simp)
    bijOn_I_sub_closedStrip.mapsTo tendsto_neg_atBot_atTop)
  tendsto_right := h.tendsto_left.comp (tendsto_comap_re_inf_principal (by simp)
    bijOn_I_sub_closedStrip.mapsTo tendsto_neg_atTop_atBot)

/-- In the coordinate `w = exp (π z)`, with inverse `w ↦ log w / π`, the strip map extends
continuously to `w = 0` by the value `x`. -/
private theorem continuousOn_update_comp_log (h : IsCornerStrip Ω θ₁ θ₂ x y u)
    (hL : MapsTo (fun w : ℂ => log w / π) ({w | 0 ≤ w.im} \ {0}) {z | z.im ∈ Icc 0 1}) :
    ContinuousOn (Function.update (u ∘ fun w : ℂ => log w / π) 0 x) {w | 0 ≤ w.im} := by
  refine continuousOn_update_iff.2 ⟨h.continuousOn.comp
    (continuousOn_log_im_nonneg_ne_zero.div_const _) hL, fun _ => ?_⟩
  refine h.tendsto_left.comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩)
  · have h₁ : Tendsto (fun w : ℂ => Real.log ‖w‖ / π) (𝓝[≠] 0) atBot :=
      (Real.tendsto_log_nhdsNE_zero.comp (tendsto_norm_nhdsNE_zero.mono_right
        (nhdsWithin_mono _ fun _ => ne_of_gt))).atBot_div_const Real.pi_pos
    refine (h₁.mono_left (nhdsWithin_mono _
      fun w (hw : w ∈ {w : ℂ | 0 ≤ w.im} \ {0}) => hw.2)).congr fun w => ?_
    simp [div_ofReal_re, log_re]
  · filter_upwards [self_mem_nhdsWithin] with w hw using hL hw

/-- In the coordinate `w = exp (π z)` the strip map is a conformal map of a half-disc at the
analytic corner `x`, hence a power there. -/
private theorem exists_eqOn_comp_cpow_exp (h : IsCornerStrip Ω θ₁ θ₂ x y u) :
    ∃ s > 0, ∃ k φ : ℂ → ℂ, AnalyticAt ℂ k 0 ∧ k 0 = 0 ∧ (deriv k 0).re = 0 ∧
      (deriv k 0).im < 0 ∧ AnalyticAt ℂ φ 0 ∧ deriv φ 0 ≠ 0 ∧
      ∀ z : ℂ, z.im ∈ Icc 0 1 → ‖cexp (π * z)‖ < s →
        φ (k (cexp (π * z)) ^ ((θ₁ / π : ℝ) : ℂ)) = u z := by
  set L : ℂ → ℂ := fun w => log w / π
  have hinv := invOn_log_sub_div_pi_exp_pi_mul_add 0
  have hL := (bijOn_exp_pi_mul_add_closedStrip 0).symm hinv.symm
  have hLo := (bijOn_exp_pi_mul_add_strip 0).symm (invOn_log_sub_div_pi_exp_pi_mul_add_strip 0).symm
  have hbd : {z : ℂ | z.im = 0 ∨ z.im = 1} ⊆ {z | z.im ∈ Icc 0 1} := by
    rintro z (hz | hz) <;> simp [hz]
  have hreal : {w : ℂ | w.im = 0} \ {((0 : ℝ) : ℂ)} ⊆ {w | 0 ≤ w.im} \ {((0 : ℝ) : ℂ)} :=
    sdiff_subset_sdiff_left fun w (hw : w.im = 0) => hw.ge
  have hLb := (bijOn_exp_pi_mul_add_strip_boundary 0).symm (hinv.symm.mono hreal hbd)
  simp only [ofReal_zero, sub_zero, add_zero] at hinv hL hLo hLb
  set g : ℂ → ℂ := Function.update (u ∘ L) 0 x
  have hg {w : ℂ} (hw : w ≠ 0) : g w = u (L w) := Function.update_of_ne hw _ _
  have hg₀ : g 0 = x := Function.update_self _ _ _
  have hgc : ContinuousOn g {w | 0 ≤ w.im} := h.continuousOn_update_comp_log hL.mapsTo
  have hgi : InjOn g {w | 0 ≤ w.im} := by
    intro w hw w' hw' hww
    by_cases h0 : w = 0 <;> by_cases h0' : w' = 0
    · rw [h0, h0']
    · rw [h0, hg₀, hg h0'] at hww
      exact absurd (.inl hww.symm) (h.notMem _ (hL.mapsTo ⟨hw', h0'⟩))
    · rw [h0', hg₀, hg h0] at hww
      exact absurd (.inl hww) (h.notMem _ (hL.mapsTo ⟨hw, h0⟩))
    · rw [hg h0, hg h0'] at hww
      exact hL.injOn ⟨hw, h0⟩ ⟨hw', h0'⟩
        (h.injOn (hL.mapsTo ⟨hw, h0⟩) (hL.mapsTo ⟨hw', h0'⟩) hww)
  have hne {w : ℂ} (hw : 0 < w.im) : w ≠ 0 := by rintro rfl; simp at hw
  have hgd : DifferentiableOn ℂ g {w | 0 < w.im} := by
    refine (h.differentiableOn.comp (fun w hw => ?_) hLo.mapsTo).congr fun w hw => hg (hne hw)
    exact ((DifferentiableAt.clog differentiableAt_id
      (.inr (ne_of_gt hw))).div_const _).differentiableWithinAt
  obtain ⟨s, hs, k, φ, hk, -, hk₀, hre, him, hφ, hφ', heq⟩ :=
    HasAnalyticCornerAt.exists_eqOn_comp_cpow (g := g) (x := 0) (r := 1) (Ω := Ω) (θ := θ₁)
      (by simpa [hg₀] using h.left_corner) h.left_mem one_pos (hgc.mono inter_subset_right)
      (hgd.mono inter_subset_right) (hgi.mono inter_subset_right)
      (fun w hw => hg (hne hw.2) ▸ h.mapsTo (hLo.mapsTo hw.2)) fun w _ hw hw₀ => by
        rw [ofReal_zero] at hw₀
        exact hg hw₀ ▸ h.mem_frontier _ (hLb.mapsTo ⟨hw, hw₀⟩)
  rw [ofReal_zero] at hk hk₀ hre him heq
  refine ⟨s, hs.1, k, φ, hk.analyticAt (ball_mem_nhds _ hs.1), hk₀, hre, him, hφ, hφ',
    fun z hz hzs => ?_⟩
  have hz' := (bijOn_exp_pi_mul_add_closedStrip 0).mapsTo hz
  simp only [ofReal_zero, add_zero] at hz'
  exact (heq ⟨by simpa using hzs, hz'.1⟩).trans ((hg hz'.2).trans (congrArg u (hinv.1 hz)))

/-- **The strip map near an end.** Near the negative end, the strip map extends holomorphically to
`-1/4 < Im z < 5/4`, with derivative comparable to `exp (θ₁ Re z)`. -/
private theorem exists_end_extension (h : IsCornerStrip Ω θ₁ θ₂ x y u) :
    ∃ R : ℝ, ∃ c > 0, ∃ C : ℝ, ∃ E : ℂ → ℂ,
      EqOn E u {z | z.re < R ∧ z.im ∈ Icc 0 1} ∧
      ∀ z : ℂ, z.re < R → z.im ∈ Ioo (-1 / 4) (5 / 4) → DifferentiableAt ℂ E z ∧
        c * rexp (θ₁ * z.re) ≤ ‖deriv E z‖ ∧ ‖deriv E z‖ ≤ C * rexp (θ₁ * z.re) := by
  obtain ⟨s, hs, k, φ, hk, hk₀, hre, him, hφ, hφ', heq⟩ := h.exists_eqOn_comp_cpow_exp
  obtain ⟨c, hc, C, hb⟩ := exists_bounds_deriv_comp_cpow_exp
    (div_pos h.left_mem.1 Real.pi_pos) hk hk₀ hre him hφ hφ'
  obtain ⟨t, ht, htb⟩ := mem_nhdsWithin_iff.1 hb
  have hlt {z : ℂ} {a : ℝ} (ha : 0 < a) (hz : z.re < Real.log a / π) : ‖cexp (π * z)‖ < a := by
    rw [lt_div_iff₀ Real.pi_pos] at hz
    simpa [norm_exp, mul_comm] using (Real.lt_log_iff_exp_lt ha).1 hz
  refine ⟨min (Real.log s / π) (Real.log t / π), c, hc, C,
    fun z => φ (k (cexp (π * z)) ^ ((θ₁ / π : ℝ) : ℂ)),
    fun z hz => heq z hz.2 (hlt hs (hz.1.trans_le (min_le_left _ _))), fun z hz hzi => ?_⟩
  have h₁ := htb ⟨by simpa using hlt ht (hz.trans_le (min_le_right _ _)), exp_ne_zero _⟩ z hzi rfl
  rwa [mul_div_cancel₀ _ Real.pi_ne_zero] at h₁

/-! ### Extension past the boundary lines -/

/-- The strip map extends conformally past each point of the lower boundary line. -/
private theorem exists_extension_ball (h : IsCornerStrip Ω θ₁ θ₂ x y u) (a : ℝ) :
    ∃ r > 0, ∃ F : ℂ → ℂ, (∀ z ∈ ball (a : ℂ) r, DifferentiableAt ℂ F z ∧ deriv F z ≠ 0) ∧
      EqOn F u (ball (a : ℂ) r ∩ {z | 0 ≤ z.im}) := by
  have him {z : ℂ} (hz : z ∈ ball (a : ℂ) 1) : z.im < 1 := by
    have h₁ := (abs_im_le_norm (z - a)).trans_lt (by simpa [dist_eq_norm] using hz)
    simpa using (le_abs_self _).trans_lt h₁
  have hcl : ball (a : ℂ) 1 ∩ {z | 0 ≤ z.im} ⊆ {z | z.im ∈ Icc 0 1} :=
    fun z hz => ⟨hz.2, (him hz.1).le⟩
  have hop : ball (a : ℂ) 1 ∩ {z | 0 < z.im} ⊆ {z | z.im ∈ Ioo 0 1} :=
    fun z hz => ⟨hz.2, him hz.1⟩
  obtain ⟨s, hs, k, φ, hk, hk', hk₀, -, -, hφ, hφ', heq⟩ :=
    (h.edge a (by simp)).exists_eqOn_comp_cpow ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ one_pos
      (h.continuousOn.mono hcl) (h.differentiableOn.mono hop) (h.injOn.mono hcl)
      (h.mapsTo.mono_left hop)
      fun z _ hz _ => h.mem_frontier z (.inl hz)
  simp only [div_self Real.pi_ne_zero, ofReal_one, cpow_one] at heq
  have hks := hk.differentiableAt (ball_mem_nhds _ hs.1)
  have hev : ∀ᶠ z in 𝓝 (a : ℂ), AnalyticAt ℂ φ (k z) ∧ deriv φ (k z) ≠ 0 :=
    (hk₀ ▸ hks.continuousAt.tendsto : Tendsto k (𝓝 (a : ℂ)) (𝓝 0)).eventually
      (hφ.eventually_analyticAt.and (hφ.deriv.continuousAt.eventually_ne hφ'))
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem hev (ball_mem_nhds _ hs.1))
  refine ⟨r, hr, φ ∘ k, fun z hz => ?_, fun z hz => heq ⟨(hrs hz.1).2, hz.2⟩⟩
  have h₁ := hk.differentiableAt (isOpen_ball.mem_nhds (hrs hz).2)
  have h₂ := (hrs hz).1.1.differentiableAt
  refine ⟨h₂.comp z h₁, ?_⟩
  rw [deriv_comp z h₂ h₁]
  exact mul_ne_zero (hrs hz).1.2 (hk' z (hrs hz).2)

/-- The radius of the disc in `exists_extension_ball` may be chosen independent of its centre. -/
private theorem exists_extension_ball_uniform (h : IsCornerStrip Ω θ₁ θ₂ x y u) :
    ∃ δ > 0, ∀ a : ℝ, ∃ F : ℂ → ℂ,
      (∀ z ∈ ball (a : ℂ) δ, DifferentiableAt ℂ F z ∧ deriv F z ≠ 0) ∧
      EqOn F u (ball (a : ℂ) δ ∩ {z | 0 ≤ z.im}) := by
  obtain ⟨R₁, c₁, hc₁, _, E₁, hE₁, hE₁'⟩ := h.exists_end_extension
  obtain ⟨R₂, c₂, hc₂, _, E₂, hE₂, hE₂'⟩ := h.reflect.exists_end_extension
  have hball {a : ℝ} {z : ℂ} (hz : z ∈ ball (a : ℂ) (1 / 4)) :
      |z.re - a| < 1 / 4 ∧ |z.im| < 1 / 4 := by
    rw [mem_ball, dist_eq_norm] at hz
    exact ⟨by simpa using (abs_re_le_norm _).trans_lt hz,
      by simpa using (abs_im_le_norm _).trans_lt hz⟩
  have hne {c t A : ℝ} (hc : 0 < c) (hA : c * rexp t ≤ A) : A ≠ 0 :=
    (lt_of_lt_of_le (by positivity) hA).ne'
  -- the middle part of the line is compact
  set K : Set ℂ := ofReal '' Icc (R₁ - 1 / 4) (1 / 4 - R₂)
  choose r hr F hF hFu using h.exists_extension_ball
  obtain ⟨δ, hδ, hδK⟩ := lebesgue_number_lemma_of_metric (s := K)
    (isCompact_Icc.image continuous_ofReal) (fun a : ℝ => isOpen_ball (x := (a : ℂ)) (ε := r a))
    (by rintro _ ⟨a, -, rfl⟩; exact mem_iUnion.2 ⟨a, mem_ball_self (hr a)⟩)
  refine ⟨min δ (1 / 4), by positivity, fun a => ?_⟩
  have hsub₁ : ball (a : ℂ) (min δ (1 / 4)) ⊆ ball (a : ℂ) δ := ball_subset_ball (min_le_left _ _)
  have hsub₂ {z : ℂ} (hz : z ∈ ball (a : ℂ) (min δ (1 / 4))) :
      (-(1 / 4) < z.re - a ∧ z.re - a < 1 / 4) ∧ -(1 / 4) < z.im ∧ z.im < 1 / 4 :=
    (hball (ball_subset_ball (min_le_right _ _) hz)).imp abs_lt.1 abs_lt.1
  rcases lt_or_ge a (R₁ - 1 / 4) with ha₁ | ha₁
  · refine ⟨E₁, fun z hz => ?_, fun z hz => ?_⟩
    · have hz' := hsub₂ hz
      have h₁ := hE₁' z (by linarith) ⟨by linarith, by linarith⟩
      exact ⟨h₁.1, norm_ne_zero_iff.1 (hne hc₁ h₁.2.1)⟩
    · have hz' := hsub₂ hz.1
      exact hE₁ ⟨by linarith, hz.2, by linarith⟩
  rcases lt_or_ge (1 / 4 - R₂) a with ha₂ | ha₂
  · refine ⟨fun z => E₂ (I - z), fun z hz => ?_, fun z hz => ?_⟩
    · have hz' := hsub₂ hz
      have h₁ := hE₂' (I - z) (by simp; linarith) ⟨by simp; linarith, by simp; linarith⟩
      refine ⟨h₁.1.comp z (by fun_prop), ?_⟩
      rw [deriv_comp_const_sub, neg_ne_zero]
      exact norm_ne_zero_iff.1 (hne hc₂ h₁.2.1)
    · have hz' := hsub₂ hz.1
      have h₁ := hE₂ (x := I - z) ⟨by simp; linarith, by simp; linarith, by simpa using hz.2⟩
      simpa using h₁
  · obtain ⟨b, hb⟩ := hδK a ⟨a, ⟨ha₁, ha₂⟩, rfl⟩
    exact ⟨F b, fun z hz => hF b z (hb (hsub₁ hz)), fun z hz => hFu b ⟨hb (hsub₁ hz.1), hz.2⟩⟩

/-- Extensions to discs of one radius centred on the lower boundary line agree with one another, so
they give an extension past the line. -/
private theorem exists_extension_lower (h : IsCornerStrip Ω θ₁ θ₂ x y u) :
    ∃ δ > 0, ∃ v : ℂ → ℂ, EqOn v u {z | 0 ≤ z.im} ∧
      ∀ z : ℂ, z.im ∈ Ioo (-δ) 1 → DifferentiableAt ℂ v z ∧ deriv v z ≠ 0 := by
  obtain ⟨δ, hδ, hF⟩ := h.exists_extension_ball_uniform
  choose F hF hFu using hF
  set v : ℂ → ℂ := fun z => if 0 ≤ z.im then u z else F z.re z
  have hvu : EqOn v u {z | 0 ≤ z.im} := fun z hz => ite_eq_left hz
  have hmem {z : ℂ} (hz : |z.im| < δ) : z ∈ ball (z.re : ℂ) δ := by
    rwa [mem_ball, dist_of_re_eq (by simp), ofReal_im, Real.dist_eq, sub_zero]
  have hvF (a : ℝ) : EqOn v (F a) (ball (a : ℂ) δ) := by
    intro z hz
    rcases le_or_gt 0 z.im with hzi | hzi
    · exact (hvu hzi).trans (hFu a ⟨hz, hzi⟩).symm
    -- both extensions agree with `u` near the conjugate point
    have hzb : z ∈ ball (z.re : ℂ) δ := hmem <| by
      have h₁ := (abs_im_le_norm (z - a)).trans_lt (by simpa [dist_eq_norm] using hz)
      simpa using h₁
    have hconj (b : ℝ) (hb : z ∈ ball (b : ℂ) δ) : starRingEnd ℂ z ∈ ball (b : ℂ) δ := by
      rwa [mem_ball, ← conj_ofReal, dist_conj_conj]
    have hO : IsOpen (ball (z.re : ℂ) δ ∩ ball (a : ℂ) δ) := isOpen_ball.inter isOpen_ball
    have han (b : ℝ) : DifferentiableOn ℂ (F b) (ball (b : ℂ) δ) :=
      fun w hw => (hF b w hw).1.differentiableWithinAt
    refine (ite_eq_right hzi.not_ge).trans <|
      ((han _).mono inter_subset_left |>.analyticOnNhd hO).eqOn_of_preconnected_of_eventuallyEq
        ((han _).mono inter_subset_right |>.analyticOnNhd hO)
        ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
        (z₀ := starRingEnd ℂ z) ⟨hconj _ hzb, hconj _ hz⟩ ?_ ⟨hzb, hz⟩
    filter_upwards [hO.mem_nhds ⟨hconj _ hzb, hconj _ hz⟩,
      (isOpen_lt continuous_const continuous_im).mem_nhds
        (show 0 < (starRingEnd ℂ z).im by simpa using hzi)] with w hw (hwi : 0 < w.im)
    exact (hFu _ ⟨hw.1, hwi.le⟩).trans (hFu _ ⟨hw.2, hwi.le⟩).symm
  refine ⟨δ, hδ, v, hvu, fun z hz => ?_⟩
  rcases le_or_gt z.im 0 with hzi | hzi
  · have hzb := hmem (z := z) (abs_lt.2 ⟨hz.1, by linarith⟩)
    have heq := (hvF z.re).eventuallyEq_of_mem (isOpen_ball.mem_nhds hzb)
    exact ⟨heq.differentiableAt_iff.2 (hF _ z hzb).1, heq.deriv_eq ▸ (hF _ z hzb).2⟩
  · have hO : IsOpen {z : ℂ | z.im ∈ Ioo 0 1} := isOpen_Ioo.preimage continuous_im
    have hsub : {z : ℂ | z.im ∈ Ioo 0 1} ⊆ {z | z.im ∈ Icc 0 1} :=
      fun _ hw => Ioo_subset_Icc_self hw
    have hzO : z ∈ {z : ℂ | z.im ∈ Ioo 0 1} := ⟨hzi, hz.2⟩
    have heq : v =ᶠ[𝓝 z] u := by
      filter_upwards [hO.mem_nhds hzO] with w (hw : w.im ∈ Ioo 0 1) using hvu hw.1.le
    exact ⟨heq.differentiableAt_iff.2 (h.differentiableOn.differentiableAt (hO.mem_nhds hzO)),
      heq.deriv_eq ▸ deriv_ne_zero_of_injOn h.differentiableOn hO
        (h.injOn.mono hsub) hzO⟩

/-- The strip map extends conformally past both boundary lines. -/
private theorem exists_extension (h : IsCornerStrip Ω θ₁ θ₂ x y u) :
    ∃ δ ∈ Ioc 0 (1 / 4 : ℝ), ∃ v : ℂ → ℂ, EqOn v u {z | z.im ∈ Icc 0 1} ∧
      ∀ z : ℂ, z.im ∈ Ioo (-δ) (1 + δ) → DifferentiableAt ℂ v z ∧ deriv v z ≠ 0 := by
  obtain ⟨δ₁, hδ₁, v₁, hv₁, hv₁'⟩ := h.exists_extension_lower
  obtain ⟨δ₂, hδ₂, v₂, hv₂, hv₂'⟩ := h.reflect.exists_extension_lower
  set v : ℂ → ℂ := fun z => if z.im ≤ 1 then v₁ z else v₂ (I - z)
  have hlow : EqOn v v₁ {z | z.im < 1} := fun z hz => ite_eq_left (le_of_lt hz)
  have hupp : EqOn v (fun z => v₂ (I - z)) {z | 0 < z.im} := fun z (hz : 0 < z.im) => by
    rcases le_or_gt z.im 1 with hz₁ | hz₁
    · have h₁ : v₂ (I - z) = u (I - (I - z)) := hv₂ (by simpa using hz₁)
      exact ((ite_eq_left hz₁).trans (hv₁ hz.le)).trans (by simp only [h₁, sub_sub_cancel])
    · exact ite_eq_right hz₁.not_ge
  refine ⟨min (min δ₁ δ₂) (1 / 4), ⟨by positivity, min_le_right _ _⟩, v,
    fun z hz => (ite_eq_left hz.2).trans (hv₁ hz.1), fun z hz => ?_⟩
  have hle₁ : min (min δ₁ δ₂) (1 / 4) ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₂ : min (min δ₁ δ₂) (1 / 4) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  rcases lt_or_ge z.im 1 with hz₁ | hz₁
  · have heq := hlow.eventuallyEq_of_mem ((isOpen_lt continuous_im continuous_const).mem_nhds hz₁)
    have h₁ := hv₁' z ⟨by linarith [hz.1], hz₁⟩
    exact ⟨heq.differentiableAt_iff.2 h₁.1, heq.deriv_eq ▸ h₁.2⟩
  · have heq := hupp.eventuallyEq_of_mem
      ((isOpen_lt continuous_const continuous_im).mem_nhds (show 0 < z.im by linarith))
    have h₁ := hv₂' (I - z) ⟨by simp; linarith [hz.2], by simp; linarith⟩
    refine ⟨heq.differentiableAt_iff.2 (h₁.1.comp z (by fun_prop)), ?_⟩
    rw [heq.deriv_eq, deriv_comp_const_sub, neg_ne_zero]
    exact h₁.2

/-! ### Bounds on the derivative -/

/-- Any holomorphic extension of the strip map has derivative comparable to `exp (θ₁ Re z)` near the
negative end. -/
private theorem exists_bounds_left (h : IsCornerStrip Ω θ₁ θ₂ x y u) {δ : ℝ}
    (hδ : δ ∈ Ioc 0 (1 / 4 : ℝ)) {v : ℂ → ℂ} (hvu : EqOn v u {z | z.im ∈ Icc 0 1})
    (hv : ∀ z : ℂ, z.im ∈ Ioo (-δ) (1 + δ) → DifferentiableAt ℂ v z) :
    ∃ R : ℝ, ∃ c > 0, ∃ C : ℝ, ∀ z : ℂ, z.re < R → z.im ∈ Ioo (-δ) (1 + δ) →
      c * rexp (θ₁ * z.re) ≤ ‖deriv v z‖ ∧ ‖deriv v z‖ ≤ C * rexp (θ₁ * z.re) := by
  obtain ⟨R, c, hc, C, E, hEu, hE⟩ := h.exists_end_extension
  have hE' (z : ℂ) (hz : z.re < R) (hzi : z.im ∈ Ioo (-δ) (1 + δ)) :=
    hE z hz ⟨by linarith [hzi.1, hδ.2], by linarith [hzi.2, hδ.2]⟩
  set S : Set ℂ := {z | z.re < R} ∩ im ⁻¹' Ioo (-δ) (1 + δ)
  have hSo : IsOpen S := (isOpen_lt continuous_re continuous_const).inter
    (isOpen_Ioo.preimage continuous_im)
  have hSc : Convex ℝ S := (convex_halfSpace_re_lt R).inter
    ((convex_Ioo _ _).linear_preimage imLm)
  have heq : EqOn v E S := by
    have hO : IsOpen ({z : ℂ | z.re < R} ∩ im ⁻¹' Ioo 0 1) :=
      (isOpen_lt continuous_re continuous_const).inter (isOpen_Ioo.preimage continuous_im)
    have hz₀ : (⟨R - 1, 1 / 2⟩ : ℂ) ∈ {z : ℂ | z.re < R} ∩ im ⁻¹' Ioo 0 1 := by
      constructor <;> norm_num
    refine (DifferentiableOn.analyticOnNhd (s := S)
      (fun z hz => (hv z hz.2).differentiableWithinAt)
      hSo).eqOn_of_preconnected_of_eventuallyEq (DifferentiableOn.analyticOnNhd (s := S)
        (fun z hz => (hE' z hz.1 hz.2).1.differentiableWithinAt) hSo) hSc.isPreconnected
      (z₀ := ⟨R - 1, 1 / 2⟩) ⟨hz₀.1, by constructor <;> simp <;> linarith [hδ.1]⟩ ?_
    filter_upwards [hO.mem_nhds hz₀] with z hz
    exact (hvu (Ioo_subset_Icc_self hz.2)).trans (hEu ⟨hz.1, Ioo_subset_Icc_self hz.2⟩).symm
  refine ⟨R, c, hc, C, fun z hz hzi => ?_⟩
  rw [(heq.eventuallyEq_of_mem (hSo.mem_nhds ⟨hz, hzi⟩)).deriv_eq]
  exact (hE' z hz hzi).2

/-- On a compact part of the strip, a nowhere vanishing derivative is comparable to any positive
continuous weight. -/
private theorem exists_bounds_middle {δ : ℝ} (hδ : 0 < δ) {v : ℂ → ℂ} {W : ℂ → ℝ}
    (hv : ∀ z : ℂ, z.im ∈ Ioo (-δ) (1 + δ) → DifferentiableAt ℂ v z ∧ deriv v z ≠ 0)
    (hWc : Continuous W) (hW : ∀ z, 0 < W z) (M : ℝ) :
    ∃ c > 0, ∃ C : ℝ, ∀ z : ℂ, z.re ∈ Icc (-M) M → z.im ∈ Icc (-(δ / 2)) (1 + δ / 2) →
      c * W z ≤ ‖deriv v z‖ ∧ ‖deriv v z‖ ≤ C * W z := by
  set K : Set ℂ := Icc (-M) M ×ℂ Icc (-(δ / 2)) (1 + δ / 2)
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKS : K ⊆ im ⁻¹' Ioo (-δ) (1 + δ) :=
    fun z hz => ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hcont : ContinuousOn (fun z => ‖deriv v z‖ / W z) K := by
    have h₁ : ContinuousOn (deriv v) (im ⁻¹' Ioo (-δ) (1 + δ)) := (DifferentiableOn.deriv
      (fun z hz => (hv z hz).1.differentiableWithinAt)
      (isOpen_Ioo.preimage continuous_im)).continuousOn
    exact (h₁.mono hKS).norm.div hWc.continuousOn fun z _ => (hW z).ne'
  obtain ⟨c, hc, hb⟩ := hK.exists_forall_le' (a := 0) hcont fun z hz =>
    div_pos (norm_pos_iff.2 (hv z (hKS hz)).2) (hW z)
  obtain ⟨C, hC⟩ := hK.bddAbove_image hcont
  exact ⟨c, hc, C, fun z hz hzi => ⟨(le_div_iff₀ (hW z)).1 (hb z ⟨hz, hzi⟩),
    (div_le_iff₀ (hW z)).1 (hC (mem_image_of_mem _ ⟨hz, hzi⟩))⟩⟩

/-- The strip map extends past both boundary lines with the corner asymptotics at both ends. -/
private theorem exists_extension_bounds (h : IsCornerStrip Ω θ₁ θ₂ x y u) :
    ∃ ε > 0, ∃ c > 0, ∃ C : ℝ, ∃ v : ℂ → ℂ, EqOn v u {z | z.im ∈ Icc 0 1} ∧
      DifferentiableOn ℂ v (im ⁻¹' Ioo (-ε) (1 + ε)) ∧
      ∀ z ∈ im ⁻¹' Ioo (-ε) (1 + ε),
        c * rexp (min (θ₁ * z.re) (-(θ₂ * z.re))) ≤ ‖deriv v z‖ ∧
        ‖deriv v z‖ ≤ C * rexp (min (θ₁ * z.re) (-(θ₂ * z.re))) := by
  obtain ⟨δ, hδ, v, hvu, hv⟩ := h.exists_extension
  obtain ⟨R₁, c₁, hc₁, C₁, hb₁⟩ := h.exists_bounds_left hδ hvu fun z hz => (hv z hz).1
  obtain ⟨R₂, c₂, hc₂, C₂, hb₂⟩ := h.reflect.exists_bounds_left hδ (v := fun z => v (I - z))
    (fun z hz => hvu (bijOn_I_sub_closedStrip.mapsTo hz)) fun z hz =>
      (hv (I - z) ⟨by simp; linarith [hz.2], by simp; linarith [hz.1]⟩).1.comp z (by fun_prop)
  set W : ℂ → ℝ := fun z => rexp (min (θ₁ * z.re) (-(θ₂ * z.re)))
  have hW (z : ℂ) : 0 < W z := Real.exp_pos _
  set M : ℝ := max 0 (max (-R₁) (-R₂)) + 1
  have hM₀ : 0 < M := by positivity
  have hM₁ : -R₁ < M := by
    linarith [le_max_right 0 (max (-R₁) (-R₂)), le_max_left (-R₁) (-R₂)]
  have hM₂ : -R₂ < M := by
    linarith [le_max_right 0 (max (-R₁) (-R₂)), le_max_right (-R₁) (-R₂)]
  obtain ⟨c₀, hc₀, C₀, hb₀⟩ := exists_bounds_middle hδ.1 hv (W := W) (by fun_prop) hW M
  refine ⟨δ / 2, half_pos hδ.1, min c₀ (min c₁ c₂), by positivity, max C₀ (max C₁ C₂), v, hvu,
    fun z hz => (hv z ⟨by linarith [hz.1, hδ.1], by linarith [hz.2, hδ.1]⟩).1
      |>.differentiableWithinAt, fun z hz => ?_⟩
  have hzS : z.im ∈ Ioo (-δ) (1 + δ) := ⟨by linarith [hz.1, hδ.1], by linarith [hz.2, hδ.1]⟩
  have hθ₁ := h.left_mem.1
  have hθ₂ := h.right_mem.1
  -- it suffices to have the bounds with one of the three pairs of constants
  suffices H : ∃ c C, min c₀ (min c₁ c₂) ≤ c ∧ C ≤ max C₀ (max C₁ C₂) ∧
      c * W z ≤ ‖deriv v z‖ ∧ ‖deriv v z‖ ≤ C * W z by
    obtain ⟨c, C, hc, hC, h₁, h₂⟩ := H
    exact ⟨(mul_le_mul_of_nonneg_right hc (hW z).le).trans h₁,
      h₂.trans (mul_le_mul_of_nonneg_right hC (hW z).le)⟩
  rcases lt_or_ge z.re (-M) with hzM | hzM
  · refine ⟨c₁, C₁, by simp, by simp, ?_⟩
    have hmin : W z = rexp (θ₁ * z.re) := by
      simp only [W]
      rw [min_eq_left (by nlinarith)]
    rw [hmin]
    exact hb₁ z (by linarith) hzS
  rcases lt_or_ge M z.re with hzM' | hzM'
  · refine ⟨c₂, C₂, by simp, by simp, ?_⟩
    have hmin : W z = rexp (θ₂ * (I - z).re) := by
      simp only [W]
      rw [min_eq_right (by nlinarith)]
      simp
    have h₁ := hb₂ (I - z) (by simp; linarith)
      ⟨by simp; linarith [hzS.2], by simp; linarith [hzS.1]⟩
    rwa [deriv_comp_const_sub, norm_neg, sub_sub_cancel, ← hmin] at h₁
  · exact ⟨c₀, C₀, by simp, by simp, hb₀ z ⟨hzM, hzM'⟩ ⟨hz.1.le, hz.2.le⟩⟩

end IsCornerStrip

/-- **Corner asymptotics of a strip map.** Let `u` be holomorphic on the open strip `0 < Im z < 1`
with values in `Ω`, continuous and injective on the closed strip, with the boundary lines sent to
`frontier Ω`, and let `u` tend to `x` and `y` at the negative and positive ends. Suppose that `Ω`
has analytic corners of openings `θ₁` at `x` and `θ₂` at `y`, both in `(0, 2π)`, and that
`frontier Ω` is an analytic arc near each of its other points. Then `u` extends holomorphically past
both boundary lines, to a strip `-ε < Im z < 1 + ε`, where the derivative of the extension is
comparable to `exp (min (θ₁ Re z) (-θ₂ Re z))`. -/
theorem exists_eqOn_closedStrip_bounds_deriv_of_hasAnalyticCornerAt {Ω : Set ℂ} {θ₁ θ₂ : ℝ}
    {x y : ℂ} {u : ℂ → ℂ} (hθ₁ : θ₁ ∈ Ioo 0 (2 * π)) (hθ₂ : θ₂ ∈ Ioo 0 (2 * π))
    (hx : HasAnalyticCornerAt Ω θ₁ x) (hy : HasAnalyticCornerAt Ω θ₂ y)
    (hΩ : ∀ p ∈ frontier Ω \ {x, y}, HasAnalyticCornerAt Ω π p)
    (huc : ContinuousOn u {z | z.im ∈ Icc 0 1}) (hud : DifferentiableOn ℂ u {z | z.im ∈ Ioo 0 1})
    (hui : InjOn u {z | z.im ∈ Icc 0 1}) (huΩ : MapsTo u {z | z.im ∈ Ioo 0 1} Ω)
    (hub : MapsTo u {z | z.im = 0 ∨ z.im = 1} (frontier Ω))
    (huxy : MapsTo u {z | z.im ∈ Icc 0 1} {x, y}ᶜ)
    (hux : Tendsto u (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 x))
    (huy : Tendsto u (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 y)) :
    ∃ ε > 0, ∃ c > 0, ∃ C : ℝ, ∃ v : ℂ → ℂ, EqOn v u {z | z.im ∈ Icc 0 1} ∧
      DifferentiableOn ℂ v (im ⁻¹' Ioo (-ε) (1 + ε)) ∧
      ∀ z ∈ im ⁻¹' Ioo (-ε) (1 + ε),
        c * rexp (min (θ₁ * z.re) (-(θ₂ * z.re))) ≤ ‖deriv v z‖ ∧
        ‖deriv v z‖ ≤ C * rexp (min (θ₁ * z.re) (-(θ₂ * z.re))) :=
  IsCornerStrip.exists_extension_bounds
    { left_mem := hθ₁
      right_mem := hθ₂
      left_corner := hx
      right_corner := hy
      edge := fun z hz => hΩ _ ⟨hub hz, huxy (by rcases hz with hz | hz <;> simp [hz])⟩
      continuousOn := huc
      differentiableOn := hud
      injOn := hui
      mapsTo := huΩ
      mem_frontier := fun _ hz => hub hz
      notMem := fun _ hz => huxy hz
      tendsto_left := hux
      tendsto_right := huy }

/-- **A Jordan bigon with analytic corners is the image of a strip, with corner asymptotics.** Let
`Ω` be a bounded, connected open subset of `ℂ` whose frontier is a Jordan curve, and let `x ≠ y`.
Suppose that `Ω` has analytic corners of openings `θ₁` at `x` and `θ₂` at
`y`, both in `(0, 2π)`, and that `frontier Ω` is an analytic arc near each of its other points.
Then there is a holomorphic function `u` on a strip `-ε < Im z < 1 + ε` with `|u'|` comparable to
`exp (min (θ₁ Re z) (-θ₂ Re z))`, which maps the open strip `0 < Im z < 1` bijectively onto `Ω`,
the closed strip bijectively onto `closure Ω \ {x, y}` and its boundary lines bijectively onto
`frontier Ω \ {x, y}`, and which tends to `x` and to `y` at the negative and positive ends of the
closed strip. -/
theorem exists_bijOn_strip_bounds_deriv_of_isJordanCurve_frontier {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hΩJ : IsJordanCurve (frontier Ω))
    {x y : ℂ} (hxy : x ≠ y) {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Ioo 0 (2 * π)) (hθ₂ : θ₂ ∈ Ioo 0 (2 * π))
    (hΩx : HasAnalyticCornerAt Ω θ₁ x) (hΩy : HasAnalyticCornerAt Ω θ₂ y)
    (hΩ : ∀ p ∈ frontier Ω \ {x, y}, HasAnalyticCornerAt Ω π p) :
    ∃ ε > 0, ∃ c > 0, ∃ C : ℝ, ∃ u : ℂ → ℂ,
      DifferentiableOn ℂ u (im ⁻¹' Ioo (-ε) (1 + ε)) ∧ BijOn u {z | z.im ∈ Ioo 0 1} Ω ∧
      BijOn u {z | z.im ∈ Icc 0 1} (closure Ω \ {x, y}) ∧
      BijOn u {z | z.im = 0 ∨ z.im = 1} (frontier Ω \ {x, y}) ∧
      Tendsto u (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 x) ∧
      Tendsto u (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 y) ∧
      ∀ z ∈ im ⁻¹' Ioo (-ε) (1 + ε),
        c * rexp (min (θ₁ * z.re) (-(θ₂ * z.re))) ≤ ‖deriv u z‖ ∧
        ‖deriv u z‖ ≤ C * rexp (min (θ₁ * z.re) (-(θ₂ * z.re))) := by
  obtain ⟨u, huc, hud, huΩ, hucl, hub, hux, huy⟩ :=
    exists_continuousOn_bijOn_strip_of_isJordanCurve_frontier hΩo hΩc hΩb hΩJ
      (hΩx.mem_frontier (Ioo_subset_Ioc_self hθ₁)) (hΩy.mem_frontier (Ioo_subset_Ioc_self hθ₂)) hxy
  obtain ⟨ε, hε, c, hc, C, v, hvu, hvd, hb⟩ :=
    exists_eqOn_closedStrip_bounds_deriv_of_hasAnalyticCornerAt hθ₁ hθ₂ hΩx hΩy hΩ huc hud
      hucl.injOn huΩ.mapsTo (fun z hz => (hub.mapsTo hz).1) (fun z hz => (hucl.mapsTo hz).2) hux huy
  have hbd : {z : ℂ | z.im = 0 ∨ z.im = 1} ⊆ {z | z.im ∈ Icc 0 1} := by
    rintro z (hz | hz) <;> simp [hz]
  have hop : {z : ℂ | z.im ∈ Ioo 0 1} ⊆ {z | z.im ∈ Icc 0 1} := fun _ hz => Ioo_subset_Icc_self hz
  have hlim {l : Filter ℂ} : v =ᶠ[l ⊓ 𝓟 {z | z.im ∈ Icc 0 1}] u :=
    hvu.eventuallyEq_of_mem (mem_inf_of_right (mem_principal_self _))
  exact ⟨ε, hε, c, hc, C, v, hvd, huΩ.congr (hvu.mono hop).symm, hucl.congr hvu.symm,
    hub.congr (hvu.mono hbd).symm, hux.congr' hlim.symm, huy.congr' hlim.symm, hb⟩

end TauCeti
