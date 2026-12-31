/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.Reflection.Corner
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Conformal maps at an analytic corner

A set `Ω ⊆ ℂ` has an *analytic corner* of opening `θ` at `p` if some holomorphic coordinate `ψ`
centred at `p` identifies `Ω`, near `p` and away from `p` itself, with the open sector
`{|arg w| < θ / 2}`. A corner of opening `π` is a point at which `Ω` is one side of an analytic arc.

Two analytic arcs crossing at `p` need not be straightened by one holomorphic coordinate, so an
analytic corner is more special than a corner between analytic arcs. In Heegaard Floer homology the
complex structure of the surface may be chosen near the intersection points of the curves, and it
is chosen so that the curves are straight there.

Let `g` be a conformal map of a half-disc onto part of `Ω`, continuous and injective up to the
diameter, taking the centre `x` to the corner `p` and the rest of the diameter to `frontier Ω`. Then
`g = φ ∘ h ^ (θ / π)` near `x`, where `h` is holomorphic with a simple zero at `x` and `φ` is a
holomorphic coordinate at `p`. For `θ = π` this says that `g` continues to a conformal map of a
disc, and in general it gives the asymptotics of `g` and of its derivative at the corner.

## Main definitions

* `TauCeti.HasAnalyticCornerAt`: a set has an analytic corner of a given opening at a point.

## Main results

* `TauCeti.HasAnalyticCornerAt.of_forall_mem_iff_abs_arg_lt`,
  `TauCeti.HasAnalyticCornerAt.of_forall_mem_iff_im_div_pos`: straight corners and straight sides.
* `TauCeti.hasAnalyticCornerAt_pi_iff`: a corner of opening `π` is a half-plane in a coordinate.
* `TauCeti.HasAnalyticCornerAt.preimage`: analytic corners are invariant under conformal maps.
* `TauCeti.HasAnalyticCornerAt.mem_frontier`: the vertex of an analytic corner is a frontier point.
* `TauCeti.HasAnalyticCornerAt.exists_eqOn_comp_cpow`: the power representation of a conformal map
  at an analytic corner.

## References

* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer, 1992, Ch. 3.
* S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), 1213–1236, §3.
-/

public section

open Complex Filter Metric Set
open scoped Real Topology

namespace TauCeti

/-- The set `Ω` has an **analytic corner** of opening `θ` at `p`: in some holomorphic coordinate `ψ`
centred at `p`, the set `Ω` is the open sector `{|arg w| < θ / 2}` near `p`, away from `p`. -/
def HasAnalyticCornerAt (Ω : Set ℂ) (θ : ℝ) (p : ℂ) : Prop :=
  ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ p ∧ ψ p = 0 ∧ deriv ψ p ≠ 0 ∧
    ∀ᶠ z in 𝓝[≠] p, (z ∈ Ω ↔ |(ψ z).arg| < θ / 2)

variable {Ω : Set ℂ} {θ : ℝ} {p : ℂ}

/-- An analytic corner of opening `θ` at `p` is given by a holomorphic coordinate centred at `p` in
which the set is the open sector `{|arg w| < θ / 2}` near `p`, away from `p`. -/
theorem hasAnalyticCornerAt_iff :
    HasAnalyticCornerAt Ω θ p ↔ ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ p ∧ ψ p = 0 ∧ deriv ψ p ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] p, (z ∈ Ω ↔ |(ψ z).arg| < θ / 2) :=
  .rfl

namespace HasAnalyticCornerAt

/-- A set which near `v`, away from `v`, is the sector `{|arg ((z - v) / b)| < α}` has an analytic
corner of opening `2 * α` at `v`. -/
theorem of_forall_mem_iff_abs_arg_lt {v b : ℂ} {α ρ : ℝ} (hρ : 0 < ρ) (hb : b ≠ 0)
    (hΩ : ∀ z ∈ ball v ρ, z ≠ v → (z ∈ Ω ↔ |((z - v) / b).arg| < α)) :
    HasAnalyticCornerAt Ω (2 * α) v := by
  refine ⟨fun z => (z - v) / b, by fun_prop (disch := exact hb), by simp, by simp [hb], ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds v hρ)]
    with z hz hzρ
  rw [hΩ z hzρ hz, mul_div_cancel_left₀ α two_ne_zero]

/-- Analytic corners are invariant under conformal maps: if `g` is holomorphic at `q` with nonzero
derivative and `Ω` has an analytic corner at `g q`, then `g ⁻¹' Ω` has one of the same opening
at `q`. -/
theorem preimage {g : ℂ → ℂ} {q : ℂ} (h : HasAnalyticCornerAt Ω θ (g q)) (hg : AnalyticAt ℂ g q)
    (hg' : deriv g q ≠ 0) : HasAnalyticCornerAt (g ⁻¹' Ω) θ q := by
  obtain ⟨ψ, hψ, hψ₀, hψ', hΩ⟩ := h
  refine ⟨ψ ∘ g, hψ.comp hg, hψ₀, ?_, ?_⟩
  · rw [deriv_comp _ hψ.differentiableAt hg.differentiableAt]
    exact mul_ne_zero hψ' hg'
  · exact (hg.differentiableAt.hasDerivAt.tendsto_nhdsNE hg').eventually hΩ

/-- Having an analytic corner at `p` depends only on the set near `p`, away from `p`. -/
theorem congr {Ω' : Set ℂ} (h : HasAnalyticCornerAt Ω θ p) (hΩ : Ω =ᶠ[𝓝[≠] p] Ω') :
    HasAnalyticCornerAt Ω' θ p := by
  obtain ⟨ψ, hψ, hψ₀, hψ', hΩψ⟩ := h
  exact ⟨ψ, hψ, hψ₀, hψ', by filter_upwards [hΩ.mem_iff, hΩψ] with z h₁ h₂ using h₁.symm.trans h₂⟩

end HasAnalyticCornerAt

/-- An analytic corner of opening `π` is a point near which the set is the upper half-plane in a
holomorphic coordinate, that is, one side of an analytic arc. -/
theorem hasAnalyticCornerAt_pi_iff :
    HasAnalyticCornerAt Ω π p ↔ ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ p ∧ ψ p = 0 ∧ deriv ψ p ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] p, (z ∈ Ω ↔ 0 < (ψ z).im) := by
  have key {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ p) (hψ' : deriv ψ p ≠ 0) :
      ∀ᶠ z in 𝓝[≠] p, (|(ψ z).arg| < π / 2 ↔ 0 < (ψ z).re) := by
    filter_upwards [hψ.differentiableAt.hasDerivAt.eventually_ne (c := 0) hψ'] with z hz
    rw [abs_arg_lt_pi_div_two_iff, or_iff_left hz]
  constructor
  · rintro ⟨ψ, hψ, hψ₀, hψ', hΩ⟩
    refine ⟨fun z => I * ψ z, analyticAt_const.mul hψ, by simp [hψ₀], by simp [hψ'], ?_⟩
    filter_upwards [hΩ, key hψ hψ'] with z h₁ h₂
    simpa using h₁.trans h₂
  · rintro ⟨ψ, hψ, hψ₀, hψ', hΩ⟩
    have h₁ : AnalyticAt ℂ (fun z => -I * ψ z) p := analyticAt_const.mul hψ
    have h₂ : deriv (fun z => -I * ψ z) p ≠ 0 := by simp [hψ']
    refine ⟨fun z => -I * ψ z, h₁, by simp [hψ₀], h₂, ?_⟩
    filter_upwards [hΩ, key h₁ h₂] with z h₃ h₄
    rw [h₃, h₄]
    simp

namespace HasAnalyticCornerAt

/-- A set which near `w` is the half-plane `{0 < im ((z - q) / b)}`, whose boundary line passes
through `w`, has an analytic corner of opening `π` at `w`. -/
theorem of_forall_mem_iff_im_div_pos {w q b : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hb : b ≠ 0)
    (hw : ((w - q) / b).im = 0) (hΩ : ∀ z ∈ ball w ρ, (z ∈ Ω ↔ 0 < ((z - q) / b).im)) :
    HasAnalyticCornerAt Ω π w := by
  refine hasAnalyticCornerAt_pi_iff.2
    ⟨fun z => (z - w) / b, by fun_prop (disch := exact hb), by simp, by simp [hb], ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w hρ)] with z hz
  have h : (z - w) / b = (z - q) / b - (w - q) / b := by ring
  rw [hΩ z hz, h, sub_im, hw, sub_zero]

/-- The vertex of an analytic corner of opening `θ ∈ (0, 2π]` is a frontier point. -/
theorem mem_frontier (h : HasAnalyticCornerAt Ω θ p) (hθ : θ ∈ Ioc 0 (2 * π)) : p ∈ frontier Ω := by
  obtain ⟨ψ, hψ, hψ₀, hψ', hΩ⟩ := h
  -- the points whose coordinate is on the ray `t * b`, `t > 0`, accumulate at `p`
  have hray (b : ℝ) (hb : b ≠ 0) : ∃ᶠ z in 𝓝 p, z ≠ p ∧ ∃ t > 0, ψ z = ((t * b : ℝ) : ℂ) := by
    have hlim : Tendsto (fun t : ℝ => ((t * b : ℝ) : ℂ)) (𝓝[>] 0) (map ψ (𝓝 p)) := by
      rw [hψ.hasStrictDerivAt.map_nhds_eq hψ', hψ₀]
      have hc : Continuous fun t : ℝ => ((t * b : ℝ) : ℂ) := by fun_prop
      exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    have hf : ∃ᶠ w in map ψ (𝓝 p), ∃ t > 0, w = ((t * b : ℝ) : ℂ) :=
      hlim.frequently (Eventually.frequently
        (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => ⟨t, ht, rfl⟩))
    refine (frequently_map.1 hf).mono fun z ⟨t, ht, hz⟩ => ⟨?_, t, ht, hz⟩
    rintro rfl
    exact mul_ne_zero ht.ne' hb (ofReal_eq_zero.1 (hz.symm.trans hψ₀))
  have hΩ' := eventually_nhdsWithin_iff.1 hΩ
  rw [frontier_eq_closure_inter_closure]
  constructor <;> refine mem_closure_iff_frequently.2 ?_
  · refine ((hray 1 one_ne_zero).and_eventually hΩ').mono fun z ⟨⟨hzp, t, ht, hz⟩, h₁⟩ => ?_
    rw [h₁ hzp, hz, arg_ofReal_of_nonneg (by linarith), abs_zero]
    exact half_pos hθ.1
  · refine ((hray (-1) (by norm_num)).and_eventually hΩ').mono fun z ⟨⟨hzp, t, ht, hz⟩, h₁⟩ => ?_
    rw [mem_compl_iff, h₁ hzp, hz, arg_ofReal_of_neg (by linarith), abs_of_pos Real.pi_pos]
    linarith [hθ.2]

/-- A coordinate `ψ` at an analytic corner on an open neighbourhood `U`, with its inverse `φ`. In
this coordinate `Ω` lies in the sector `|arg w| < θ / 2` and its frontier on the two boundary
rays. -/
private theorem exists_chart (h : HasAnalyticCornerAt Ω θ p) :
    ∃ (ψ φ : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ p ∈ U ∧ DifferentiableOn ℂ ψ U ∧ ψ p = 0 ∧
      LeftInvOn φ ψ U ∧ AnalyticAt ℂ φ 0 ∧ deriv φ 0 ≠ 0 ∧
      (∀ z ∈ U ∩ Ω, z ≠ p → |(ψ z).arg| < θ / 2) ∧
      ∀ z ∈ U ∩ frontier Ω, z ≠ p → |(ψ z).arg| = θ / 2 := by
  obtain ⟨ψ, hψ, hψ₀, hψ', hΩ⟩ := h
  have hs := hψ.hasStrictDerivAt
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 (hψ.eventually_analyticAt.and
    ((hs.eventually_left_inverse hψ').and (eventually_nhdsWithin_iff.1 hΩ)))
  have hinv : LeftInvOn (hs.localInverse _ _ _ hψ') ψ U := fun z hz => (hU z hz).2.1
  refine ⟨ψ, _, U, hUo, hpU, fun z hz => (hU z hz).1.differentiableAt.differentiableWithinAt, hψ₀,
    hinv, hψ₀ ▸ hψ.analyticAt_localInverse hψ', ?_, fun z hz hzp => ((hU z hz.1).2.2 hzp).1 hz.2,
    fun z hz hzp => ?_⟩
  · have hd := (hs.to_localInverse hψ').hasDerivAt.deriv
    rw [hψ₀] at hd
    exact hd ▸ inv_ne_zero hψ'
  -- Away from `p` the function `|arg ψ|` is continuous, and `Ω` is its sublevel set.
  have hψz : ψ z ≠ 0 := fun h0 => hzp (hinv.injOn hz.1 hpU (h0.trans hψ₀.symm))
  have hc : ContinuousAt (fun y => |(ψ y).arg|) z :=
    (continuousAt_abs_arg hψz).comp (hU z hz.1).1.continuousAt
  have hnear : ∀ᶠ y in 𝓝 z, (y ∈ Ω ↔ |(ψ y).arg| < θ / 2) := by
    filter_upwards [hUo.mem_nhds hz.1, isOpen_ne.mem_nhds hzp] with y hy hyp
    exact (hU y hy).2.2 hyp
  have hfr := hz.2
  rw [frontier_eq_closure_inter_closure] at hfr
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨y, hy, hy₁, hy₂⟩ := ((mem_closure_iff_frequently.1 hfr.1).and_eventually
      (hnear.and (hc.eventually (lt_mem_nhds hlt)))).exists
    exact lt_asymm (hy₁.1 hy) hy₂
  · by_contra! hlt
    obtain ⟨y, hy, hy₁, hy₂⟩ := ((mem_closure_iff_frequently.1 hfr.2).and_eventually
      (hnear.and (hc.eventually (gt_mem_nhds hlt)))).exists
    exact hy (hy₁.2 hy₂)

/-- A holomorphic function on a disc about a real point `x`, with a zero at `x`, positive real part
on the upper half-disc and `h (conj z) = -conj (h z)`, has a derivative at `x` on the closed
negative imaginary axis. -/
private theorem deriv_re_eq_zero_and_im_nonpos {h : ℂ → ℂ} {x s : ℝ} (hs : 0 < s)
    (hh : DifferentiableOn ℂ h (ball (x : ℂ) s)) (hx : h x = 0)
    (hpos : ∀ z ∈ ball (x : ℂ) s, 0 < z.im → 0 < (h z).re)
    (hconj : ∀ z ∈ ball (x : ℂ) s, h (starRingEnd ℂ z) = -starRingEnd ℂ (h z)) :
    (deriv h x).re = 0 ∧ (deriv h x).im ≤ 0 := by
  have hd := (hh.differentiableAt (ball_mem_nhds _ hs)).hasDerivAt
  -- the difference quotient along a ray `x + t * b`, for `t > 0`
  have hlim (b : ℂ) : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) * h (x + t * b)) (𝓝[>] 0)
      (𝓝 (deriv h x * b)) := by
    have hray : HasDerivAt (fun t : ℝ => h (x + t * b)) (deriv h x * b) 0 := by
      have h₁ : HasDerivAt (fun t : ℝ => (x : ℂ) + t * b) b 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const b).const_add (x : ℂ)
      exact HasDerivAt.comp (h₂ := h) 0 (by simpa using hd) h₁
    simpa [hx] using hray.tendsto_slope_zero_right
  have hball (b : ℂ) : ∀ᶠ t : ℝ in 𝓝[>] 0, (x : ℂ) + t * b ∈ ball (x : ℂ) s := by
    have hc : Continuous fun t : ℝ => (x : ℂ) + t * b := by fun_prop
    exact ((hc.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds).eventually
      (ball_mem_nhds _ hs)
  constructor
  · have h₁ := (continuous_re.tendsto _).comp (hlim 1)
    rw [mul_one] at h₁
    refine tendsto_nhds_unique (h₁.congr' ?_) tendsto_const_nhds
    filter_upwards [hball 1] with t ht
    have h₂ := congrArg re (hconj _ ht)
    simp only [map_add, map_mul, conj_ofReal, map_one, neg_re, conj_re] at h₂
    rw [Function.comp_apply, re_ofReal_mul, show (h (x + t * 1)).re = 0 by linarith, mul_zero]
  · have h₁ := (continuous_re.tendsto _).comp (hlim I)
    have h₂ : 0 ≤ (deriv h x * I).re := by
      refine ge_of_tendsto h₁ ?_
      filter_upwards [hball I, self_mem_nhdsWithin] with t ht (ht₀ : 0 < t)
      rw [Function.comp_apply, re_ofReal_mul]
      exact mul_nonneg (inv_nonneg.2 ht₀.le) (hpos _ ht (by simpa using ht₀)).le
    simpa using h₂

/-- **A conformal map at an analytic corner is a power.** Let `Ω` have an analytic corner of opening
`θ ∈ (0, 2π)` at `g x`, where `g` is holomorphic on an upper half-disc about the real point `x`,
with values in `Ω`, and is continuous and injective up to the diameter, whose points other than `x`
it sends to `frontier Ω`. Then `g = φ ∘ h ^ (θ / π)` on a smaller half-disc, where `h` is
holomorphic on the whole disc with nowhere vanishing derivative, `h x = 0`, the derivative of `h`
at `x` is on the negative imaginary axis, and `φ` is holomorphic at `0` with `φ' 0 ≠ 0`. -/
theorem exists_eqOn_comp_cpow {g : ℂ → ℂ} {x r : ℝ} (hΩ : HasAnalyticCornerAt Ω θ (g x))
    (hθ : θ ∈ Ioo 0 (2 * π)) (hr : 0 < r)
    (hgc : ContinuousOn g (ball (x : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hgd : DifferentiableOn ℂ g (ball (x : ℂ) r ∩ {z | 0 < z.im}))
    (hgi : InjOn g (ball (x : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hgΩ : MapsTo g (ball (x : ℂ) r ∩ {z | 0 < z.im}) Ω)
    (hgfr : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → z ≠ x → g z ∈ frontier Ω) :
    ∃ s ∈ Ioc 0 r, ∃ h φ : ℂ → ℂ, DifferentiableOn ℂ h (ball (x : ℂ) s) ∧
      (∀ z ∈ ball (x : ℂ) s, deriv h z ≠ 0) ∧ h x = 0 ∧ (deriv h x).re = 0 ∧
      (deriv h x).im < 0 ∧ AnalyticAt ℂ φ 0 ∧ deriv φ 0 ≠ 0 ∧
      EqOn (fun z => φ (h z ^ ((θ / π : ℝ) : ℂ))) g (ball (x : ℂ) s ∩ {z | 0 ≤ z.im}) := by
  obtain ⟨ψ, φ, U, hUo, hpU, hψ, hψ₀, hinv, hφ, hφ', hsec, hray⟩ := hΩ.exists_chart
  have hx : (x : ℂ) ∈ ball (x : ℂ) r ∩ {z | 0 ≤ z.im} := ⟨mem_ball_self hr, by simp⟩
  -- a smaller half-disc which `g` maps into the domain of the coordinate
  obtain ⟨s, hs, hsr, hsU⟩ : ∃ s > 0, s ≤ r ∧
      MapsTo g (ball (x : ℂ) s ∩ {z | 0 ≤ z.im}) U := by
    obtain ⟨t, ht, htU⟩ := mem_nhdsWithin_iff.1 (hgc _ hx (hUo.mem_nhds hpU))
    refine ⟨min t r, lt_min ht hr, min_le_right _ _, fun z hz => htU ⟨?_, ?_, hz.2⟩⟩
    exacts [ball_subset_ball (min_le_left _ _) hz.1, ball_subset_ball (min_le_right _ _) hz.1]
  have hsub : ball (x : ℂ) s ⊆ ball (x : ℂ) r := ball_subset_ball hsr
  have hxs : (x : ℂ) ∈ ball (x : ℂ) s := mem_ball_self hs
  have hle : ball (x : ℂ) s ∩ {z | 0 < z.im} ⊆ ball (x : ℂ) s ∩ {z | 0 ≤ z.im} :=
    fun z hz => ⟨hz.1, le_of_lt (show 0 < z.im from hz.2)⟩
  have hne {z : ℂ} (hz : z ∈ ball (x : ℂ) s ∩ {z | 0 ≤ z.im}) (hzx : z ≠ x) : g z ≠ g x :=
    fun h => hzx (hgi ⟨hsub hz.1, hz.2⟩ hx h)
  have hβ : θ / π * π / 2 = θ / 2 := by rw [div_mul_cancel₀ _ Real.pi_ne_zero]
  have hconj : MapsTo (starRingEnd ℂ) (ball (x : ℂ) s) (ball (x : ℂ) s) := fun z hz => by
    rwa [mem_ball, ← conj_ofReal, dist_conj_conj]
  obtain ⟨h, hhd, hhi, hh₀, hh', hhf, hhpos, hhconj, -⟩ :=
    exists_differentiableOn_injOn_cpow_eq_of_sector (f := ψ ∘ g) (x := x) (β := θ / π)
      ⟨div_pos hθ.1 Real.pi_pos, (div_lt_iff₀ Real.pi_pos).2 hθ.2⟩ isOpen_ball hconj hxs hψ₀
      (hψ.continuousOn.comp (hgc.mono (inter_subset_inter_left _ hsub)) hsU)
      (hψ.comp (hgd.mono (inter_subset_inter_left _ hsub)) (hsU.mono_left hle))
      (hinv.injOn.comp (hgi.mono (inter_subset_inter_left _ hsub)) hsU)
      (fun z hz hzi => hβ ▸ hsec _ ⟨hsU ⟨hz, hzi.le⟩, hgΩ ⟨hsub hz, hzi⟩⟩
        (hne ⟨hz, hzi.le⟩ (by rintro rfl; simp at hzi)))
      fun z hz hzi hz₀ => by
        have hzx : z ≠ x := by rintro rfl; exact hz₀ hψ₀
        exact hβ ▸ hray _ ⟨hsU ⟨hz, hzi.ge⟩, hgfr z (hsub hz) hzi hzx⟩ (hne ⟨hz, hzi.ge⟩ hzx)
  obtain ⟨hre, him⟩ := deriv_re_eq_zero_and_im_nonpos hs hhd hh₀ hhpos hhconj
  exact ⟨s, ⟨hs, hsr⟩, h, φ, hhd, fun z hz => deriv_ne_zero_of_injOn hhd isOpen_ball hhi hz, hh₀,
    hre, him.lt_of_ne fun h0 => hh' (Complex.ext hre h0), hφ, hφ', fun z hz =>
      (congrArg φ (hhf hz)).trans (hinv (hsU hz))⟩

end HasAnalyticCornerAt

end TauCeti
