/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Intrinsic
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import TauCeti.Probability.LargeDeviations.GartnerEllis.Lower
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.EffectiveDomain.Infimum
import TauCeti.Analysis.Convex.EpigraphOperations
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
import TauCeti.Probability.LargeDeviations.GartnerEllis.Basic

/-!
# Steepness, Rockafellar's lemma and the Gärtner–Ellis theorem

Here `Λ : E → EReal` is a function on a real inner product space with effective domain
`D = {t | Λ t < ⊤}`. It is *essentially smooth in the steep sense*
(`TauCeti.Probability.IsEssentiallySmoothSteep`) when the interior of `D` is nonempty, the real
representative `t ↦ (Λ t).toReal` is differentiable there, and the norm of its gradient tends to
`∞` at every frontier point of that interior. This is the form of essential smoothness in which
the Gärtner–Ellis theorem uses it.

For convex `Λ`, steepness forbids subgradients off the interior of `D`.
Suppose `x` is a subgradient at a frontier point `η`, and `Λ ≤ M` on a ball `B(η₀, r)` inside the
interior. On the segment from `η` towards `η₀`, convexity squeezes `Λ - ⟪·, x⟫` between its value
at `η` and that value plus `s` times a constant on the ball of radius `s r` about `η + s (η₀ - η)`.
The subgradient inequality at the centre of that ball then bounds the norm of the gradient there,
uniformly in `s`, against steepness.

A gradient point is exposed. If `Λ` is convex with `Λ 0 ≤ 0`, `η` is an interior point of `D`
with `Λ η ≠ ⊥`, and the real representative of `Λ` has gradient `y` at `η`, then `y` is an
exposed point of the Legendre transform `legendreRate Λ` with exposing hyperplane `η`. Indeed the
transform at `y` is `⟪η, y⟫ - Λ η`, and for `x ≠ y` moving `t` from `η` a little in the direction
`x - y` raises `⟪t, x⟫ - Λ t` above `⟪η, x⟫ - Λ η`.

Together with the existence of subgradients on the relative interior and the Fenchel–Moreau
theorem, these give Rockafellar's lemma. For `Λ` convex, lower semicontinuous and essentially
smooth with `Λ 0 ≤ 0`, every point `x` of the relative interior of the domain of
`legendreRate Λ` is exposed, with an exposing hyperplane in the interior of `D`. A subgradient `η`
of the transform at `x` has `x` as a subgradient of `Λ` at `η`, by Fenchel–Moreau. Steepness puts
`η` in the interior, where the gradient of `Λ` is `x`.

The Gärtner–Ellis theorem follows. If the normalized log-moments of probability measures converge
to an essentially smooth, lower semicontinuous `Λ`, finite near `0`, then the measures satisfy the
large deviation principle with the good rate `legendreRate Λ`. The upper bound and goodness are
the Gärtner–Ellis upper bound. The lower bound over exposed points covers the relative interior
of the domain of the rate, by Rockafellar's lemma. By convexity of the rate, the infimum over an
open set is already the infimum over its points in that relative interior.

## Main definitions

* `TauCeti.Probability.IsEssentiallySmoothSteep Λ`: essential smoothness of `Λ` in the steep form.

## Main results

* `TauCeti.Probability.isEssentiallySmoothSteep_of_differentiable`: a function that is finite
  everywhere with differentiable real representative is essentially smooth.
* `TauCeti.Probability.IsEssentiallySmoothSteep.mem_interior_of_mem_subdifferential`: a steep
  convex function has subgradients only at interior points of its domain.
* `TauCeti.Probability.isExposedPoint_legendreRate_of_hasGradientAt`: gradient points are exposed.
* `TauCeti.Probability.exists_isExposedPoint_of_mem_intrinsicInterior`: Rockafellar's lemma.
* `TauCeti.Probability.gartnerEllis_of_apply_zero_nonpos`: the Gärtner–Ellis theorem for measures
  of arbitrary total mass, assuming `Λ 0 ≤ 0`.
* `TauCeti.Probability.gartnerEllis`: the Gärtner–Ellis theorem for probability measures.

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, second edition,
  Springer, 1998, Definition 2.3.5, Theorem 2.3.6 (c), p. 44, Lemma 2.3.9 (b), p. 46, and
  Lemma 2.3.12, p. 47.
* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, Theorem 26.1.
-/

public section

open Filter Topology MeasureTheory Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Λ : E → EReal}

/-! ### Essential smoothness -/

/-- `Λ : E → EReal` is **essentially smooth** in the steep form of Dembo–Zeitouni: the interior
of its effective domain `{t | Λ t < ⊤}` is nonempty, its real representative is differentiable
on that interior, and the norm of the gradient tends to `∞` at every frontier point of the
interior. -/
structure IsEssentiallySmoothSteep (Λ : E → EReal) : Prop where
  /-- The interior of the effective domain is nonempty. -/
  nonempty_interior : (interior {t | Λ t < ⊤}).Nonempty
  /-- The real representative is differentiable on the interior of the effective domain. -/
  differentiableAt : ∀ t ∈ interior {t | Λ t < ⊤}, DifferentiableAt ℝ (fun s ↦ (Λ s).toReal) t
  /-- **Steepness**: the norm of the gradient tends to `∞` at every frontier point of the
  interior of the effective domain. -/
  tendsto_norm_gradient : ∀ t₀ ∈ frontier (interior {t | Λ t < ⊤}),
    Tendsto (fun s ↦ ‖gradient (fun u ↦ (Λ u).toReal) s‖) (𝓝[interior {t | Λ t < ⊤}] t₀) atTop

/-- A function that is finite everywhere and whose real representative is differentiable is
essentially smooth: its effective domain is the whole space, whose frontier is empty. -/
theorem isEssentiallySmoothSteep_of_differentiable (hfin : ∀ t, Λ t < ⊤)
    (hd : Differentiable ℝ fun t ↦ (Λ t).toReal) : IsEssentiallySmoothSteep Λ := by
  have hD : {t | Λ t < ⊤} = univ := eq_univ_of_forall hfin
  refine ⟨?_, fun t _ ↦ hd t, ?_⟩ <;> rw [hD, interior_univ]
  · exact univ_nonempty
  · simp

/-! ### Subgradients of steep functions -/

/-- Let `x` be a subgradient of a convex `Λ` at `η`, and let `Λ ≤ M` on the closed ball
`B(η₀, r)`. At every point `p = η + s • (η₀ - η)` with `0 < s ≤ 1` where the real representative
of `Λ` is differentiable, its gradient `G` satisfies `r ⟪e, G⟫ ≤ M - Λ η - ⟪η₀ - η, x⟫` for every
`e` with `‖e‖ ≤ 1`. -/
private theorem mul_inner_gradient_le_of_mem_subdifferential
    (hconv : Convex ℝ {p : E × ℝ | Λ p.1 ≤ p.2}) {η x η₀ : E}
    (hx : x ∈ subdifferential (innerₗ E) Λ η) {r M : ℝ} (hr : 0 < r)
    (hball : ∀ q ∈ Metric.closedBall η₀ r, Λ q ≤ M) {s : ℝ} (hs : s ∈ Ioc 0 1)
    (hd : DifferentiableAt ℝ (fun t ↦ (Λ t).toReal) (η + s • (η₀ - η))) {e : E} (he : ‖e‖ ≤ 1) :
    r * ⟪e, gradient (fun t ↦ (Λ t).toReal) (η + s • (η₀ - η))⟫ ≤
      M - (Λ η).toReal - ⟪η₀ - η, x⟫ := by
  set g : E → ℝ := fun t ↦ (Λ t).toReal
  have hbot : ∀ t, Λ t ≠ ⊥ := apply_ne_bot_of_mem_subdifferential _ hx
  have hgconv : ConvexOn ℝ {t | Λ t ≠ ⊤} g := convexOn_toReal hconv hbot
  have hηD : Λ η ≠ ⊤ := ne_top_of_mem_subdifferential _ hx
  set p := η + s • (η₀ - η)
  -- The point `q = η₀ + r • e` of the ball, where `g q ≤ M`.
  set q := η₀ + r • e
  have hqM : Λ q ≤ M := hball q <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le he
  have hqD : Λ q ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M) hqM
  have hgq : g q ≤ M := by
    simpa [g] using EReal.toReal_le_toReal hqM (hbot q) (EReal.coe_ne_top M)
  -- Convexity on the segment from `η` to `q`, which passes through `p + (s r) • e`.
  have hpt : (1 - s) • η + s • q = p + (s * r) • e := by
    simp only [p, q]
    module
  have hseg := hgconv.2 hηD hqD (sub_nonneg.2 hs.2) hs.1.le (by ring)
  have hsegD := hgconv.1 hηD hqD (sub_nonneg.2 hs.2) hs.1.le (by ring)
  rw [hpt, smul_eq_mul, smul_eq_mul] at hseg
  rw [hpt] at hsegD
  have hpD : Λ p ≠ ⊤ := by
    have h := hgconv.1 hηD (ne_top_of_le_ne_top (EReal.coe_ne_top M)
      (hball η₀ (Metric.mem_closedBall_self hr.le))) (sub_nonneg.2 hs.2) hs.1.le (by ring)
    rwa [show (1 - s) • η + s • η₀ = p by simp only [p]; module] at h
  -- The gradient inequality at `p` and the subgradient inequality at `η`.
  have hGle := toReal_add_le_toReal_of_mem_subdifferential _
    (gradient_toReal_mem_subdifferential hconv hbot hpD hd) (x' := p + (s * r) • e) hsegD
  have hxle := toReal_add_le_toReal_of_mem_subdifferential _ hx (x' := p) hpD
  simp only [innerₗ_apply_apply, add_sub_cancel_left, real_inner_smul_left, p] at hGle hxle
  -- Hence `s r ⟪e, G⟫ ≤ s (M - g η - ⟪η₀ - η, x⟫)`; divide by `s > 0`.
  refine le_of_mul_le_mul_left ?_ hs.1
  nlinarith [hs.1]

/-- Let `x` be a subgradient of a convex `Λ` at `η`, and let `Λ ≤ M` on the closed ball
`B(η₀, r)`. At every point `η + s • (η₀ - η)` with `0 < s ≤ 1` where the real representative of
`Λ` is differentiable, its gradient has norm at most `K / r + ‖x‖`, where
`K = M - Λ η - ⟪η₀ - η, x⟫ + r ‖x‖` does not depend on `s`. -/
private theorem norm_gradient_le_of_mem_subdifferential
    (hconv : Convex ℝ {p : E × ℝ | Λ p.1 ≤ p.2}) {η x η₀ : E}
    (hx : x ∈ subdifferential (innerₗ E) Λ η) {r M : ℝ} (hr : 0 < r)
    (hball : ∀ q ∈ Metric.closedBall η₀ r, Λ q ≤ M) {s : ℝ} (hs : s ∈ Ioc 0 1)
    (hd : DifferentiableAt ℝ (fun t ↦ (Λ t).toReal) (η + s • (η₀ - η))) :
    ‖gradient (fun t ↦ (Λ t).toReal) (η + s • (η₀ - η))‖ ≤
      (M - (Λ η).toReal - ⟪η₀ - η, x⟫ + r * ‖x‖) / r + ‖x‖ := by
  set G := gradient (fun t ↦ (Λ t).toReal) (η + s • (η₀ - η))
  -- Test the bound with the unit vector `e` in the direction of `G - x`, or `0`.
  set w := G - x
  set e := ‖w‖⁻¹ • w
  have hew : ⟪e, w⟫ = ‖w‖ := by
    rcases eq_or_ne w 0 with hw | hw
    · simp [e, hw]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw), one_mul]
  have he : ‖e‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)
  have hex : -‖x‖ ≤ ⟪e, x⟫ := by
    have := (abs_real_inner_le_norm e x).trans (mul_le_of_le_one_left (norm_nonneg x) he)
    linarith [neg_abs_le ⟪e, x⟫]
  have hmain := mul_inner_gradient_le_of_mem_subdifferential hconv hx hr hball hs hd he
  have hGw : ⟪e, G⟫ = ‖w‖ + ⟪e, x⟫ := by
    rw [← hew, ← inner_add_right, sub_add_cancel]
  have hw : ‖w‖ ≤ (M - (Λ η).toReal - ⟪η₀ - η, x⟫ + r * ‖x‖) / r := by
    rw [le_div_iff₀ hr]
    nlinarith
  calc ‖G‖ = ‖w + x‖ := by rw [sub_add_cancel]
    _ ≤ ‖w‖ + ‖x‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- **Steep convex functions have subgradients only at interior points.** If `Λ` has convex
real epigraph, is essentially smooth, and has a subgradient `x` at `η`, then `η` is an interior
point of the effective domain `{t | Λ t < ⊤}`. -/
theorem IsEssentiallySmoothSteep.mem_interior_of_mem_subdifferential
    (hs : IsEssentiallySmoothSteep Λ) (hconv : Convex ℝ {p : E × ℝ | Λ p.1 ≤ p.2}) {η x : E}
    (hx : x ∈ subdifferential (innerₗ E) Λ η) : η ∈ interior {t | Λ t < ⊤} := by
  set D := {t | Λ t < ⊤}
  have hDconv : Convex ℝ D := by
    simpa only [D, lt_top_iff_ne_top] using convex_setOf_ne_top hconv
  have hηD : η ∈ D := lt_top_iff_ne_top.2 (ne_top_of_mem_subdifferential _ hx)
  -- `Λ ≤ M` on a closed ball `B(η₀, r)` inside the interior of the domain, by continuity of the
  -- real representative at `η₀`.
  obtain ⟨η₀, hη₀⟩ := hs.nonempty_interior
  set M := (Λ η₀).toReal + 1
  have hM : ∀ᶠ q in 𝓝 η₀, Λ q ≤ M := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hη₀, (hs.differentiableAt η₀ hη₀).continuousAt
      |>.eventually (gt_mem_nhds (lt_add_one _))] with q hq hq'
    rw [← EReal.coe_toReal hq.ne (apply_ne_bot_of_mem_subdifferential _ hx q)]
    exact EReal.coe_le_coe_iff.2 hq'.le
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hM
  -- The points `η + s • (η₀ - η)` with `0 < s ≤ 1` lie in the interior of the domain, where the
  -- gradient is bounded uniformly in `s`.
  have hpD (s : ℝ) (hs : s ∈ Ioc 0 1) : η + s • (η₀ - η) ∈ interior D :=
    hDconv.add_smul_sub_mem_interior' (subset_closure hηD) hη₀ hs
  set C := (M - (Λ η).toReal - ⟪η₀ - η, x⟫ + r * ‖x‖) / r + ‖x‖
  have hbound (s : ℝ) (hs' : s ∈ Ioc 0 1) :
      ‖gradient (fun t ↦ (Λ t).toReal) (η + s • (η₀ - η))‖ ≤ C :=
    norm_gradient_le_of_mem_subdifferential hconv hx hr (fun q hq ↦ hball hq) hs'
      (hs.differentiableAt _ (hpD s hs'))
  -- If `η` were not interior, it would be a frontier point of the interior, against steepness.
  by_contra hη
  have hpt : Tendsto (fun s : ℝ ↦ η + s • (η₀ - η)) (𝓝[>] 0) (𝓝[interior D] η) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun s : ℝ ↦ η + s • (η₀ - η) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs' using hpD s hs'
  have hfront : η ∈ frontier (interior D) :=
    ⟨mem_closure_of_tendsto (hpt.mono_right nhdsWithin_le_nhds) (tendsto_nhdsWithin_iff.1 hpt).2,
      by rwa [interior_interior]⟩
  obtain ⟨s, hs₁, hs₂⟩ := (((hs.tendsto_norm_gradient η hfront).comp hpt).eventually
    (eventually_gt_atTop C)).and (Ioc_mem_nhdsGT (zero_lt_one' ℝ)) |>.exists
  exact (hbound s hs₂).not_gt hs₁

/-! ### Gradient points are exposed -/

/-- If `η` is an interior point of `{t | Λ t < ⊤}` at which the real representative of `Λ` has
gradient `y`, then for `x ≠ y` some `t` in the domain has
`⟪η, x⟫ - Λ η < ⟪t, x⟫ - Λ t`: along the line through `η` in the direction `x - y`, the function
`⟪·, x⟫ - Λ` has slope `‖x - y‖² > 0`. -/
private theorem exists_inner_sub_toReal_lt_of_hasGradientAt {η y x : E}
    (hη : η ∈ interior {t | Λ t < ⊤}) (hd : HasGradientAt (fun t ↦ (Λ t).toReal) y η)
    (hx : x ≠ y) : ∃ t, Λ t < ⊤ ∧ ⟪η, x⟫ - (Λ η).toReal < ⟪t, x⟫ - (Λ t).toReal := by
  set v := x - y
  have hv : 0 < ‖v‖ ^ 2 := by positivity [sub_ne_zero.2 hx]
  set φ : ℝ → ℝ := fun s ↦ ⟪η + s • v, x⟫ - (Λ (η + s • v)).toReal
  have hline : HasDerivAt (fun s : ℝ ↦ η + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add η
  have hφ : HasDerivAt φ (‖v‖ ^ 2) 0 := by
    have h2 : HasDerivAt (fun s : ℝ ↦ (Λ (η + s • v)).toReal) ⟪y, v⟫ 0 := by
      have h := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd.hasFDerivAt hline (by simp)
      simpa [Function.comp_def] using h
    have h3 : HasDerivAt (fun s : ℝ ↦ ⟪η + s • v, x⟫) ⟪v, x⟫ 0 := by
      simpa using HasDerivAt.inner ℝ hline (hasDerivAt_const (0 : ℝ) x)
    convert h3.sub h2 using 1
    rw [← real_inner_self_eq_norm_sq, real_inner_comm v y, ← inner_sub_right]
  -- So `φ s > φ 0` for some small `s > 0` with `η + s • v` in the domain.
  have hdom : ∀ᶠ s in 𝓝[>] (0 : ℝ), Λ (η + s • v) < ⊤ := by
    have h := (show Continuous fun s : ℝ ↦ η + s • v by fun_prop).tendsto 0
    rw [zero_smul, add_zero] at h
    exact (h.eventually (mem_interior_iff_mem_nhds.1 hη)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, ⟨hs, hsD⟩, hs0⟩ := ((hφ.tendsto_slope_zero_right.eventually (lt_mem_nhds hv)).and
    hdom).and self_mem_nhdsWithin |>.exists
  rw [zero_add, smul_eq_mul] at hs
  have := (mul_pos_iff_of_pos_left (inv_pos.2 hs0)).1 hs
  refine ⟨η + s • v, hsD, ?_⟩
  simp only [φ, zero_smul, add_zero, sub_pos] at this
  linarith

/-- **Gradient points are exposed.** Let `Λ` have convex real epigraph and satisfy `Λ 0 ≤ 0`.
If `η` is an interior point of `{t | Λ t < ⊤}` with `Λ η ≠ ⊥` at which the real representative
of `Λ` has gradient `y`, then `y` is an exposed point of `legendreRate Λ` with exposing
hyperplane `η`. -/
theorem isExposedPoint_legendreRate_of_hasGradientAt (hΛ0 : Λ 0 ≤ 0)
    (hconv : Convex ℝ {p : E × ℝ | Λ p.1 ≤ p.2}) {η y : E} (hη : η ∈ interior {t | Λ t < ⊤})
    (hηbot : Λ η ≠ ⊥) (hd : HasGradientAt (fun t ↦ (Λ t).toReal) y η) :
    IsExposedPoint (legendreRate Λ) y η := by
  have hbot (t : E) : Λ t ≠ ⊥ := (bot_lt_of_convex_epigraph hconv hη hηbot t).ne'
  have hηD : Λ η ≠ ⊤ := lt_top_iff_ne_top.1 (interior_subset hη)
  -- The gradient is a subgradient, so the transform at `y` is `⟪η, y⟫ - Λ η`.
  have hy : y ∈ subdifferential (innerₗ E) Λ η := by
    simpa only [hd.gradient] using
      gradient_toReal_mem_subdifferential hconv hbot hηD hd.differentiableAt
  set c := (Λ η).toReal
  have hc : Λ η = c := (EReal.coe_toReal hηD (hbot η)).symm
  have hIy : (⟪η, y⟫ : EReal) - legendreRate Λ y = c := by
    rw [coe_legendreRate hΛ0, fenchelConjugate_eq_of_mem_subdifferential _ hy, innerₗ_apply_apply,
      hc, ← EReal.coe_sub, ← EReal.coe_sub, sub_sub_cancel]
  refine isExposedPoint_iff.2 fun x hx ↦ ?_
  rw [hIy]
  -- Some `⟪t, x⟫ - Λ t` exceeds `⟪η, x⟫ - c`, and it bounds the transform at `x` from below.
  obtain ⟨t, htD, ht⟩ := exists_inner_sub_toReal_lt_of_hasGradientAt hη hd hx
  have htI : ((⟪t, x⟫ - (Λ t).toReal : ℝ) : EReal) ≤ legendreRate Λ x := by
    have h := sub_le_coe_legendreRate Λ t x
    rwa [← EReal.coe_toReal (lt_top_iff_ne_top.1 htD) (hbot _), ← EReal.coe_sub] at h
  rcases eq_or_ne (legendreRate Λ x) ⊤ with hI | hI
  · rw [hI, EReal.coe_ennreal_top, EReal.sub_top]
    exact EReal.bot_lt_coe c
  · rw [← EReal.coe_ennreal_toReal hI, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
    rw [← EReal.coe_ennreal_toReal hI, EReal.coe_le_coe_iff] at htI
    linarith

/-! ### Rockafellar's lemma -/

/-- **Rockafellar's lemma.** In finite dimension, let `Λ` have convex real epigraph, be lower
semicontinuous and essentially smooth, with `Λ 0 ≤ 0`. Then every point `x` of the relative
interior of the effective domain of `legendreRate Λ` is an exposed point of `legendreRate Λ`, with
an exposing hyperplane in the interior of `{t | Λ t < ⊤}`. -/
theorem exists_isExposedPoint_of_mem_intrinsicInterior [FiniteDimensional ℝ E] (hΛ0 : Λ 0 ≤ 0)
    (hconv : Convex ℝ {p : E × ℝ | Λ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Λ)
    (hsmooth : IsEssentiallySmoothSteep Λ) {x : E}
    (hx : x ∈ intrinsicInterior ℝ {y | legendreRate Λ y < ⊤}) :
    ∃ η ∈ interior {t | Λ t < ⊤}, IsExposedPoint (legendreRate Λ) x η := by
  set f := fenchelConjugate (innerₗ E) Λ
  have hf (y : E) : (legendreRate Λ y : EReal) = f y := coe_legendreRate hΛ0 y
  have hdom : {y | legendreRate Λ y < ⊤} = {y | f y ≠ ⊤} := by
    ext y
    simp [← hf y, lt_top_iff_ne_top]
  have hxD : f x ≠ ⊤ := by
    have h := intrinsicInterior_subset hx
    rwa [hdom] at h
  -- If `Λ` took the value `⊥`, its conjugate would be `⊤` everywhere.
  have hbot (t : E) : Λ t ≠ ⊥ := fun ht ↦ hxD <| top_le_iff.1 <| by
    simpa [ht] using sub_le_fenchelConjugate (innerₗ E) Λ t x
  -- A subgradient `η` of the conjugate at `x` has `x` as a subgradient of `Λ` at `η`.
  obtain ⟨η, hη⟩ := nonempty_subdifferential_of_mem_intrinsicInterior
    (convex_epigraph_fenchelConjugate (innerₗ E) Λ)
    (by rw [← coe_legendreRate hΛ0 x]; exact EReal.coe_ennreal_ne_bot _) (hdom ▸ hx)
  have hxη : x ∈ subdifferential (innerₗ E) Λ η := by
    have h := mem_subdifferential_fenchelConjugate_of_mem_subdifferential _ hη
    rwa [flip_innerₗ, fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hbot] at h
  -- Steepness puts `η` in the interior, where `x` is the gradient of `Λ`.
  have hηint := hsmooth.mem_interior_of_mem_subdifferential hconv hxη
  refine ⟨η, hηint, isExposedPoint_legendreRate_of_hasGradientAt hΛ0 hconv hηint (hbot η) ?_⟩
  exact hasGradientAt_toReal_of_mem_subdifferential hxη
    (eventually_of_mem (mem_interior_iff_mem_nhds.1 hηint) fun _ h ↦ h.ne)
    (hsmooth.differentiableAt η hηint)

/-! ### The Gärtner–Ellis theorem -/

section GartnerEllis

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] {ι : Type*}
  {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure E}

/-- **The Gärtner–Ellis theorem for measures.** Let `μ i` be measures on a finite-dimensional
real inner product space with measurable open sets, at an eventually positive inverse speed
`ε → 0` along a filter. Suppose the normalized log-moments `ε log ∫ exp (⟪t, x⟫ / ε) dμ` converge
in `EReal` to `Λ t` for every `t`, with `Λ 0 ≤ 0` and `0` an interior point of `{t | Λ t < ⊤}`.
If `Λ` is lower semicontinuous and essentially smooth, then `legendreRate Λ` is a good rate
function and the measures satisfy the large deviation principle with it. -/
theorem gartnerEllis_of_apply_zero_nonpos (hε : Tendsto ε l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < ε i)
    (hΛ : ∀ t, Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫ / ε i)) ∂μ i)) l (𝓝 (Λ t)))
    (hΛ0 : Λ 0 ≤ 0) (h0 : (0 : E) ∈ interior {t | Λ t < ⊤})
    (hsmooth : IsEssentiallySmoothSteep Λ) (hlsc : LowerSemicontinuous Λ) :
    IsGoodRateFunction (legendreRate Λ) ∧ HasLDP l ε μ (legendreRate Λ) := by
  refine ⟨isGoodRateFunction_legendreRate h0, lowerSemicontinuous_legendreRate Λ, ?_,
    fun F hF ↦ ?_⟩
  swap
  · rcases l.eq_or_neBot with rfl | _
    · simp
    exact limsup_coe_mul_log_measure_le_legendreRate_of_isClosed hε hpos
      (fun t ↦ (hΛ t).limsup_eq.le) hΛ0 h0 hF
  intro G hG
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hconv : Convex ℝ {p : E × ℝ | Λ p.1 ≤ p.2} :=
    convex_epigraph_of_tendsto (.of_forall fun i ↦ by
      simpa only [inv_inv, div_eq_inv_mul] using
        convex_epigraph_inv_mul_log_lintegral_exp (inv_nonneg.2 (ε i).coe_nonneg) (μ i)) hΛ
  -- The infimum over `G` is the infimum over `G` within the relative interior of the domain.
  have hinf := Convex.biInf_inter_intrinsicInterior_eq_of_convex_epigraph
    (f := fun x ↦ (legendreRate Λ x : EReal)) (convex_epigraph_legendreRate Λ) hG
  simp only [ne_eq, EReal.coe_ennreal_eq_top_iff, ← lt_top_iff_ne_top] at hinf
  simp_rw [EReal.coe_ennreal_iInf]
  rw [← hinf, EReal.neg_le]
  refine le_iInf₂ fun x hx ↦ EReal.neg_le.1 ?_
  -- There `x` is exposed, by Rockafellar's lemma, and the lower bound holds at exposed points.
  obtain ⟨η, hη, hxη⟩ := exists_isExposedPoint_of_mem_intrinsicInterior hΛ0 hconv hlsc hsmooth hx.2
  exact hxη.neg_legendreRate_le_liminf hε hpos (fun t ↦ (hΛ t).limsup_eq.le)
    (hΛ η).liminf_eq.ge hΛ0 hη hG hx.1

/-- **The Gärtner–Ellis theorem.** Let `μ i` be probability measures on a finite-dimensional real
inner product space with measurable open sets, at an eventually positive inverse speed `ε → 0`
along a filter. Suppose the normalized log-moments `ε log ∫ exp (⟪t, x⟫ / ε) dμ` converge in
`EReal` to `Λ t` for every `t`, with `0` an interior point of `{t | Λ t < ⊤}`. If `Λ` is lower
semicontinuous and essentially smooth, then `legendreRate Λ` is a good rate function and the
measures satisfy the large deviation principle with it. -/
theorem gartnerEllis [∀ i, IsProbabilityMeasure (μ i)] (hε : Tendsto ε l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < ε i)
    (hΛ : ∀ t, Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫ / ε i)) ∂μ i)) l (𝓝 (Λ t)))
    (h0 : (0 : E) ∈ interior {t | Λ t < ⊤}) (hsmooth : IsEssentiallySmoothSteep Λ)
    (hlsc : LowerSemicontinuous Λ) :
    IsGoodRateFunction (legendreRate Λ) ∧ HasLDP l ε μ (legendreRate Λ) := by
  rcases l.eq_or_neBot with rfl | _
  · exact ⟨isGoodRateFunction_legendreRate h0, lowerSemicontinuous_legendreRate Λ, by simp,
      by simp⟩
  have hΛ0 : Λ 0 ≤ 0 := (tendsto_nhds_unique (hΛ 0) (by simp)).le
  exact gartnerEllis_of_apply_zero_nonpos hε hpos hΛ hΛ0 h0 hsmooth hlsc

end GartnerEllis

end TauCeti.Probability
