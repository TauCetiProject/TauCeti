/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Calculus.Morse.Convergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Calculus.Lojasiewicz

/-!
# Finite length of gradient trajectories under a Łojasiewicz inequality

Let `γ` be a negative gradient trajectory of `f : E → ℝ` in a real Hilbert space.
At interior times assume `γ' = -∇f(γ)`, differentiability of `f` at `γ(t)`, and the
**Łojasiewicz gradient inequality**

`‖∇f(γ(t))‖ ≥ c (f(γ(t)) - b) ^ θ` whenever `f(γ(t)) > b`, with `c > 0` and `θ < 1`.

Suppose the energy `f ∘ γ` is continuous up to the endpoints. On a finite interval with
`t₀ ≤ t₁`, assume `b ≤ f(γ(t₁))` if `t₀ < t₁`. Writing `K = c (1 - θ)`, we have

`∫_{t₀}^{t₁} ‖∇f(γ(t))‖ dt ≤ ((f(γ(t₀)) - b) ^ (1 - θ) - (f(γ(t₁)) - b) ^ (1 - θ)) / K`.

On a half-line assume `f(γ(t)) ≥ b` for `t > t₀`. Then the trajectory has **finite length**,
bounded by `(f(γ(t₀)) - b) ^ (1 - θ) / K`. The values `f(γ(t))` decrease to `b`.
If `γ` is continuous on `[t₀, ∞)`, it converges to a single point `p` and its tail obeys
`‖γ(t) - p‖ ≤ (f(γ(t)) - b) ^ (1 - θ) / K` for every `t ≥ t₀`. When `∇ f` is continuous at
`p`, apply `IsIntegralCurveOn.gradient_eq_zero_of_tendsto` on any later closed ray to see
that `p` is a critical point. Unlike the
convergence theorem of `TauCeti.Analysis.Calculus.Morse.Convergence`, nothing is assumed about the
critical locus: the gradient inequality excludes a trajectory spiralling towards a continuum of
critical points, the phenomenon that a merely smooth `f` permits. The exponent `θ` is not assumed
to be `1 / 2`, so degenerate critical points such as that of `x ↦ x⁴`, for which
`|∇f| = 4 |f| ^ (3 / 4)`, are covered.

## The argument

Write `e(t) = f(γ(t)) - b` and `g(t) = ‖∇f(γ(t))‖`. In the interior `e' = -g²`.
On each nontrivial segment the excess is nonnegative by monotonicity and the energy floor.
Since the derivative of `-e` is nonnegative, the squared speed and hence the speed are
integrable on every finite segment, including near the endpoints
(`ContinuousOn.integrableOn_of_hasDerivWithinAt_neg_sq`).
The inequality `c e ^ θ ≤ g` is needed only at interior times where `e > 0`.
The **Łojasiewicz potential** `Φ(t) = -e(t) ^ (1 - θ) / K` has right derivative
`e ^ (-θ) g² / c` at interior times. Where `e > 0`, the chain rule and the gradient inequality
give a derivative at least `g`. Once `e` vanishes it stays zero, since `e` is antitone and
nonnegative. Both `Φ` and `g` then vanish at interior times. The increase of `Φ`
bounds the integral of `g` and the displacement of any continuous curve on the interval
with right derivative of norm at most `g` in the interior. These two scalar statements
(`TauCeti.integral_le_rpow_sub_rpow_of_lojasiewicz` and
`TauCeti.norm_sub_le_rpow_sub_rpow_of_lojasiewicz`, in `TauCeti.Analysis.Calculus.Lojasiewicz`)
use nothing about gradients or about the norm in which `g` is measured. For a gradient trajectory
of a Riemannian metric read in a chart, `g` is the metric norm of the gradient, and the
displacement bound applies to the curve divided by a constant comparing the chart norm with the
metric.

## Main results

* `IsIntegralCurveOn.integral_norm_gradient_le_of_lojasiewicz`,
  `IsIntegralCurveOn.norm_sub_le_of_lojasiewicz`: the length and displacement bounds for a
  negative gradient trajectory on `(t₀, t₁)` with energy continuous on `[t₀, t₁]`.
  Displacement also requires the trajectory to be continuous on `[t₀, t₁]`.
* `IsIntegralCurveOn.integrableOn_norm_gradient_Ioi_of_lojasiewicz`,
  `IsIntegralCurveOn.integral_Ioi_norm_gradient_le_of_lojasiewicz`: the length bound on
  `(t₀, ∞)` for a trajectory with energy continuous on `[t₀, ∞)`.
* `IsIntegralCurveOn.tendsto_comp_atTop_of_lojasiewicz`: the energy tends to `b` even without
  continuity at `t₀` and with no restriction on the exponent `θ`.
* `IsIntegralCurveOn.exists_tendsto_atTop_of_lojasiewicz`: convergence and the tail bound on
  `[t₀, ∞)`, assuming both the curve and the energy are continuous there.

## References

* S. Łojasiewicz, *Une propriété topologique des sous-ensembles analytiques réels*, Les Équations
  aux Dérivées Partielles, CNRS, Paris, 1963, 87–89.
* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. 51 (2005),
  117–127, arXiv:math/0410568, proof of Theorem 1.1.
-/

public section

open Filter MeasureTheory Set
open scoped Gradient Interval Topology

/-! ### Negative gradient trajectories -/

namespace IsIntegralCurveOn

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {γ : ℝ → E} {t₀ t₁ b c θ : ℝ}

section Segment

variable (ht : t₀ ≤ t₁)
  (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ioo t₀ t₁))
  (hfc : ContinuousOn (f ∘ γ) (Icc t₀ t₁))
  (hf : ∀ t ∈ Ioo t₀ t₁, DifferentiableAt ℝ f (γ t)) (hc : 0 < c) (hθ : θ < 1)
  (hb : t₀ < t₁ → b ≤ f (γ t₁))
  (hL : ∀ t ∈ Ioo t₀ t₁, b < f (γ t) → c * (f (γ t) - b) ^ θ ≤ ‖∇ f (γ t)‖)
include ht hγ hfc hf hc hθ hb hL

/-- **Finite length of a gradient trajectory on a compact time interval.** Suppose `γ` solves the
negative gradient equation on `(t₀, t₁)`, where `f` is differentiable along `γ`. Assume the
energy is continuous on `[t₀, t₁]` and `b ≤ f (γ t₁)` if `t₀ < t₁`. If `‖∇f‖ ≥ c (f - b) ^ θ`
where `f > b` on `(t₀, t₁)`, with `c > 0` and `θ < 1`, then for `t₀ ≤ t₁` the integral of the
gradient norm is at most
`((f(γ(t₀)) - b) ^ (1 - θ) - (f(γ(t₁)) - b) ^ (1 - θ)) / (c (1 - θ))`. -/
theorem integral_norm_gradient_le_of_lojasiewicz :
    ∫ t in t₀..t₁, ‖∇ f (γ t)‖ ≤
      ((f (γ t₀) - b) ^ (1 - θ) - (f (γ t₁) - b) ^ (1 - θ)) / (c * (1 - θ)) :=
  integral_le_rpow_sub_rpow_of_lojasiewicz ht hc hθ (hfc.sub continuousOn_const)
    (fun t ht ↦ (((hγ.hasDerivWithinAt_comp_neg_gradient ht (hf t ht)).sub_const b).hasDerivAt
      (isOpen_Ioo.mem_nhds ht)).hasDerivWithinAt)
    (fun h ↦ sub_nonneg.mpr (hb h)) fun t ht hp ↦ hL t ht (sub_pos.mp hp)

/-- **Displacement of a gradient trajectory on a compact time interval.** Under the hypotheses of
`IsIntegralCurveOn.integral_norm_gradient_le_of_lojasiewicz`, if the curve is also continuous on
`[t₀, t₁]`, it moves by at most
`((f(γ(t₀)) - b) ^ (1 - θ) - (f(γ(t₁)) - b) ^ (1 - θ)) / (c (1 - θ))`. -/
theorem norm_sub_le_of_lojasiewicz (hγc : ContinuousOn γ (Icc t₀ t₁)) :
    ‖γ t₁ - γ t₀‖ ≤
      ((f (γ t₀) - b) ^ (1 - θ) - (f (γ t₁) - b) ^ (1 - θ)) / (c * (1 - θ)) :=
  norm_sub_le_rpow_sub_rpow_of_lojasiewicz ht hc hθ (hfc.sub continuousOn_const)
    (fun t ht ↦ (((hγ.hasDerivWithinAt_comp_neg_gradient ht (hf t ht)).sub_const b).hasDerivAt
      (isOpen_Ioo.mem_nhds ht)).hasDerivWithinAt)
    (fun h ↦ sub_nonneg.mpr (hb h)) (fun t ht hp ↦ hL t ht (sub_pos.mp hp)) hγc
    (fun t ht ↦ ((hγ t ht).hasDerivAt (isOpen_Ioo.mem_nhds ht)).hasDerivWithinAt)
    fun _ _ ↦ (norm_neg _).le

end Segment

section Forward

variable (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ioi t₀))
  (hfc : ContinuousOn (f ∘ γ) (Ici t₀))
  (hf : ∀ t ∈ Ioi t₀, DifferentiableAt ℝ f (γ t)) (hc : 0 < c) (hθ : θ < 1)
  (hb : ∀ t ∈ Ioi t₀, b ≤ f (γ t))
  (hL : ∀ t ∈ Ioi t₀, b < f (γ t) → c * (f (γ t) - b) ^ θ ≤ ‖∇ f (γ t)‖)
include hγ hf hc hb hL

/-- **The values of `f` along the trajectory tend to `b`.** While `f(γ(t)) ≥ b + ε`, the gradient
inequality keeps the speed above a positive constant, so `f` would drop without bound. It suffices
that the negative gradient equation, differentiability along the curve, the bound `f ≥ b` and
the inequality for `f > b` with `c > 0` hold on `(t₀, ∞)`. The exponent `θ` may be arbitrary. -/
theorem tendsto_comp_atTop_of_lojasiewicz :
    Tendsto (fun t ↦ f (γ t)) atTop (𝓝 b) := by
  have hanti : AntitoneOn (fun t ↦ f (γ t)) (Ioi t₀) :=
    hγ.antitoneOn_comp_neg_gradient (convex_Ioi t₀) hf
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop t₀] with t ht
    exact ha.trans_le (hb t ht)
  -- It suffices to find one time at which `f(γ(T)) < a`, by monotonicity.
  suffices h : ∃ T ∈ Ioi t₀, f (γ T) < a by
    obtain ⟨T, hT, hlt⟩ := h
    filter_upwards [eventually_ge_atTop T] with t ht
    exact (hanti hT (mem_Ioi.mpr ((mem_Ioi.mp hT).trans_le ht)) ht).trans_lt hlt
  by_contra! hge
  set ε := a - b
  have hεpos : 0 < ε := sub_pos.mpr ha
  -- Start strictly after `t₀` so that the power inequality holds on the entire test interval.
  obtain ⟨s, hs⟩ := exists_gt t₀
  set e₀ := f (γ s) - b
  have hεe₀ : ε ≤ e₀ := sub_le_sub (hge s hs) le_rfl
  -- On `[ε, e₀]` the power `x ^ θ` is bounded below by a positive constant `m`.
  set m := min (ε ^ θ) (e₀ ^ θ)
  have hmpos : 0 < m :=
    lt_min (Real.rpow_pos_of_pos hεpos θ) (Real.rpow_pos_of_pos (hεpos.trans_le hεe₀) θ)
  have hspeed : ∀ t ∈ Ici s, c * m ≤ ‖∇ f (γ t)‖ := by
    intro t ht
    have ht₀ := hs.trans_le ht
    have hlo : ε ≤ f (γ t) - b := sub_le_sub (hge t ht₀) le_rfl
    have hhi : f (γ t) - b ≤ e₀ := sub_le_sub (hanti hs ht₀ ht) le_rfl
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) (hL t ht₀ (ha.trans_le (hge t ht₀)))
    rcases le_total 0 θ with hθ₀ | hθ₀
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow hεpos.le hlo hθ₀)
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (hεpos.trans_le hlo) hhi hθ₀)
  set κ := c * m
  have hκpos : 0 < κ := mul_pos hc hmpos
  set T := s + e₀ / κ ^ 2 + 1 with hT
  have hsT : s ≤ T := by
    have : 0 ≤ e₀ / κ ^ 2 := div_nonneg (hεpos.le.trans hεe₀) (sq_nonneg _)
    linarith
  have hdrop := mul_sq_le_sub_of_le_norm_gradient hsT hγ
    (Icc_subset_Ici_self.trans (Ici_subset_Ioi.mpr hs))
    (fun t ht ↦ hf t (hs.trans_le ht.1)) hκpos.le fun t ht ↦ hspeed t ht.1
  have hlow := hb T (hs.trans_le hsT)
  have hkey : (T - s) * κ ^ 2 = e₀ + κ ^ 2 := by
    rw [hT]
    field_simp
    ring
  nlinarith [sq_pos_of_pos hκpos]

include hfc hθ

/-- Discard the nonnegative terminal term in the bound starting at `t₀`. -/
private theorem integral_norm_gradient_le_of_lojasiewicz_of_lt {u : ℝ} (hu : t₀ < u) :
    ∫ s in t₀..u, ‖∇ f (γ s)‖ ≤ (f (γ t₀) - b) ^ (1 - θ) / (c * (1 - θ)) := by
  refine (integral_norm_gradient_le_of_lojasiewicz hu.le (hγ.mono Ioo_subset_Ioi_self)
    (hfc.mono Icc_subset_Ici_self) (fun s hs ↦ hf s hs.1) hc hθ
    (fun _ ↦ hb u hu) fun s hs ↦ hL s hs.1).trans ?_
  gcongr
  exact sub_le_self _ (Real.rpow_nonneg (sub_nonneg.mpr (hb u hu)) _)

/-- **A forward gradient trajectory satisfying a Łojasiewicz inequality has finite length.**
Assume continuous energy on `[t₀, ∞)`, the equation and differentiability of `f` along the curve
for `t > t₀`, and `f ≥ b` there. If `‖∇f‖ ≥ c (f - b) ^ θ` wherever `f > b` on this open ray,
with `c > 0` and `θ < 1`, then the speed `‖∇f(γ(t))‖` is integrable on `(t₀, ∞)`. -/
theorem integrableOn_norm_gradient_Ioi_of_lojasiewicz :
    IntegrableOn (fun t ↦ ‖∇ f (γ t)‖) (Ioi t₀) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
    ((f (γ t₀) - b) ^ (1 - θ) / (c * (1 - θ))) t₀ (fun T ↦ ?_) tendsto_id ?_
  · refine (hfc.mono Icc_subset_Ici_self).integrableOn_of_hasDerivWithinAt_neg_sq ?_
      (fun _ _ ↦ norm_nonneg _)
    intro t ht
    exact ((hγ.hasDerivWithinAt_comp_neg_gradient ht.1 (hf t ht.1)).hasDerivAt
      (Ioi_mem_nhds ht.1)).hasDerivWithinAt
  · filter_upwards [eventually_gt_atTop t₀] with T hT
    simpa only [norm_norm, id] using
      integral_norm_gradient_le_of_lojasiewicz_of_lt hγ hfc hf hc hθ hb hL hT

/-- **The Łojasiewicz length bound on a half-line.** Under the hypotheses of
`IsIntegralCurveOn.integrableOn_norm_gradient_Ioi_of_lojasiewicz`, the integral of the speed on
`(t₀, ∞)` is at most `(f(γ(t₀)) - b) ^ (1 - θ) / (c (1 - θ))`. -/
theorem integral_Ioi_norm_gradient_le_of_lojasiewicz :
    ∫ t in Ioi t₀, ‖∇ f (γ t)‖ ≤ (f (γ t₀) - b) ^ (1 - θ) / (c * (1 - θ)) :=
  le_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi t₀
      (integrableOn_norm_gradient_Ioi_of_lojasiewicz hγ hfc hf hc hθ hb hL) tendsto_id)
    ((eventually_gt_atTop t₀).mono fun _ hT ↦
      integral_norm_gradient_le_of_lojasiewicz_of_lt hγ hfc hf hc hθ hb hL hT)

variable (hγc : ContinuousOn γ (Ici t₀))
include hγc

/-- The displacement bound on `[t, u] ⊆ [t₀, ∞)`, discarding the nonnegative terminal term. -/
private theorem norm_sub_le_of_lojasiewicz_of_lt {t u : ℝ} (ht : t₀ ≤ t) (htu : t < u) :
    ‖γ u - γ t‖ ≤ (f (γ t) - b) ^ (1 - θ) / (c * (1 - θ)) := by
  have hsub : Icc t u ⊆ Ici t₀ := fun _ hs ↦ ht.trans hs.1
  refine (norm_sub_le_of_lojasiewicz htu.le (hγ.mono fun _ hs ↦ ht.trans_lt hs.1)
    (hfc.mono hsub) (fun s hs ↦ hf s (ht.trans_lt hs.1)) hc hθ
    (fun _ ↦ hb u (ht.trans_lt htu)) (fun s hs ↦ hL s (ht.trans_lt hs.1))
    (hγc.mono hsub)).trans ?_
  gcongr
  exact sub_le_self _ (Real.rpow_nonneg (sub_nonneg.mpr (hb u (ht.trans_lt htu))) _)

/-- **A forward gradient trajectory satisfying a Łojasiewicz inequality converges.** Under the
hypotheses of `IsIntegralCurveOn.integrableOn_norm_gradient_Ioi_of_lojasiewicz`, assume also that
`γ` is continuous on `[t₀, ∞)`. The limit `p` satisfies
`‖γ(t) - p‖ ≤ (f(γ(t)) - b) ^ (1 - θ) / (c (1 - θ))` for every `t ≥ t₀`. If the gradient
is continuous at `p`, apply `IsIntegralCurveOn.gradient_eq_zero_of_tendsto` on a later closed
ray to see that `p` is critical. -/
theorem exists_tendsto_atTop_of_lojasiewicz :
    ∃ p, Tendsto γ atTop (𝓝 p) ∧
      ∀ t ∈ Ici t₀, ‖γ t - p‖ ≤ (f (γ t) - b) ^ (1 - θ) / (c * (1 - θ)) := by
  have hp : (1 - θ) ≠ 0 := (sub_pos.mpr hθ).ne'
  -- The tail bound tends to `0`, since `f(γ(t)) → b`.
  have hbound : Tendsto (fun t ↦ (f (γ t) - b) ^ (1 - θ) / (c * (1 - θ))) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun t ↦ f (γ t) - b) atTop (𝓝 0) := by
      simpa using (tendsto_comp_atTop_of_lojasiewicz hγ hf hc hb hL).sub_const b
    have h := ((Real.continuousAt_rpow_const 0 (1 - θ) (Or.inr (sub_pos.mpr hθ).le)).tendsto.comp
      h₀).div_const (c * (1 - θ))
    simpa [Function.comp_def, Real.zero_rpow hp] using h
  have hcauchy : CauchySeq γ := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN, hN₀⟩ :=
      ((hbound.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop t₀)).exists
    refine ⟨N, fun n hn ↦ ?_⟩
    rcases hn.eq_or_lt with rfl | hn
    · simpa only [dist_self] using hε
    exact (dist_eq_norm _ _).trans_lt
      ((norm_sub_le_of_lojasiewicz_of_lt hγ hfc hf hc hθ hb hL hγc hN₀ hn).trans_lt hN)
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨p, hp, fun t ht ↦ ?_⟩
  rw [norm_sub_rev]
  refine le_of_tendsto ((hp.sub_const (γ t)).norm) ?_
  filter_upwards [eventually_gt_atTop t] with u hu
  exact norm_sub_le_of_lojasiewicz_of_lt hγ hfc hf hc hθ hb hL hγc ht hu

end Forward

end IsIntegralCurveOn
