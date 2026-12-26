/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MongeAmpere.Affine
public import TauCeti.Analysis.Convex.MongeAmpere.Comparison
public import TauCeti.Analysis.Convex.Section.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.AffineNormalization
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Segment.Basic
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Convex.Subgradient.Image
import TauCeti.Analysis.Normed.Module.Convex
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Smul

/-!
# Volume of sections of solutions of the Monge–Ampère equation

Let `E` be a real inner product space of finite dimension `n` with an additive Haar measure
`μ`, and let `v` be convex on a bounded open set `G`, continuous on its closure. The Monge–Ampère
mass of `v` on `G`, the volume of `G` and the depth of `v` below its boundary values control
each other, with constants depending only on `E` and `μ`:

* if `v ≥ 0` on the frontier of `G`, then `(max 0 (-v x₀)) ^ n ≤ C μ(G) MA_v(G)` for every
  `x₀ ∈ G`;
* if `v ≤ 0` on the frontier of `G`, `v ≥ -h` on `G` and `MA_v ≥ λ μ` on `G`, then
  `λ μ(G)² ≤ C hⁿ`.

So a convex function with `λ ≤ MA_v ≤ Λ` vanishing on the boundary of `G` has depth comparable
to `μ(G) ^ (2 / n)` when `n ≥ 1`. Both bounds, and the upper volume estimate for sections below,
also hold in dimension zero, where `G` is the whole space and `MA_v(G) = μ(G)`
(`TauCeti.mongeAmpereMeasure_ite_of_subsingleton`); the quantitative comparison on a section,
the depth bound involving the distance to the boundary and the lower volume estimate for sections
assume `n ≥ 1`. Both bounds are affine invariant. They are proved for a domain
normalized by an affine equivalence `T` between the balls of radii `r` and `1` about `0`
(`TauCeti.exists_affineEquiv_ball_subset_image_subset_ball`), and transferred back by the change
of variables `MA_{v ∘ T⁻¹}(s) = |det L| MA_v(T⁻¹ '' s)`, where `L` is the linear part of `T⁻¹`
(`TauCeti.mongeAmpereMeasure_comp_affineEquiv_apply`), together with
`μ(T⁻¹ '' s) = |det L| μ(s)`. In the normalized position the first bound is the Aleksandrov
maximum principle (`TauCeti.ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure`), and the
second is the comparison principle (`TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier`) against
the quadratic `y ↦ (a / 2) (‖y‖² - r²)` whose Monge–Ampère measure is `aⁿ μ`
(`TauCeti.mongeAmpereMeasure_ite_mul_norm_sq_add`).

Applied to `v = u - u x - ℓ (· - x) - h` on a section `S = {y ∈ Ω | u y < u x + ℓ (y - x) + h}`
whose closure lies in the domain `Ω` of `u`, these give the volume estimates for sections: if
`λ ≤ MA_u ≤ Λ` on `Ω` and `ℓ` is a supporting slope at `x`, then `λ μ(S)² ≤ C hⁿ` and
`hⁿ ≤ C Λ μ(S)²`, i.e. `μ(S)` is comparable to `h ^ (n / 2)`. These estimates are the starting
point for the geometry of sections used in the regularity theory of the Monge–Ampère equation.

If only the lower bound `MA_u ≥ λ μ` on `Ω` is known, `0 < λ`, every section `S` at a supporting
slope is bounded, whether or not `Ω` is
(`MeasureTheory.Measure.isBounded_convexSection_of_smul_restrict_le_mongeAmpereMeasure`). On the
image `T` of `S` under a homothety of ratio `1 / 2` centred in `S`, the subgradients of `u` are
bounded, so `λ μ(T) ≤ MA_u(T) < ∞`, and a convex set with nonempty interior and finite measure is
bounded.

## Main statements

* `TauCeti.mongeAmpereMeasure_ite_mul_norm_sq_add` — the Monge–Ampère measure of
  `y ↦ (a / 2) ‖y‖² + c` on an open convex set is `aⁿ μ`;
* `TauCeti.mongeAmpereMeasure_ite_convexSection_add_linearMap` — subtracting a plane from `u`
  on a section `S` restricts the Monge–Ampère measure of `u` to `S`;
* `TauCeti.exists_ofReal_neg_pow_le_mul_ofReal_mul_measure_mul_mongeAmpereMeasure` — the depth
  bound `(max 0 (-v x₀)) ^ n ≤ C d μ(G) MA_v(G)` when `d` bounds the distance to the boundary in
  every normalized position;
* `TauCeti.exists_ofReal_neg_pow_le_mul_measure_mul_mongeAmpereMeasure` — the depth bound
  `(max 0 (-v x₀)) ^ n ≤ C μ(G) MA_v(G)`;
* `TauCeti.exists_mul_measure_sq_le_mul_ofReal_pow` — the volume bound `λ μ(G)² ≤ C hⁿ`, and
  `TauCeti.exists_mul_pow_mul_measure_sq_le_mul_ofReal_pow` — the bound `λ τ^{2n} μ(G)² ≤ C hⁿ`
  from `MA_v ≥ λ μ` on a homothetic copy `w + τ (G - w) ⊆ G` only
  (`Convex.image_homothety_subset`);
* `TauCeti.exists_ofReal_pow_le_mul_measure_convexSection_mul_mongeAmpereMeasure` and
  `TauCeti.exists_mul_measure_convexSection_sq_le_mul_ofReal_pow` — the corresponding lower and
  upper volume estimates `hⁿ ≤ C μ(S) MA_u(S)` and `λ μ(S)² ≤ C hⁿ` for sections;
* `MeasureTheory.Measure.isBounded_convexSection_of_smul_restrict_le_mongeAmpereMeasure` — sections
  are bounded where the Monge–Ampère measure has a positive lower bound;
* `MeasureTheory.Measure.exists_ball_forall_isBounded_convexSection_of_strictConvexOn` — near a
  point of strict convexity, the sections of a small common height relative to a ball are compactly
  contained in it, and the Monge–Ampère bounds pass to the restriction of `u` to that ball;
* `TauCeti.abs_sub_le_on_convexSection_of_smul_le_mongeAmpereMeasure_le_smul` — a quantitative
  comparison on a section with a given zero-boundary reference.

## References

* L. A. Caffarelli, *A localization property of viscosity solutions to the Monge–Ampère equation
  and their strict convexity*, Ann. of Math. 131 (1990), 129–134.
* C. E. Gutiérrez, *The Monge–Ampère Equation*, 2nd ed., Progress in Nonlinear Differential
  Equations and Their Applications 89, Birkhäuser, 2016, §3.2.
* A. Figalli, *The Monge–Ampère Equation and Its Applications*, Zurich Lectures in Advanced
  Mathematics, EMS, 2017, Chapter 4.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Measure Set Metric Module
open scoped ENNReal NNReal Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **The Monge–Ampère measure of a quadratic.** For `a ≥ 0`, the function
`y ↦ (a / 2) ‖y‖² + c` on an open convex set `U`, extended by `⊤` off `U`, has Monge–Ampère
measure `aⁿ μ` on `U` with respect to an additive Haar measure `μ`, where `n = finrank ℝ E`: its
gradient is `y ↦ a • y`. -/
theorem mongeAmpereMeasure_ite_mul_norm_sq_add {U : Set E} [DecidablePred (· ∈ U)]
    (hU : IsOpen U) (hUc : Convex ℝ U) {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    mongeAmpereMeasure μ (fun y => if y ∈ U then ((a / 2 * ‖y‖ ^ 2 + c : ℝ) : EReal) else ⊤) =
      ENNReal.ofReal (a ^ finrank ℝ E) • μ.restrict U := by
  -- The gradient is `y ↦ a • y`, hence the Hessian is `a • id`.
  have hH (y : E) :
      HasFDerivAt (∇ fun y : E => a / 2 * ‖y‖ ^ 2 + c) (a • ContinuousLinearMap.id ℝ E) y := by
    rw [show (∇ fun y : E => a / 2 * ‖y‖ ^ 2 + c) = fun y => a • y from
      funext (gradient_mul_norm_sq_add a c)]
    exact (hasFDerivAt_id y).const_smul a
  rw [mongeAmpereMeasure_ite_eq_withDensity_det μ hU (convexOn_mul_norm_sq_add hUc ha c)
    (fun y _ => (hasGradientAt_mul_norm_sq_add a c y).differentiableAt.differentiableWithinAt)
    (fun y _ => (hH y).differentiableAt.differentiableWithinAt)]
  simp only [(hH _).fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one]
  exact withDensity_const _

/-- **Subtracting a plane on a section.** Let `u` be convex on an open set `Ω`, and let
`S = {y ∈ Ω | u y < u x + ℓ (y - x) + h}`. The Monge–Ampère measure of `u + L + c`, extended by
`⊤` off `S`, is the restriction to `S` of the Monge–Ampère measure of `u` extended by `⊤` off
`Ω`. With `L = -ℓ` and `c = ℓ x - u x - h` this is the potential `u - u x - ℓ (· - x) - h`, which
vanishes on the frontier of `S`. -/
theorem mongeAmpereMeasure_ite_convexSection_add_linearMap {Ω : Set E} [DecidablePred (· ∈ Ω)]
    {u : E → ℝ} {x : E} {ℓ : E →ₗ[ℝ] ℝ} {h : ℝ} [DecidablePred (· ∈ convexSection Ω u x ℓ h)]
    (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u) (L : E →ₗ[ℝ] ℝ) (c : ℝ) :
    mongeAmpereMeasure μ
        (fun y => if y ∈ convexSection Ω u x ℓ h then ((u y + L y + c : ℝ) : EReal) else ⊤) =
      (mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤)).restrict
        (convexSection Ω u x ℓ h) := by
  rw [mongeAmpereMeasure_ite_add_linearMap μ u L c,
    mongeAmpereMeasure_ite_eq_restrict μ
      (isOpen_convexSection hΩ (hu.continuousOn hΩ) ℓ.continuous_of_finiteDimensional)
      (convex_convexSection hu) convexSection_subset hu]

/-- A lower bound `a μ ≤ MA_u` on `Ω` gives the lower bound `a μ ≤ MA_{u + L + c}` on a section
`S` of `u`, for the Monge–Ampère measures of `u` extended by `⊤` off `Ω` and of `u + L + c`
extended by `⊤` off `S`. -/
theorem smul_restrict_le_mongeAmpereMeasure_ite_convexSection_add_linearMap {Ω : Set E}
    [DecidablePred (· ∈ Ω)] {u : E → ℝ} {x : E} {ℓ : E →ₗ[ℝ] ℝ} {h : ℝ}
    [DecidablePred (· ∈ convexSection Ω u x ℓ h)] (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    (L : E →ₗ[ℝ] ℝ) (c : ℝ) {a : ℝ≥0∞}
    (hMA : a • μ.restrict Ω ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤)) :
    a • μ.restrict (convexSection Ω u x ℓ h) ≤ mongeAmpereMeasure μ
      (fun y => if y ∈ convexSection Ω u x ℓ h then ((u y + L y + c : ℝ) : EReal) else ⊤) := by
  rw [mongeAmpereMeasure_ite_convexSection_add_linearMap μ hΩ hu L c]
  have hS : IsOpen (convexSection Ω u x ℓ h) :=
    isOpen_convexSection hΩ (hu.continuousOn hΩ) ℓ.continuous_of_finiteDimensional
  have hSΩ : convexSection Ω u x ℓ h ⊆ Ω := convexSection_subset
  simpa only [Measure.restrict_smul, Measure.restrict_restrict hS.measurableSet, inter_self] using
    Measure.restrict_mono_measure (Measure.smul_restrict_le_of_subset hSΩ hMA)
      (convexSection Ω u x ℓ h)

variable [Nontrivial E]

/-- **Quantitative comparison on a section.** Subtract the defining plane and height of a
bounded section whose closure is in the original open domain. If the Monge–Ampère measure
restricted to that section lies between `(1 - ε)^n • ν` and `(1 + ε)^n • ν`, the resulting
zero-boundary potential differs from a zero-boundary reference `v` with measure `ν` by at
most `ε |v|` on the section. -/
theorem abs_sub_le_on_convexSection_of_smul_le_mongeAmpereMeasure_le_smul {Ω : Set E}
    [DecidablePred (· ∈ Ω)] {u v : E → ℝ} {x : E} {ℓ : E →ₗ[ℝ] ℝ} {h : ℝ}
    [DecidablePred (· ∈ convexSection Ω u x ℓ h)] (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    (hSb : Bornology.IsBounded (convexSection Ω u x ℓ h))
    (hSΩ : closure (convexSection Ω u x ℓ h) ⊆ Ω)
    (hv : ConvexOn ℝ (convexSection Ω u x ℓ h) v)
    (hvc : ContinuousOn v (closure (convexSection Ω u x ℓ h)))
    (hv0 : ∀ y ∈ frontier (convexSection Ω u x ℓ h), v y = 0)
    {ν : Measure E} (href : mongeAmpereMeasure μ
      (fun y => if y ∈ convexSection Ω u x ℓ h then (v y : EReal) else ⊤) = ν)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hlo : ENNReal.ofReal ((1 - ε) ^ finrank ℝ E) • ν ≤
      (mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤)).restrict
        (convexSection Ω u x ℓ h))
    (hhi : (mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤)).restrict
      (convexSection Ω u x ℓ h) ≤
        ENNReal.ofReal ((1 + ε) ^ finrank ℝ E) • ν) :
    ∀ y ∈ convexSection Ω u x ℓ h, |u y - (u x + ℓ (y - x) + h) - v y| ≤ ε * |v y| := by
  let S := convexSection Ω u x ℓ h
  let c := ℓ x - u x - h
  have huc := hu.continuousOn hΩ
  have hSo : IsOpen S := isOpen_convexSection hΩ huc ℓ.continuous_of_finiteDimensional
  have hw0 : ∀ y ∈ frontier S, u y + (-ℓ) y + c = 0 := by
    intro y hy
    have heq := eq_of_mem_frontier_convexSection hΩ huc ℓ.continuous_of_finiteDimensional
      (hSΩ (frontier_subset_closure hy)) hy
    simp only [LinearMap.neg_apply, map_sub, c] at heq ⊢
    linarith
  have hMA := mongeAmpereMeasure_ite_convexSection_add_linearMap
    μ (x := x) (ℓ := ℓ) (h := h) hΩ hu (-ℓ) c
  have hcomparison := abs_sub_le_of_smul_le_mongeAmpereMeasure_le_smul μ hSo hSb
    (convexOn_convexSection_add_linearMap hu (-ℓ) c) hv
    (continuousOn_closure_convexSection_add_linearMap
      huc (-ℓ).continuous_of_finiteDimensional hSΩ c)
    hvc hw0 hv0 hε hε1
    (by simpa only [S, hMA] using hlo) (by simpa only [S, hMA] using hhi) href
  intro y hy
  have heq : u y - (u x + ℓ (y - x) + h) = u y + (-ℓ) y + c := by
    simp only [LinearMap.neg_apply, map_sub, c]
    ring
  rw [heq]
  exact hcomparison y hy

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- Pulling a convex function back along an affine equivalence `T.symm` preserves openness of the
domain, the frontier, convexity and continuity on the closure. -/
private lemma isOpen_frontier_convexOn_continuousOn_preimage_symm (T : E ≃ᵃ[ℝ] E) {G : Set E}
    {v : E → ℝ} (hGo : IsOpen G) (hv : ConvexOn ℝ G v) (hvc : ContinuousOn v (closure G)) :
    IsOpen (T.symm ⁻¹' G) ∧ frontier (T.symm ⁻¹' G) = T.symm ⁻¹' frontier G ∧
      ConvexOn ℝ (T.symm ⁻¹' G) (fun y => v (T.symm y)) ∧
      ContinuousOn (fun y => v (T.symm y)) (closure (T.symm ⁻¹' G)) := by
  set H := (AffineEquiv.toContinuousAffineEquiv T.symm).toHomeomorph
  refine ⟨hGo.preimage H.continuous, (H.preimage_frontier G).symm,
    hv.comp_affineMap (T.symm : E →ᵃ[ℝ] E), ?_⟩
  have hcl : closure (T.symm ⁻¹' G) = T.symm ⁻¹' closure G := (H.preimage_closure G).symm
  rw [hcl]
  exact hvc.comp H.continuous.continuousOn fun y hy => hy

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] in
/-- In a set of diameter at most `2`, the product of a power of the diameter and a distance to
the complement is controlled by the corresponding powers of `2` and the distance bound. -/
private lemma ofReal_diam_pow_mul_infDist_le {s : Set E} {x : E} {d : ℝ} (n : ℕ)
    (hdiam : diam s ≤ 2) (hdist : infDist x sᶜ ≤ d) :
    ENNReal.ofReal (diam s ^ n * infDist x sᶜ) ≤ ENNReal.ofReal (2 ^ n) * ENNReal.ofReal d := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (pow_le_pow_left₀ diam_nonneg hdiam _) hdist
    infDist_nonneg (by positivity))

include μ in
/-- **Comparison with a quadratic.** In a bounded open set `G` containing `ball 0 r`, if a convex
function `f` that is nonpositive on the frontier and at least `-h` on `G` has Monge–Ampère
measure at least that of the quadratic `y ↦ (a / 2) (‖y‖² - r²)`, then `a r² / 2 ≤ h`. -/
private lemma mul_sq_div_two_le_of_mongeAmpereMeasure_le {G : Set E} [DecidablePred (· ∈ G)]
    {f : E → ℝ} {a r h : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hGo : IsOpen G)
    (hGb : Bornology.IsBounded G) (hconv : ConvexOn ℝ G f) (hcont : ContinuousOn f (closure G))
    (hfr : ∀ y ∈ frontier G, f y ≤ 0) (hball : ball (0 : E) r ⊆ G) (hlow : ∀ y ∈ G, -h ≤ f y)
    (hle : mongeAmpereMeasure μ (fun y => if y ∈ G then
        ((a / 2 * ‖y‖ ^ 2 + -(a / 2 * r ^ 2) : ℝ) : EReal) else ⊤) ≤
      mongeAmpereMeasure μ (fun y => if y ∈ G then (f y : EReal) else ⊤)) :
    a * r ^ 2 / 2 ≤ h := by
  have h0 : (0 : E) ∈ G := hball (mem_ball_self hr)
  -- The comparison principle: `f ≤ w`, since `w ≥ 0 ≥ f` on the frontier.
  have hcomp := le_of_mongeAmpereMeasure_le_of_le_frontier μ hGo hGb
    (convexOn_mul_norm_sq_add hconv.1 ha _) hconv (by fun_prop) hcont hle (fun y hy => ?_) h0
  rotate_left
  · -- On the frontier of `G`, `‖y‖ ≥ r` and `f y ≤ 0`.
    have hyG : y ∉ G := by rw [hGo.frontier_eq] at hy; exact hy.2
    have hry : r ≤ ‖y‖ := by
      by_contra! hlt
      exact hyG (hball (mem_ball_zero_iff.2 hlt))
    nlinarith [hfr y hy, mul_le_mul hry hry hr.le (norm_nonneg y)]
  simp only [norm_zero] at hcomp
  linarith [hlow _ h0]

/-- The final estimate for the volume bound: from `λ d² ≤ (2 / r²)ⁿ hⁿ` and `μ(G) ≤ d B` one gets
`λ μ(G)² ≤ (2 / r²)ⁿ B² hⁿ`. -/
private lemma mul_sq_le_ofReal_mul_ofReal_pow {lam : ℝ≥0} {d h r : ℝ} {n : ℕ} {B S : ℝ≥0∞}
    (hd : 0 ≤ d) (hh : 0 ≤ h) (hpow : (lam : ℝ) * d ^ 2 ≤ (2 / r ^ 2) ^ n * h ^ n)
    (hS : S ≤ ENNReal.ofReal d * B) :
    (lam : ℝ≥0∞) * S ^ 2 ≤ ENNReal.ofReal ((2 / r ^ 2) ^ n) * B ^ 2 * ENNReal.ofReal h ^ n := by
  calc (lam : ℝ≥0∞) * S ^ 2 ≤ lam * (ENNReal.ofReal d * B) ^ 2 := by gcongr
    _ = ENNReal.ofReal (lam * d ^ 2) * B ^ 2 := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hd, ENNReal.ofReal_coe_nnreal]
      ring
    _ ≤ ENNReal.ofReal ((2 / r ^ 2) ^ n * h ^ n) * B ^ 2 := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hh]
      ring

/-- **The depth of a convex function is controlled by its distance to the boundary, volume and
Monge–Ampère mass.** There is a constant `C`, depending only on `E` and `μ`, with the following
property. Let `G` be a bounded open set, `v` convex on `G`, continuous on its closure and
nonnegative on its frontier, and `x₀ ∈ G`. If `d` bounds the distance from `T x₀` to the
complement of `T '' G` for every affine equivalence `T` mapping `G` into the unit ball, then
`(max 0 (-v x₀)) ^ n ≤ C d μ(G) MA_v(G)` for the Monge–Ampère measure of `v` extended by `⊤` off
`G`, where `n = finrank ℝ E`. Both the hypothesis and the conclusion are invariant under affine
changes of coordinates. -/
theorem exists_ofReal_neg_pow_le_mul_ofReal_mul_measure_mul_mongeAmpereMeasure :
    ∃ C : ℝ≥0, ∀ (G : Set E) [DecidablePred (· ∈ G)] (v : E → ℝ) (d : ℝ), IsOpen G →
      Bornology.IsBounded G → ConvexOn ℝ G v → ContinuousOn v (closure G) →
      (∀ x ∈ frontier G, 0 ≤ v x) → ∀ x₀ ∈ G,
      (∀ T : E ≃ᵃ[ℝ] E, T '' G ⊆ ball 0 1 → infDist (T x₀) (T '' G)ᶜ ≤ d) →
      ENNReal.ofReal (-v x₀) ^ finrank ℝ E ≤ C * ENNReal.ofReal d * μ G *
        mongeAmpereMeasure μ (fun x => if x ∈ G then (v x : EReal) else ⊤) G := by
  classical
  obtain ⟨r, hr, hnorm⟩ := exists_affineEquiv_ball_subset_image_subset_ball E
  set n := finrank ℝ E
  set B := μ (ball (0 : E) 1)
  have hB0 : B ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hBtop : B ≠ ∞ := measure_ball_lt_top.ne
  -- In normalized position the diameter is at most `2`.
  set c₁ : ℝ≥0∞ := 2 ^ (n + 1) * ENNReal.ofReal (2 ^ (n - 1))
  set R : ℝ≥0∞ := ENNReal.ofReal (r ^ n) * B
  have hR0 : R ≠ 0 := mul_ne_zero (by simp [hr, n]) hB0
  have hRtop : R ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBtop
  have hRB0 : R * B ≠ 0 := mul_ne_zero hR0 hB0
  have hRBtop : R * B ≠ ∞ := ENNReal.mul_ne_top hRtop hBtop
  have hK : c₁ * (R * B)⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.2 hRB0)
  refine ⟨(c₁ * (R * B)⁻¹).toNNReal, fun G _ v d hGo hGb hv hvc hfr x₀ hx₀ hd => ?_⟩
  rw [ENNReal.coe_toNNReal hK]
  -- Normalize `G` by an affine equivalence `T`, so that `ball 0 r ⊆ G' ⊆ ball 0 1`.
  obtain ⟨T, hTr, hT1⟩ := hnorm G hv.1 hGb ⟨x₀, hGo.interior_eq.symm ▸ hx₀⟩
  have hdist := hd T hT1
  rw [show T '' G = T.symm ⁻¹' G from T.toEquiv.image_eq_preimage_symm G] at hTr hT1 hdist
  set G' := T.symm ⁻¹' G
  set D := ENNReal.ofReal |LinearMap.det (T.symm.linear : E →ₗ[ℝ] E)|
  have hμG : μ G = D * μ G' := by
    rw [← addHaar_image_affineEquiv μ T.symm, image_preimage_eq _ T.symm.surjective]
  obtain ⟨hG'o, hfr', hconv', hcont'⟩ :=
    isOpen_frontier_convexOn_continuousOn_preimage_symm T hGo hv hvc
  have hG'b : Bornology.IsBounded G' := isBounded_ball.subset hT1
  -- The Aleksandrov maximum principle for `v ∘ T⁻¹` on `G'`, at `T x₀`.
  have hmax := ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure μ hG'o hG'b hconv'
    hcont' (fun y hy => hfr _ (by rw [hfr'] at hy; exact hy)) (x₀ := T x₀)
    (by simpa [G'] using hx₀)
  rw [mongeAmpereMeasure_ite_comp_symm_apply μ T G v hG'o.measurableSet,
    image_preimage_eq _ T.symm.surjective, AffineEquiv.symm_apply_apply] at hmax
  -- Bound the diameter and the distance to the complement in normalized position.
  have hdiam : diam G' ≤ 2 :=
    (diam_mono hT1 isBounded_ball).trans ((diam_ball zero_le_one).trans_eq (mul_one 2))
  have hgeom := ofReal_diam_pow_mul_infDist_le (x := T x₀) (n - 1) hdiam hdist
  -- The volume of `G'` is at least that of `ball 0 r`.
  have hRG' : R ≤ μ G' := (addHaar_ball μ 0 hr.le).symm.trans_le (measure_mono hTr)
  set M := mongeAmpereMeasure μ (fun x => if x ∈ G then (v x : EReal) else ⊤) G
  set X := ENNReal.ofReal (-v x₀) ^ n
  have hmain : X * (R * B) ≤ c₁ * ENNReal.ofReal d * μ G * M :=
    calc X * (R * B) = X * B * R := by ring
      _ ≤ 2 ^ (n + 1) * ENNReal.ofReal (diam G' ^ (n - 1) * infDist (T x₀) G'ᶜ) * (D * M) * R :=
        mul_le_mul_left hmax R
      _ ≤ 2 ^ (n + 1) * (ENNReal.ofReal (2 ^ (n - 1)) * ENNReal.ofReal d) * (D * M) * μ G' :=
        mul_le_mul' (mul_le_mul_left (mul_le_mul_right hgeom _) _) hRG'
      _ = c₁ * ENNReal.ofReal d * μ G * M := by rw [hμG]; ring
  calc X = X * (R * B) * (R * B)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hRB0 hRBtop, mul_one]
    _ ≤ c₁ * ENNReal.ofReal d * μ G * M * (R * B)⁻¹ := mul_le_mul_left hmain _
    _ = c₁ * (R * B)⁻¹ * ENNReal.ofReal d * μ G * M := by ring

omit [Nontrivial E] in
/-- **The depth of a convex function is controlled by its volume and Monge–Ampère mass.** There
is a constant `C`, depending only on `E` and `μ`, such that for every bounded open set `G`, every
`v` convex on `G`, continuous on its closure and nonnegative on its frontier, and every `x₀ ∈ G`,
`(max 0 (-v x₀)) ^ n ≤ C μ(G) MA_v(G)` for the Monge–Ampère measure of `v` extended by `⊤` off
`G`, where `n = finrank ℝ E`. Unlike the Aleksandrov maximum principle it involves no diameter
or distance, so it is invariant under affine changes of coordinates. -/
theorem exists_ofReal_neg_pow_le_mul_measure_mul_mongeAmpereMeasure :
    ∃ C : ℝ≥0, ∀ (G : Set E) [DecidablePred (· ∈ G)] (v : E → ℝ), IsOpen G →
      Bornology.IsBounded G → ConvexOn ℝ G v → ContinuousOn v (closure G) →
      (∀ x ∈ frontier G, 0 ≤ v x) → ∀ x₀ ∈ G,
      ENNReal.ofReal (-v x₀) ^ finrank ℝ E ≤
        C * μ G * mongeAmpereMeasure μ (fun x => if x ∈ G then (v x : EReal) else ⊤) G := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In a subsingleton space `G = univ` and `MA_v(G) = μ univ`, which is positive and finite.
    have hpos : μ univ ≠ 0 := (isOpen_univ.measure_pos μ univ_nonempty).ne'
    refine ⟨((μ univ)⁻¹ * (μ univ)⁻¹).toNNReal, fun G _ v _ _ _ _ _ x₀ hx₀ => ?_⟩
    have hGu : G = univ := Subsingleton.eq_univ_of_nonempty ⟨x₀, hx₀⟩
    rw [finrank_zero_of_subsingleton, pow_zero,
      mongeAmpereMeasure_ite_of_subsingleton, Measure.restrict_apply_self, hGu, ENNReal.coe_toNNReal
        (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hpos) (ENNReal.inv_ne_top.2 hpos)),
      mul_assoc, mul_mul_mul_comm, ENNReal.inv_mul_cancel hpos (measure_ne_top μ univ), one_mul]
  obtain ⟨C, hC⟩ := exists_ofReal_neg_pow_le_mul_ofReal_mul_measure_mul_mongeAmpereMeasure μ
    (E := E)
  refine ⟨C * 2, fun G _ v hGo hGb hv hvc hfr x₀ hx₀ => ?_⟩
  -- In normalized position the distance to the boundary is at most `2`.
  have hd (T : E ≃ᵃ[ℝ] E) (hT : T '' G ⊆ ball 0 1) : infDist (T x₀) (T '' G)ᶜ ≤ 2 := by
    obtain ⟨z, hz⟩ := exists_norm_eq E zero_le_one
    have hzG : z ∈ (T '' G)ᶜ := fun hz' => by simpa [hz] using hT hz'
    have hx₀' : ‖T x₀‖ < 1 := by simpa using hT (mem_image_of_mem T hx₀)
    refine (infDist_le_dist_of_mem hzG).trans ?_
    rw [dist_eq_norm]
    linarith [norm_sub_le (T x₀) z]
  simpa using hC G v 2 hGo hGb hv hvc hfr x₀ hx₀ hd

omit [Nontrivial E] in
/-- **The volume of a domain is controlled by the depth of a convex function on it.** There is a
constant `C`, depending only on `E` and `μ`, with the following property. Let `G` be a bounded
open set and `v` convex on `G`, continuous on its closure, with `v ≤ 0` on the frontier of `G` and
`v ≥ -h` on `G`. If the Monge–Ampère measure of `v` (extended by `⊤` off `G`) is at least `λ μ`
on `G`, then `λ μ(G)² ≤ C hⁿ`, where `n = finrank ℝ E`. -/
theorem exists_mul_measure_sq_le_mul_ofReal_pow :
    ∃ C : ℝ≥0, ∀ (G : Set E) [DecidablePred (· ∈ G)] (v : E → ℝ) (lam : ℝ≥0) (h : ℝ),
      IsOpen G → Bornology.IsBounded G → ConvexOn ℝ G v → ContinuousOn v (closure G) →
      (∀ x ∈ frontier G, v x ≤ 0) → (∀ x ∈ G, -h ≤ v x) →
      (lam : ℝ≥0∞) • μ.restrict G ≤
        mongeAmpereMeasure μ (fun x => if x ∈ G then (v x : EReal) else ⊤) →
      lam * μ G ^ 2 ≤ C * ENNReal.ofReal h ^ finrank ℝ E := by
  classical
  rcases subsingleton_or_nontrivial E with _ | _
  · -- In dimension zero `MA_v = μ` on `G`, so `λ μ(G) ≤ μ(G) ≤ μ(univ)`, which is finite.
    refine ⟨(μ univ ^ 2).toNNReal, fun G _ v lam h _ _ _ _ _ _ hMA => ?_⟩
    have h₁ : (lam : ℝ≥0∞) * μ G ≤ μ G := by
      simpa [mongeAmpereMeasure_ite_of_subsingleton] using Measure.le_iff'.1 hMA G
    rw [finrank_zero_of_subsingleton, pow_zero, mul_one,
      ENNReal.coe_toNNReal (ENNReal.pow_ne_top (measure_ne_top μ univ)), sq, sq, ← mul_assoc]
    exact mul_le_mul' (h₁.trans (measure_mono (subset_univ _))) (measure_mono (subset_univ _))
  obtain ⟨r, hr, hnorm⟩ := exists_affineEquiv_ball_subset_image_subset_ball E
  set n := finrank ℝ E
  have hn : n ≠ 0 := finrank_pos.ne'
  set B := μ (ball (0 : E) 1)
  have hBtop : B ≠ ∞ := measure_ball_lt_top.ne
  set K : ℝ≥0∞ := ENNReal.ofReal ((2 / r ^ 2) ^ n) * B ^ 2
  have hK : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hBtop)
  refine ⟨K.toNNReal, fun G _ v lam h hGo hGb hv hvc hfr hlow hMA => ?_⟩
  rw [ENNReal.coe_toNNReal hK]
  rcases G.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  -- Normalize `G` by an affine equivalence `T`, so that `ball 0 r ⊆ G' ⊆ ball 0 1`.
  obtain ⟨T, hTr, hT1⟩ := hnorm G hv.1 hGb ⟨x₀, hGo.interior_eq.symm ▸ hx₀⟩
  rw [show T '' G = T.symm ⁻¹' G from T.toEquiv.image_eq_preimage_symm G] at hTr hT1
  set G' := T.symm ⁻¹' G
  set d := |LinearMap.det (T.symm.linear : E →ₗ[ℝ] E)|
  have hμG : μ G = ENNReal.ofReal d * μ G' := by
    rw [← addHaar_image_affineEquiv μ T.symm, image_preimage_eq _ T.symm.surjective]
  obtain ⟨hG'o, hfr', hconv', hcont'⟩ :=
    isOpen_frontier_convexOn_continuousOn_preimage_symm T hGo hv hvc
  have hG'b : Bornology.IsBounded G' := isBounded_ball.subset hT1
  -- The comparison function `w y = (a / 2) (‖y‖² - r²)` with `aⁿ = λ d²`.
  set a := ((lam : ℝ) * d ^ 2) ^ (n⁻¹ : ℝ)
  have ha : 0 ≤ a := by positivity
  have han : a ^ n = lam * d ^ 2 := Real.rpow_inv_natCast_pow (by positivity) hn
  -- The Monge–Ampère measure of `v ∘ T⁻¹` dominates `aⁿ μ = λ d² μ` on `G'`, which is that of `w`.
  have hle : mongeAmpereMeasure μ (fun y => if y ∈ G' then
        ((a / 2 * ‖y‖ ^ 2 + -(a / 2 * r ^ 2) : ℝ) : EReal) else ⊤) ≤
      mongeAmpereMeasure μ (fun y => if y ∈ G' then (v (T.symm y) : EReal) else ⊤) := by
    rw [mongeAmpereMeasure_ite_mul_norm_sq_add μ hG'o hconv'.1 ha, han, Measure.le_iff]
    intro s hs
    rw [mongeAmpereMeasure_ite_comp_symm_apply μ T G v hs]
    refine le_trans ?_ (mul_le_mul' le_rfl (Measure.le_iff'.1 hMA (T.symm '' s)))
    rw [_root_.smul_apply, Measure.restrict_apply hs, smul_eq_mul, _root_.smul_apply,
      smul_eq_mul, Measure.restrict_apply' hGo.measurableSet, ← image_inter_preimage,
      addHaar_image_affineEquiv μ T.symm, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_coe_nnreal]
    exact le_of_eq (by ring)
  -- Hence `a r² / 2 ≤ h`, so `λ d² ≤ (2 h / r²)ⁿ`.
  have hah := mul_sq_div_two_le_of_mongeAmpereMeasure_le μ hr ha hG'o hG'b hconv' hcont'
    (fun y hy => hfr _ (by rw [hfr'] at hy; exact hy)) hTr (fun y hy => hlow _ hy) hle
  have hh : 0 ≤ h := by nlinarith [mul_nonneg ha (sq_nonneg r)]
  have har : a ≤ 2 * h / r ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hpow : (lam : ℝ) * d ^ 2 ≤ (2 / r ^ 2) ^ n * h ^ n := by
    rw [← han, ← mul_pow]
    exact pow_le_pow_left₀ ha (by rw [div_mul_eq_mul_div]; exact har) n
  -- Finally `μ(G) = d μ(G') ≤ d μ(ball 0 1)`.
  exact mul_sq_le_ofReal_mul_ofReal_pow (abs_nonneg _) hh hpow
    (hμG ▸ mul_le_mul' le_rfl (measure_mono hT1))

omit [Nontrivial E] in
/-- **The volume of a domain is controlled by the depth of a convex function on a homothetic
copy.** There is a constant `C`, depending only on `E` and `μ`, with the following property. Let
`G` be a bounded open set and `v` convex on `G`, continuous on its closure, with `v ≤ 0` on the
frontier of `G` and `v ≥ -h` on `G`. If, for some `w ∈ G` and `0 < τ ≤ 1`, the Monge–Ampère
measure of `v` (extended by `⊤` off `G`) is at least `λ μ` on the homothetic copy
`w + τ (G - w)`, then `λ τ ^ (2 n) μ(G)² ≤ C hⁿ`, where `n = finrank ℝ E`. So a lower bound on a
fixed fraction of `G` controls its volume; for `τ = 1` this is
`TauCeti.exists_mul_measure_sq_le_mul_ofReal_pow`. -/
theorem exists_mul_pow_mul_measure_sq_le_mul_ofReal_pow :
    ∃ C : ℝ≥0, ∀ (G : Set E) [DecidablePred (· ∈ G)] (v : E → ℝ) (lam τ : ℝ≥0) (h : ℝ) (w : E),
      IsOpen G → Bornology.IsBounded G → ConvexOn ℝ G v → ContinuousOn v (closure G) →
      (∀ x ∈ frontier G, v x ≤ 0) → (∀ x ∈ G, -h ≤ v x) → w ∈ G → 0 < τ → τ ≤ 1 →
      (lam : ℝ≥0∞) • μ.restrict (AffineMap.homothety w (τ : ℝ) '' G) ≤
        mongeAmpereMeasure μ (fun x => if x ∈ G then (v x : EReal) else ⊤) →
      lam * τ ^ (2 * finrank ℝ E) * μ G ^ 2 ≤ C * ENNReal.ofReal h ^ finrank ℝ E := by
  classical
  obtain ⟨C, hC⟩ := exists_mul_measure_sq_le_mul_ofReal_pow μ (E := E)
  refine ⟨C, fun G _ v lam τ h w hGo hGb hv hvc hfr hlow hw hτ hτ1 hMA => ?_⟩
  set G' := AffineMap.homothety w (τ : ℝ) '' G
  have hG'G : G' ⊆ G := hv.1.image_homothety_subset hw τ.coe_nonneg hτ1
  have hG'o : IsOpen G' :=
    AffineMap.homothety_isOpenMap w (τ : ℝ) (NNReal.coe_pos.2 hτ).ne' G hGo
  have hG'c : Convex ℝ G' := hv.1.affine_image (AffineMap.homothety w (τ : ℝ))
  -- `v ≤ 0` on the frontier of `G'`: on `G` by the comparison principle against `0`.
  have hfr' (x : E) (hx : x ∈ frontier G') : v x ≤ 0 := by
    have hxcl : x ∈ closure G := closure_mono hG'G (frontier_subset_closure hx)
    by_cases hxG : x ∈ G
    swap
    · exact hfr x ⟨hxcl, by rwa [hGo.interior_eq]⟩
    rcases subsingleton_or_nontrivial E with _ | _
    · have hxint : x ∈ interior G' := by
        rw [hG'o.interior_eq]
        exact ⟨x, hxG, Subsingleton.elim _ _⟩
      exact absurd hxint hx.2
    exact le_of_mongeAmpereMeasure_le_of_le_frontier μ hGo hGb (convexOn_const 0 hv.1) hv
      continuousOn_const hvc (by rw [mongeAmpereMeasure_ite_const]; exact Measure.zero_le _) hfr hxG
  -- The lower bound on `G'` is a lower bound for the Monge–Ampère measure of `v` on `G'`.
  have hMA' : (lam : ℝ≥0∞) • μ.restrict G' ≤
      mongeAmpereMeasure μ (fun x => if x ∈ G' then (v x : EReal) else ⊤) := by
    rw [mongeAmpereMeasure_ite_eq_restrict μ hG'o hG'c hG'G hv]
    calc (lam : ℝ≥0∞) • μ.restrict G' = ((lam : ℝ≥0∞) • μ.restrict G').restrict G' := by
          simp only [Measure.restrict_smul,
            Measure.restrict_restrict hG'o.measurableSet, inter_self]
      _ ≤ _ := Measure.restrict_mono_measure hMA _
  have key := hC G' v lam h hG'o (hGb.subset hG'G) (hv.subset hG'G hG'c)
    (hvc.mono (closure_mono hG'G)) hfr' (fun x hx => hlow x (hG'G hx)) hMA'
  rw [addHaar_image_homothety, abs_of_nonneg (by positivity), ENNReal.ofReal_pow τ.coe_nonneg,
    ENNReal.ofReal_coe_nnreal] at key
  calc (lam : ℝ≥0∞) * τ ^ (2 * finrank ℝ E) * μ G ^ 2 =
        lam * ((τ : ℝ≥0∞) ^ finrank ℝ E * μ G) ^ 2 := by ring
    _ ≤ _ := key

/-! ### Sections -/

/-- **Lower volume estimate for sections.** There is a constant `C`, depending only on `E` and
`μ`, with the following property. Let `u` be convex on an open set `Ω`, let `x ∈ Ω`, and let
`S = {y ∈ Ω | u y < u x + ℓ (y - x) + h}` be a bounded section whose closure lies in `Ω`. Then
`hⁿ ≤ C μ(S) MA_u(S)` for the Monge–Ampère measure of `u` extended by `⊤` off `Ω`, where
`n = finrank ℝ E`. In particular, if `MA_u ≤ Λ μ` on `Ω`, then `hⁿ ≤ C Λ μ(S)²`. -/
theorem exists_ofReal_pow_le_mul_measure_convexSection_mul_mongeAmpereMeasure :
    ∃ C : ℝ≥0, ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (x : E) (ℓ : E →ₗ[ℝ] ℝ)
      (h : ℝ), IsOpen Ω → ConvexOn ℝ Ω u → x ∈ Ω →
      Bornology.IsBounded (convexSection Ω u x ℓ h) → closure (convexSection Ω u x ℓ h) ⊆ Ω →
      ENNReal.ofReal h ^ finrank ℝ E ≤ C * μ (convexSection Ω u x ℓ h) *
        mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤)
          (convexSection Ω u x ℓ h) := by
  classical
  obtain ⟨C, hC⟩ := exists_ofReal_neg_pow_le_mul_measure_mul_mongeAmpereMeasure μ (E := E)
  refine ⟨C, fun Ω _ u x ℓ h hΩ hu hx hSb hSΩ => ?_⟩
  set S := convexSection Ω u x ℓ h
  rcases le_or_gt h 0 with hh | hh
  · rw [ENNReal.ofReal_of_nonpos hh, zero_pow finrank_pos.ne']
    exact bot_le
  have hℓ : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have huc : ContinuousOn u Ω := hu.continuousOn hΩ
  have hSo : IsOpen S := isOpen_convexSection hΩ huc hℓ
  -- Subtract the plane: `v y = u y - u x - ℓ (y - x) - h` vanishes on the boundary of `S`.
  set c := ℓ x - u x - h
  have hfr : ∀ y ∈ frontier S, 0 ≤ u y + (-ℓ) y + c := fun y hy => by
    have := eq_of_mem_frontier_convexSection hΩ huc hℓ (hSΩ (frontier_subset_closure hy)) hy
    simp only [LinearMap.neg_apply, map_sub, c] at this ⊢
    linarith
  have key := hC S (fun y => u y + (-ℓ) y + c) hSo hSb
    (convexOn_convexSection_add_linearMap hu (-ℓ) c)
    (continuousOn_closure_convexSection_add_linearMap huc hℓ.neg hSΩ c) hfr x
    (mem_convexSection_iff.2 ⟨hx, by simpa using hh⟩)
  beta_reduce at key
  rw [mongeAmpereMeasure_ite_convexSection_add_linearMap μ hΩ hu, Measure.restrict_apply_self,
    show -(u x + (-ℓ) x + c) = h by simp only [LinearMap.neg_apply, c]; ring] at key
  exact key

omit [Nontrivial E] in
/-- **Upper volume estimate for sections.** There is a constant `C`, depending only on `E` and
`μ`, with the following property. Let `u` be convex on an open set `Ω`, let `ℓ` be a supporting
slope of `u` at `x`, and let `S = {y ∈ Ω | u y < u x + ℓ (y - x) + h}` be a bounded section whose
closure lies in `Ω`. If the Monge–Ampère measure of `u` (extended by `⊤` off `Ω`) is at least
`λ μ` on `Ω`, then `λ μ(S)² ≤ C hⁿ`, where `n = finrank ℝ E`. -/
theorem exists_mul_measure_convexSection_sq_le_mul_ofReal_pow :
    ∃ C : ℝ≥0, ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (x : E) (ℓ : E →ₗ[ℝ] ℝ)
      (h : ℝ) (lam : ℝ≥0), IsOpen Ω → ConvexOn ℝ Ω u → (∀ y ∈ Ω, u x + (ℓ y - ℓ x) ≤ u y) →
      Bornology.IsBounded (convexSection Ω u x ℓ h) → closure (convexSection Ω u x ℓ h) ⊆ Ω →
      (lam : ℝ≥0∞) • μ.restrict Ω ≤
        mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) →
      lam * μ (convexSection Ω u x ℓ h) ^ 2 ≤ C * ENNReal.ofReal h ^ finrank ℝ E := by
  classical
  obtain ⟨C, hC⟩ := exists_mul_measure_sq_le_mul_ofReal_pow μ (E := E)
  refine ⟨C, fun Ω _ u x ℓ h lam hΩ hu hℓx hSb hSΩ hMA => ?_⟩
  set S := convexSection Ω u x ℓ h
  have hℓ : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have huc : ContinuousOn u Ω := hu.continuousOn hΩ
  have hSo : IsOpen S := isOpen_convexSection hΩ huc hℓ
  -- Subtract the plane: `v y = u y - u x - ℓ (y - x) - h` lies between `-h` and `0` on `S`.
  set c := ℓ x - u x - h
  have hfr : ∀ y ∈ frontier S, u y + (-ℓ) y + c ≤ 0 := fun y hy => by
    have := eq_of_mem_frontier_convexSection hΩ huc hℓ (hSΩ (frontier_subset_closure hy)) hy
    simp only [LinearMap.neg_apply, map_sub, c] at this ⊢
    linarith
  have hlow : ∀ y ∈ S, -h ≤ u y + (-ℓ) y + c := fun y hy => by
    have := hℓx y (mem_convexSection_iff.1 hy).1
    simp only [LinearMap.neg_apply, c]
    linarith
  exact hC S (fun y => u y + (-ℓ) y + c) lam h hSo hSb
    (convexOn_convexSection_add_linearMap hu (-ℓ) c)
    (continuousOn_closure_convexSection_add_linearMap huc hℓ.neg hSΩ c) hfr hlow
    (smul_restrict_le_mongeAmpereMeasure_ite_convexSection_add_linearMap μ hΩ hu (-ℓ) c hMA)

omit [Nontrivial E] in
/-- **Sections are bounded.** Let `Ω` be open and `λ μ ≤ MA_u` on `Ω` with `0 < λ`, for the
Monge–Ampère measure of `u` extended by `⊤` off `Ω` (so `Ω` and `u` are convex), and let `ℓ` be a
slope with `u x + ℓ (y - x) ≤ u y` on `Ω`. Then every section `{y ∈ Ω | u y < u x + ℓ (y - x) + h}`
is bounded, even if `Ω` is not. -/
theorem _root_.MeasureTheory.Measure.isBounded_convexSection_of_smul_restrict_le_mongeAmpereMeasure
    {Ω : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ} {x : E} {ℓ : E →ₗ[ℝ] ℝ} {lam : ℝ≥0}
    (hΩ : IsOpen Ω) (hlam : 0 < lam) (hlo : (lam : ℝ≥0∞) • μ.restrict Ω ≤
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤))
    (hℓ : ∀ y ∈ Ω, u x + (ℓ y - ℓ x) ≤ u y) (h : ℝ) :
    Bornology.IsBounded (convexSection Ω u x ℓ h) := by
  have hu := μ.convexOn_of_smul_restrict_le_mongeAmpereMeasure_ite hΩ (ENNReal.coe_pos.2 hlam) hlo
  set S := convexSection Ω u x ℓ h
  have hSo : IsOpen S :=
    isOpen_convexSection hΩ (hu.continuousOn hΩ) ℓ.continuous_of_finiteDimensional
  have hSc : Convex ℝ S := convex_convexSection hu
  obtain hS | ⟨z, hz⟩ := S.eq_empty_or_nonempty
  · rw [hS]
    exact Bornology.isBounded_empty
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 hSo z hz
  -- `T` is the image of `S` under the homothety with centre `z` and ratio `1 / 2`; the balls of
  -- radius `r / 4` about its points lie in `S`.
  set T := AffineMap.homothety z (2 : ℝ) ⁻¹' S
  have hTo : IsOpen T := hSo.preimage (AffineMap.homothety_continuous z 2)
  have hTS (t : E) (ht : t ∈ T) : closedBall t (r / 4) ⊆ S := by
    have hb := hSc.ball_add_smul_sub_subset hrS ht (t := 1 / 2) (by norm_num) (by norm_num)
    have ht' : z + (1 / 2 : ℝ) • (AffineMap.homothety z (2 : ℝ) t - z) = t := by
      simp [AffineMap.homothety_apply]
    rw [ht'] at hb
    exact (closedBall_subset_ball (by linarith)).trans hb
  -- So the slopes supporting `v = u - u x - ℓ (· - x) ∈ [0, h)` at the points of `T` are bounded.
  have hv : ConvexOn ℝ Ω fun y => u y + (-ℓ) y + (ℓ x - u x) :=
    (hu.add ((-ℓ).convexOn hu.1)).add_const _
  have hle : (lam : ℝ≥0∞) * μ T ≤ μ (closedBall 0 (2 * h / (r / 4))) := by
    have hTΩ : T ⊆ Ω := fun t ht =>
      convexSection_subset (hTS t ht (mem_closedBall_self (by positivity)))
    calc (lam : ℝ≥0∞) * μ T = ((lam : ℝ≥0∞) • μ.restrict Ω) T := by
          rw [_root_.smul_apply, Measure.restrict_eq_self _ hTΩ, smul_eq_mul]
      _ ≤ _ := Measure.le_iff'.1 hlo T
      _ ≤ _ := by
          rw [← mongeAmpereMeasure_ite_add_linearMap μ u (-ℓ) (ℓ x - u x),
            mongeAmpereMeasure_ite_apply μ hΩ hv AbsolutelyContinuous.rfl hTo.measurableSet]
          refine measure_mono (iUnion₂_subset fun t ht p hp => mem_closedBall_zero_iff.2 ?_)
          rw [le_div_iff₀' (by positivity)]
          refine mul_norm_le_of_forall_add_inner_le
            (u := fun y => u y + (-ℓ) y + (ℓ x - u x)) (by positivity)
            ((hTS t ht.1).trans convexSection_subset) (fun w hw => ?_) hp
          have hw' := mem_convexSection_iff.1 (hTS t ht.1 hw)
          have hw0 := hℓ w hw'.1
          rw [map_sub] at hw'
          rw [abs_le, LinearMap.neg_apply]
          constructor <;> linarith [hw'.2]
  have hTb : Bornology.IsBounded T :=
    (μ.isBounded_iff_measure_ne_top_of_convex (hSc.affine_preimage _)
      ⟨z, hTo.interior_eq.symm ▸ (by simpa [T] using hz)⟩).2 fun htop => by
        rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hlam.ne')] at hle
        exact measure_closedBall_lt_top.not_ge hle
  refine ((lipschitzWith_homothety z (2 : ℝ)).isBounded_image hTb).subset fun y hy =>
    ⟨AffineMap.homothety z (1 / 2 : ℝ) y, by simpa [T, AffineMap.homothety_apply] using hy,
      by simp [AffineMap.homothety_apply]⟩

end TauCeti

namespace MeasureTheory.Measure

open TauCeti Set Metric
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Localization near a point of strict convexity.** Let `u` be strictly convex on a neighbourhood
of a point `x₀` of the open set `X`, and let `λ μ ≤ MA_u` on `X` and `MA_u ≤ Λ μ` on `X`, with
`0 < λ`, for the Monge–Ampère measure of `u` extended by `⊤` off a set `Ω`. Then there are
concentric balls `B(x₀, r) ⊆ B(x₀, δ) ⊆ X` and a height `H > 0` such that `u` is convex on
`B(x₀, δ)`, every section of `u` relative to `B(x₀, δ)` with height `H`, centre in `B(x₀, r)` and a
supporting slope is bounded with closure inside `B(x₀, δ)`, and the bounds `λ μ ≤ MA ≤ Λ μ` hold on
`B(x₀, δ)` for the Monge–Ampère measure of `u` extended by `⊤` off `B(x₀, δ)`. -/
theorem exists_ball_forall_isBounded_convexSection_of_strictConvexOn (μ : Measure E)
    [μ.IsAddHaarMeasure] {Ω X U : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ} {x₀ : E}
    {lam Lam : ℝ≥0} (hlam : 0 < lam) (hX : IsOpen X) (hx₀ : x₀ ∈ X) (hU : U ∈ 𝓝 x₀)
    (hUsc : StrictConvexOn ℝ U u)
    (hlo : (lam : ℝ≥0∞) • μ.restrict X ≤
      mongeAmpereMeasure μ (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤))
    (hhi : (mongeAmpereMeasure μ (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤)).restrict X ≤
      (Lam : ℝ≥0∞) • μ) :
    ∃ δ r H : ℝ, 0 < r ∧ r ≤ δ ∧ 0 < H ∧ ball x₀ δ ⊆ X ∧ ConvexOn ℝ (ball x₀ δ) u ∧
      (∀ x ∈ ball x₀ r, ∀ n : E →ₗ[ℝ] ℝ, (∀ y ∈ ball x₀ δ, u x + (n y - n x) ≤ u y) →
        Bornology.IsBounded (convexSection (ball x₀ δ) u x n H) ∧
          closure (convexSection (ball x₀ δ) u x n H) ⊆ ball x₀ δ) ∧
      ∀ [DecidablePred (· ∈ ball x₀ δ)],
        (lam : ℝ≥0∞) • μ.restrict (ball x₀ δ) ≤
          mongeAmpereMeasure μ (fun y ↦ if y ∈ ball x₀ δ then (u y : EReal) else ⊤) ∧
        mongeAmpereMeasure μ (fun y ↦ if y ∈ ball x₀ δ then (u y : EReal) else ⊤) ≤
          (Lam : ℝ≥0∞) • μ.restrict (ball x₀ δ) := by
  have hlam' : (0 : ℝ≥0∞) < lam := ENNReal.coe_pos.2 hlam
  obtain ⟨δ, hδ, hδXU⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hX.mem_nhds hx₀) hU)
  have hδX : ball x₀ δ ⊆ X := hδXU.trans inter_subset_left
  have hB := hUsc.subset (hδXU.trans inter_subset_right) (convex_ball x₀ δ)
  have hball : closedBall x₀ (δ / 2) ⊆ ball x₀ δ := closedBall_subset_ball (half_lt_self hδ)
  obtain ⟨δ₁, hδ₁, H, hH, hsec⟩ := hB.convexOn.exists_forall_mem_ball_of_lt_add_inner isOpen_ball
    (half_pos hδ) hball fun p hp y hy => by
      simpa only [innerₗ_apply_apply, real_inner_comm] using
        hB.add_lt_of_forall_add_le (ℓ := innerₗ E p) (mem_ball_self hδ)
          (by simpa only [innerₗ_apply_apply, real_inner_comm] using hp)
          (hball (sphere_subset_closedBall hy)) (ne_of_mem_sphere hy (half_pos hδ).ne')
  refine ⟨δ, min δ₁ (δ / 2), H, lt_min hδ₁ (half_pos hδ),
    (min_le_right _ _).trans (half_le_self hδ.le), hH, hδX, hB.convexOn, fun x hx n hn => ?_, ?_⟩
  · -- The slope `n` is the inner product with a vector `p`.
    set p := (InnerProductSpace.toDual ℝ E).symm n.toContinuousLinearMap
    have hp (y z : E) : inner ℝ (y - z) p = n y - n z := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, map_sub,
        LinearMap.coe_toContinuousLinearMap']
    have hS : convexSection (ball x₀ δ) u x n H ⊆ ball x₀ (δ / 2) := fun y hy =>
      hsec x (ball_subset_ball (min_le_left _ _) hx) p (fun z hz => by rw [hp]; exact hn z hz) y
        (convexSection_subset hy) (by
          rw [hp, ← map_sub]
          exact (mem_convexSection_iff.1 hy).2)
    exact ⟨isBounded_ball.subset hS,
      (closure_mono hS).trans (closure_ball_subset_closedBall.trans hball)⟩
  · intro _
    have hΩMA : mongeAmpereMeasure μ (fun y => if y ∈ ball x₀ δ then (u y : EReal) else ⊤) =
        (mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤)).restrict
          (ball x₀ δ) :=
      mongeAmpereMeasure_ite_eq_restrict μ isOpen_ball (convex_ball x₀ δ)
        (hδX.trans (μ.subset_of_smul_restrict_le_mongeAmpereMeasure_ite hX hlam' hlo))
        (μ.convexOn_of_mongeAmpereMeasure_ne_zero
          (μ.mongeAmpereMeasure_ne_zero_of_smul_restrict_le hlam' (hX.measure_pos μ ⟨x₀, hx₀⟩) hlo))
    constructor <;>
      rw [hΩMA, ← Measure.restrict_restrict_of_subset hδX, ← Measure.restrict_smul]
    exacts [Measure.restrict_mono_measure hlo _, Measure.restrict_mono_measure hhi _]

end MeasureTheory.Measure
