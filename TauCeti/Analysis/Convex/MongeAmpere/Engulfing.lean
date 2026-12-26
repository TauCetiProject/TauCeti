/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MongeAmpere.Section
import TauCeti.Analysis.Convex.Section.Dilation
import TauCeti.Analysis.Convex.Segment.Basic
import TauCeti.MeasureTheory.Measure.Smul

/-!
# The engulfing property of sections of Monge–Ampère solutions

Let `E` be a real inner product space of finite dimension `n` with an additive Haar measure
`μ`, and let `u` be convex on an open set `Ω` with `λ μ ≤ MA_u ≤ Λ μ` on `Ω`, where `MA_u` is the
Aleksandrov Monge–Ampère measure of `u` and `0 < λ`. Write
`S(x, h) = {y ∈ Ω | u y < u x + ℓ (y - x) + h}` for the section of `u` at `x` with a supporting
slope `ℓ` and height `h`. This file proves Caffarelli's **engulfing property**: there is a
constant `C`, depending only on `E` and `μ`, such that whenever `S(x, 2h)` is bounded with closure
inside `Ω`, every `y ∈ S(x, h)` and every supporting slope `m` of `u` at `y` satisfy

  `S(x, h) ⊆ S(y, θ h)` with `θ = 1 + C Λ / λ`,

where `S(y, θ h)` is taken with the slope `m`. So every section centred at a point of `S(x, h)`,
of height `θ h`, swallows `S(x, h)`. Together with the volume estimates for
sections (`TauCeti.exists_mul_measure_convexSection_sq_le_mul_ofReal_pow`), this is the property
that lets sections play the role of balls in Caffarelli's interior regularity theory.

The engulfing property rests on an affine invariant interior estimate
(`TauCeti.exists_add_smul_sub_mem_of_mongeAmpereMeasure_le`). Let `v` be convex on a bounded open
set `G`, continuous on its closure, vanishing on its frontier and bounded below by `-k`, with
`λ μ ≤ MA_v` on `G` and `MA_v(G) ≤ Λ μ(G)`. If `v y ≤ -h` and `z ∈ G`, then `G` contains the
points `y + t (y - z)` for every `t ≥ 0` with `C Λ kⁿ t < λ hⁿ`: a point where `v` is deep is
uniformly far from the boundary of `G`, measured along chords. The lower bound is only needed on a
homothetic copy `w + τ (G - w)`, `0 < τ ≤ 1`, at the cost of replacing `λ` by `λ τ ^ (2 n)`
(`TauCeti.exists_mul_pow_mul_measure_sq_le_mul_ofReal_pow`). In a position normalized by an
affine equivalence (`TauCeti.exists_affineEquiv_ball_subset_image_subset_ball`), the point
`y` is within `2 t` of the boundary if `y + t (y - z)` leaves `G`
(`TauCeti.infDist_image_compl_le_of_add_smul_sub_notMem`). The depth bound
(`TauCeti.exists_ofReal_neg_pow_le_mul_ofReal_mul_measure_mul_mongeAmpereMeasure`) then bounds
`hⁿ` by `t` times the volume and the Monge–Ampère mass, and the volume estimate bounds their
product in terms of `kⁿ`.

For the engulfing property apply this to `v = u - u x - ℓ (· - x) - 2h` on `G = S(x, 2h)`, with
`k = 2h`, at `y ∈ S(x, h)`, where `v y < -h`. For `z ∈ S(x, h)` the point
`w = y + t (y - z)` lies in `G` for a fixed `t` comparable to `λ / Λ`, and the supporting plane at
`y` with slope `m` lies below `u w < u x + ℓ (w - x) + 2h`. Along the line through `z`, `y` and
`w` this bounds `m (y - z)` from above, which is the inequality `u z < u y + m (z - y) + θ h`.

## Main statements

* `TauCeti.infDist_image_compl_le_of_add_smul_sub_notMem` — distance to the boundary along a
  chord, in normalized position;
* `TauCeti.exists_add_smul_sub_mem_of_mongeAmpereMeasure_le` — the interior estimate along chords,
  with the lower bound `λ μ ≤ MA_v` only on a homothetic copy `w + τ (G - w)` of `G`, at the cost
  of a factor `τ ^ (2 n)`;
* `TauCeti.exists_add_smul_sub_mem_convexSection` — the same estimate on a section of `u`, with a
  slope that need not be supporting;
* `TauCeti.exists_convexSection_subset_convexSection` — **the engulfing property** of sections;
* `MeasureTheory.Measure.exists_forall_add_smul_sub_mem_convexSection_two_mul` — a chord of
  `S(x, 2h)` that ends in `S(x, h)` extends beyond that end by a fixed proportion of its length;
* `TauCeti.eventually_convexSection_subset_ball_of_mongeAmpereMeasure_bounds` — the sections at a
  point shrink to that point.

## References

* L. A. Caffarelli, *Some regularity properties of solutions of Monge Ampère equation*, Comm.
  Pure Appl. Math. 44 (1991), 965–969.
* C. E. Gutiérrez, *The Monge–Ampère Equation*, 2nd ed., Progress in Nonlinear Differential
  Equations and Their Applications 89, Birkhäuser, 2016, §3.3 (the engulfing property).
* A. Figalli, *The Monge–Ampère Equation and Its Applications*, Zurich Lectures in Advanced
  Mathematics, EMS, 2017, Chapter 4.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Measure Set Metric Module
open scoped ENNReal NNReal Topology

section Chord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Distance to the boundary along a chord, in normalized position.** Let `T` be an affine
equivalence mapping `G` into the unit ball. If `z ∈ G` and the point `y + t (y - z)`, with
`t ≥ 0`, lies outside `G`, then `T y` is within `2 t` of the complement of `T '' G`. -/
theorem infDist_image_compl_le_of_add_smul_sub_notMem {G : Set E} (T : E ≃ᵃ[ℝ] E)
    (hT : T '' G ⊆ ball 0 1) {y z : E} (hz : z ∈ G) {t : ℝ} (ht : 0 ≤ t)
    (hw : y + t • (y - z) ∉ G) : infDist (T y) (T '' G)ᶜ ≤ 2 * t := by
  -- If `y ∉ G`, then `T y` lies in the complement of `T '' G`, at distance `0`.
  by_cases hy : y ∈ G
  swap
  · rw [infDist_zero_of_mem fun h' => hy (T.injective.mem_set_image.1 h')]
    linarith
  -- `T` maps `y + t (y - z)` to `T y + t (T y - T z)`, and `‖T y - T z‖ < 2`.
  have hline (a b : E) : a + t • (a - b) = AffineMap.lineMap a b (-t) := by
    rw [AffineMap.lineMap_apply_module']
    module
  have hTw : T (y + t • (y - z)) = T y + t • (T y - T z) := by
    rw [hline, hline, T.apply_lineMap]
  refine (infDist_le_dist_of_mem (show T (y + t • (y - z)) ∈ (T '' G)ᶜ from
    fun h' => hw (T.injective.mem_set_image.1 h'))).trans ?_
  have hy' : ‖T y‖ < 1 := by simpa using hT (mem_image_of_mem T hy)
  have hz' : ‖T z‖ < 1 := by simpa using hT (mem_image_of_mem T hz)
  rw [hTw, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht]
  nlinarith [norm_sub_le (T y) (T z)]

end Chord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Deep points are far from the boundary along chords.** There is a constant `C`, depending
only on `E` and `μ`, with the following property. Let `G` be a bounded open set and `v` convex on
`G`, continuous on its closure, vanishing on its frontier and bounded below by `-k` on `G`, such
that the Monge–Ampère measure of `v` (extended by `⊤` off `G`) has mass `MA_v(G) ≤ Λ μ(G)` and is
at least `λ μ` on the homothetic copy `w + τ (G - w)` of `G` about some `w ∈ G`, `0 < τ ≤ 1`. If
`y, z ∈ G` and `v y ≤ -h` with `0 ≤ h`, then `y + t (y - z) ∈ G` for every `t ≥ 0` with
`C Λ kⁿ t < λ τ ^ (2 n) hⁿ`, where `n = finrank ℝ E`. With `τ = 1` the lower bound is required on
all of `G`. -/
theorem exists_add_smul_sub_mem_of_mongeAmpereMeasure_le :
    ∃ C : ℝ≥0, ∀ (G : Set E) [DecidablePred (· ∈ G)] (v : E → ℝ) (lam Lam τ : ℝ≥0) (h k : ℝ)
      (w : E), IsOpen G → Bornology.IsBounded G → ConvexOn ℝ G v → ContinuousOn v (closure G) →
      (∀ x ∈ frontier G, v x = 0) → (∀ x ∈ G, -k ≤ v x) → w ∈ G → 0 < τ → τ ≤ 1 →
      (lam : ℝ≥0∞) • μ.restrict (AffineMap.homothety w (τ : ℝ) '' G) ≤
        mongeAmpereMeasure μ (fun x => if x ∈ G then (v x : EReal) else ⊤) →
      mongeAmpereMeasure μ (fun x => if x ∈ G then (v x : EReal) else ⊤) G ≤ Lam * μ G →
      ∀ y ∈ G, 0 ≤ h → v y ≤ -h → ∀ z ∈ G, ∀ t : ℝ, 0 ≤ t →
        C * Lam * k ^ finrank ℝ E * t < lam * τ ^ (2 * finrank ℝ E) * h ^ finrank ℝ E →
        y + t • (y - z) ∈ G := by
  classical
  rcases subsingleton_or_nontrivial E with _ | _
  · -- In a subsingleton space every point is `y`.
    exact ⟨0, fun G _ v lam Lam τ h k w _ _ _ _ _ _ _ _ _ _ _ y hy _ _ z _ t _ _ =>
      by rwa [Subsingleton.elim (y + t • (y - z)) y]⟩
  obtain ⟨C₁, hC₁⟩ := exists_ofReal_neg_pow_le_mul_ofReal_mul_measure_mul_mongeAmpereMeasure μ
    (E := E)
  obtain ⟨C₂, hC₂⟩ := exists_mul_pow_mul_measure_sq_le_mul_ofReal_pow μ (E := E)
  set n := finrank ℝ E
  refine ⟨2 * C₁ * C₂, fun G _ v lam Lam τ h k w hGo hGb hv hvc hfr hlow hw hτ hτ1 hMA hMAG y hy
    hh hvy z hz t ht hlt => ?_⟩
  -- The volume estimate only sees `λ τ ^ (2 n)`.
  set lam' : ℝ≥0 := lam * τ ^ (2 * n) with hlam'
  have hvol : (lam' : ℝ≥0∞) * μ G ^ 2 ≤ C₂ * ENNReal.ofReal k ^ n := by
    simpa only [hlam', ENNReal.coe_mul, ENNReal.coe_pow] using hC₂ G v lam τ k w hGo hGb hv hvc
      (fun p hp => (hfr p hp).le) hlow hw hτ hτ1 hMA
  replace hlt : ((2 * C₁ * C₂ : ℝ≥0) : ℝ) * Lam * k ^ n * t < lam' * h ^ n := by
    simpa only [hlam', NNReal.coe_mul, NNReal.coe_pow] using hlt
  by_contra hout
  have hk : 0 ≤ k := by linarith [hlow y hy]
  -- If `y + t (y - z)` leaves `G`, then `y` is within `2 t` of the boundary in normalized position.
  have hdepth := hC₁ G v (2 * t) hGo hGb hv hvc (fun p hp => (hfr p hp).ge) y hy
    fun T hT => infDist_image_compl_le_of_add_smul_sub_notMem T hT hz ht hout
  set X := ENNReal.ofReal h ^ n
  have hX : X ≤ ENNReal.ofReal (-v y) ^ n :=
    pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (by linarith)) n
  -- Combine: `λ τ ^ (2 n) hⁿ ≤ 2 C₁ C₂ Λ kⁿ t`.
  have hle : lam' * X ≤ (2 * C₁ * C₂ : ℝ≥0) * Lam * ENNReal.ofReal k ^ n * ENNReal.ofReal t :=
    calc lam' * X ≤ lam' * (C₁ * ENNReal.ofReal (2 * t) * μ G * (Lam * μ G)) := by
          gcongr
          exact hX.trans (hdepth.trans (by gcongr))
      _ = 2 * C₁ * Lam * ENNReal.ofReal t * (lam' * μ G ^ 2) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
          ring
      _ ≤ 2 * C₁ * Lam * ENNReal.ofReal t * (C₂ * ENNReal.ofReal k ^ n) := by gcongr
      _ = (2 * C₁ * C₂ : ℝ≥0) * Lam * ENNReal.ofReal k ^ n * ENNReal.ofReal t := by
          push_cast
          ring
  -- This contradicts the hypothesis `C Λ kⁿ t < λ τ ^ (2 n) hⁿ`.
  have hlt' := (ENNReal.ofReal_lt_ofReal_iff ((by positivity : (0 : ℝ) ≤ _).trans_lt hlt)).2 hlt
  have hl : ENNReal.ofReal (lam' * h ^ n) = lam' * X := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow hh]
  have hr : ENNReal.ofReal ((2 * C₁ * C₂ : ℝ≥0) * Lam * k ^ n * t) =
      (2 * C₁ * C₂ : ℝ≥0) * Lam * ENNReal.ofReal k ^ n * ENNReal.ofReal t := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_pow hk]
  rw [hl, hr] at hlt'
  exact (not_le.2 hlt') hle

/-- **Deep points of a section are far from its boundary along chords.** There is a constant `C`,
depending only on `E` and `μ`, with the following property. Let `u` be convex on an open set `Ω`,
with `MA_u ≤ Λ μ` on `Ω` for the Monge–Ampère measure of `u` extended by `⊤` off `Ω`, and let the
section `S = S(x, H)` with slope `ℓ` be bounded with closure inside `Ω`. Let `MA_u ≥ λ μ` on the
homothetic copy `w + τ (S - w)` of `S` about some `w ∈ S`, `0 < τ ≤ 1`. If
`u ≥ u x + ℓ (· - x) + H - k` on `S`, `y, z ∈ S` and `u y ≤ u x + ℓ (y - x) + H - h` with
`0 ≤ h`, then `y + t (y - z) ∈ S` for every `t ≥ 0` with `C Λ kⁿ t < λ τ ^ (2 n) hⁿ`, where
`n = finrank ℝ E`. The slope `ℓ` need not be supporting at `x`. With `τ = 1` the lower bound is
required on all of `S`, as when `λ μ ≤ MA_u` on `Ω`. -/
theorem exists_add_smul_sub_mem_convexSection :
    ∃ C : ℝ≥0, ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (x : E) (ℓ : E →ₗ[ℝ] ℝ)
      (H h k : ℝ) (lam Lam τ : ℝ≥0) (w : E), IsOpen Ω → ConvexOn ℝ Ω u →
      Bornology.IsBounded (convexSection Ω u x ℓ H) → closure (convexSection Ω u x ℓ H) ⊆ Ω →
      w ∈ convexSection Ω u x ℓ H → 0 < τ → τ ≤ 1 →
      (lam : ℝ≥0∞) • μ.restrict (AffineMap.homothety w (τ : ℝ) '' convexSection Ω u x ℓ H) ≤
        mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) →
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) ≤
        (Lam : ℝ≥0∞) • μ.restrict Ω →
      (∀ y ∈ convexSection Ω u x ℓ H, u x + ℓ (y - x) + H - k ≤ u y) →
      ∀ y ∈ convexSection Ω u x ℓ H, 0 ≤ h → u y ≤ u x + ℓ (y - x) + H - h →
      ∀ z ∈ convexSection Ω u x ℓ H, ∀ t : ℝ, 0 ≤ t →
        C * Lam * k ^ finrank ℝ E * t < lam * τ ^ (2 * finrank ℝ E) * h ^ finrank ℝ E →
        y + t • (y - z) ∈ convexSection Ω u x ℓ H := by
  obtain ⟨C, hC⟩ := exists_add_smul_sub_mem_of_mongeAmpereMeasure_le μ (E := E)
  refine ⟨C, fun Ω _ u x ℓ H h k lam Lam τ w hΩ hu hSb hSΩ hw hτ hτ1 hMA hMA' hlow y hy hh hvy
    z hz t ht hlt => ?_⟩
  classical
  set G := convexSection Ω u x ℓ H
  have hℓ : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have huc : ContinuousOn u Ω := hu.continuousOn hΩ
  have hGo : IsOpen G := isOpen_convexSection hΩ huc hℓ
  have hGΩ : G ⊆ Ω := convexSection_subset
  -- Subtract the plane: `v p = u p - u x - ℓ (p - x) - H` vanishes on the frontier of `G`.
  set c := ℓ x - u x - H
  have hv (p : E) : u p + (-ℓ) p + c = u p - (u x + ℓ (p - x) + H) := by
    simp only [LinearMap.neg_apply, map_sub, c]
    ring
  have hfr : ∀ p ∈ frontier G, u p + (-ℓ) p + c = 0 := fun p hp => by
    rw [hv, eq_of_mem_frontier_convexSection hΩ huc hℓ (hSΩ (frontier_subset_closure hp)) hp,
      sub_self]
  have hMAup : mongeAmpereMeasure μ
      (fun p => if p ∈ G then ((u p + (-ℓ) p + c : ℝ) : EReal) else ⊤) G ≤ Lam * μ G := by
    rw [mongeAmpereMeasure_ite_convexSection_add_linearMap μ hΩ hu, Measure.restrict_apply_self]
    simpa [Measure.restrict_apply hGo.measurableSet, inter_eq_left.2 hGΩ] using
      Measure.le_iff'.1 hMA' G
  -- The lower bound on the homothetic copy, which lies in `G`, passes to `v`.
  have hMAlo : (lam : ℝ≥0∞) • μ.restrict (AffineMap.homothety w (τ : ℝ) '' G) ≤ mongeAmpereMeasure μ
      (fun p => if p ∈ G then ((u p + (-ℓ) p + c : ℝ) : EReal) else ⊤) := by
    rw [mongeAmpereMeasure_ite_convexSection_add_linearMap μ hΩ hu, ← inter_eq_right.2
      ((convex_convexSection hu).image_homothety_subset hw τ.coe_nonneg hτ1),
      ← Measure.restrict_restrict hGo.measurableSet, ← Measure.restrict_smul]
    exact Measure.restrict_mono_measure hMA _
  exact hC G (fun p => u p + (-ℓ) p + c) lam Lam τ h k w hGo hSb
    (convexOn_convexSection_add_linearMap hu (-ℓ) c)
    (continuousOn_closure_convexSection_add_linearMap huc hℓ.neg hSΩ c) hfr
    (fun p hp => by rw [hv]; linarith [hlow p hp]) hw hτ hτ1 hMAlo hMAup y hy hh
    (by rw [hv]; linarith) z hz t ht hlt

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A lower bound `λ μ ≤ MA_u` on `Ω` holds on the image of any subset `S ⊆ Ω` under the homothety
of ratio `1`, the form taken by `TauCeti.exists_add_smul_sub_mem_convexSection` with `τ = 1`. -/
private lemma smul_restrict_image_homothety_one_le {Ω S : Set E} {ν : Measure E} {a : ℝ≥0∞} (w : E)
    (hSΩ : S ⊆ Ω) (hMA : a • μ.restrict Ω ≤ ν) :
    a • μ.restrict (AffineMap.homothety w ((1 : ℝ≥0) : ℝ) '' S) ≤ ν := by
  simpa only [NNReal.coe_one, AffineMap.homothety_one, AffineMap.coe_id, image_id] using
    Measure.smul_restrict_le_of_subset hSΩ hMA

/-- The arithmetic of the chord step in the engulfing property: with `C = 2 ^ (n + 2) * C₁ + 1`,
the step `2 λ / (C Λ)` makes `C₁ Λ (2 h) ^ n` times the step smaller than `λ h ^ n`. -/
private lemma step_mul_pow_lt (n : ℕ) {C₁ lam Lam h : ℝ} (hC₁ : 0 ≤ C₁) (hlam : 0 < lam)
    (hLam : 0 < Lam) (hh : 0 < h) :
    C₁ * Lam * (2 * h) ^ n * (2 * lam / ((2 ^ (n + 2) * C₁ + 1) * Lam)) < lam * h ^ n := by
  have hCr : 0 < 2 ^ (n + 2) * C₁ + 1 := by positivity
  have heq : C₁ * Lam * (2 * h) ^ n * (2 * lam / ((2 ^ (n + 2) * C₁ + 1) * Lam)) =
      2 ^ (n + 1) * C₁ / (2 ^ (n + 2) * C₁ + 1) * (lam * h ^ n) := by
    simp only [mul_pow, pow_succ]
    field_simp
  have hlt1 : 2 ^ (n + 1) * C₁ / (2 ^ (n + 2) * C₁ + 1) < 1 := by
    rw [div_lt_one hCr]
    have : (0 : ℝ) ≤ 2 ^ (n + 1) * C₁ := by positivity
    simp only [pow_succ] at this ⊢
    linarith
  rw [heq]
  exact mul_lt_of_lt_one_left (by positivity) hlt1

/-- **The engulfing property of sections.** There is a constant `C`, depending only on `E` and
`μ`, with the following property. Let `u` be convex on an open set `Ω`, with
`λ μ ≤ MA_u ≤ Λ μ` on `Ω` for the Monge–Ampère measure of `u` extended by `⊤` off `Ω` and
`0 < λ`, let `ℓ` be a supporting slope of `u` at `x`, and let the section `S(x, 2h)` be bounded
with closure inside `Ω`. Then for every `y ∈ S(x, h)` and every supporting slope `m` of `u` at `y`,
the section `S(x, h)` is contained in the section of `u` at `y` with slope `m` and height
`(1 + C Λ / λ) h`. -/
theorem exists_convexSection_subset_convexSection :
    ∃ C : ℝ≥0, ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (x : E) (ℓ : E →ₗ[ℝ] ℝ)
      (h : ℝ) (lam Lam : ℝ≥0), IsOpen Ω → ConvexOn ℝ Ω u → (∀ y ∈ Ω, u x + (ℓ y - ℓ x) ≤ u y) →
      Bornology.IsBounded (convexSection Ω u x ℓ (2 * h)) →
      closure (convexSection Ω u x ℓ (2 * h)) ⊆ Ω → 0 < lam →
      (lam : ℝ≥0∞) • μ.restrict Ω ≤
        mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) →
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) ≤
        (Lam : ℝ≥0∞) • μ.restrict Ω →
      ∀ y ∈ convexSection Ω u x ℓ h, ∀ m : E →ₗ[ℝ] ℝ, (∀ z ∈ Ω, u y + (m z - m y) ≤ u z) →
        convexSection Ω u x ℓ h ⊆ convexSection Ω u y m ((1 + C * Lam / lam) * h) := by
  obtain ⟨C₁, hC₁⟩ := exists_add_smul_sub_mem_convexSection μ (E := E)
  set n := finrank ℝ E
  refine ⟨2 ^ (n + 2) * C₁ + 1, fun Ω _ u x ℓ h lam Lam hΩ hu hℓx hSb hSΩ hlam hMA hMA' y hy m
    hm z hz => ?_⟩
  have hh : 0 < h := pos_of_mem_convexSection (hℓx y (convexSection_subset hy)) hy
  set G := convexSection Ω u x ℓ (2 * h)
  have hGo : IsOpen G :=
    isOpen_convexSection hΩ (hu.continuousOn hΩ) ℓ.continuous_of_finiteDimensional
  have hyG : y ∈ G := convexSection_mono_height (by linarith) hy
  have hzG : z ∈ G := convexSection_mono_height (by linarith) hz
  -- The upper bound `Λ` is positive, since `G` is a nonempty open set.
  have hLam : 0 < Lam :=
    ENNReal.coe_pos.1 <| Measure.pos_of_smul_le_smul (ENNReal.coe_pos.2 hlam) (hMA.trans hMA')
      (mt Measure.restrict_eq_zero.1
        (((hGo.measure_pos μ ⟨y, hyG⟩).trans_le (measure_mono convexSection_subset)).ne'))
  -- The step `t = 2 λ / (C Λ)` along the chord from `z` through `y` stays in `G`, where
  -- `u - u x - ℓ (· - x) - 2h` lies between `-2h` and `-h` at `y`.
  set Cr : ℝ := 2 ^ (n + 2) * C₁ + 1
  set t : ℝ := 2 * lam / (Cr * Lam)
  have ht : 0 < t := by positivity
  have hstep : (C₁ : ℝ) * Lam * (2 * h) ^ n * t < lam * h ^ n :=
    step_mul_pow_lt n C₁.val_nonneg (NNReal.coe_pos.2 hlam) (NNReal.coe_pos.2 hLam) hh
  have hw := hC₁ Ω u x ℓ (2 * h) h (2 * h) lam Lam 1 y hΩ hu hSb hSΩ hyG one_pos le_rfl
    (smul_restrict_image_homothety_one_le μ y convexSection_subset hMA) hMA'
    (fun p hp => by linarith [hℓx p (convexSection_subset hp), map_sub ℓ p x]) y hyG hh.le
    (by linarith [(mem_convexSection_iff.1 hy).2]) z hzG t ht.le (by simpa using hstep)
  -- The supporting plane at `y` with slope `m` lies below `u` at `w = y + t (y - z)`.
  have hθ : (1 + ((2 ^ (n + 2) * C₁ + 1 : ℝ≥0) : ℝ) * Lam / lam) * h = h + 2 * h / t := by
    simp only [t, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat,
      NNReal.coe_one, Cr]
    field_simp
  rw [hθ]
  exact mem_convexSection_of_add_smul_sub_mem (hℓx y (convexSection_subset hy)) hm hz ht hw

/-- **Chords ending in the smaller section extend inside the larger one.** For every `κ` there is
`t ∈ (0, 1]`, depending only on `E`, `μ` and `κ`, with the following property. Let `u` be convex on
an open set `Ω`, with `λ μ ≤ MA_u ≤ Λ μ` on `Ω` for the Monge–Ampère measure of `u` extended by `⊤`
off `Ω`, where `0 < λ` and `Λ ≤ κ λ`. Let `ℓ` be a supporting slope of `u` at `x`, and let the
section `S(x, 2h)` be bounded with closure inside `Ω`. Then `y + t (y - z) ∈ S(x, 2h)` for all
`y ∈ S(x, h)` and `z ∈ S(x, 2h)`. -/
theorem _root_.MeasureTheory.Measure.exists_forall_add_smul_sub_mem_convexSection_two_mul
    (κ : ℝ≥0) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (x : E)
      (ℓ : E →ₗ[ℝ] ℝ) (h : ℝ) (lam Lam : ℝ≥0), IsOpen Ω → ConvexOn ℝ Ω u →
      (∀ y ∈ Ω, u x + (ℓ y - ℓ x) ≤ u y) →
      Bornology.IsBounded (convexSection Ω u x ℓ (2 * h)) →
      closure (convexSection Ω u x ℓ (2 * h)) ⊆ Ω → 0 < lam → Lam ≤ κ * lam →
      (lam : ℝ≥0∞) • μ.restrict Ω ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) →
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) ≤ (Lam : ℝ≥0∞) • μ.restrict Ω →
      ∀ y ∈ convexSection Ω u x ℓ h, ∀ z ∈ convexSection Ω u x ℓ (2 * h),
        y + t • (y - z) ∈ convexSection Ω u x ℓ (2 * h) := by
  obtain ⟨C, hC⟩ := exists_add_smul_sub_mem_convexSection μ (E := E)
  set n := finrank ℝ E
  refine ⟨(C * κ * 2 ^ n + 1)⁻¹, by positivity, inv_le_one_of_one_le₀
    (le_add_of_nonneg_left (by positivity)), fun Ω _ u x ℓ h lam Lam hΩ hu hℓ hSb hSΩ hlam hκ
    hlo hhi y hy z hz => ?_⟩
  have hh : 0 < h := pos_of_mem_convexSection (hℓ y (convexSection_subset hy)) hy
  have hyS : y ∈ convexSection Ω u x ℓ (2 * h) := convexSection_mono_height (by linarith) hy
  have hu2 := (mem_convexSection_iff.1 hy).2
  have hκ' : (Lam : ℝ) ≤ κ * lam := by exact_mod_cast hκ
  refine hC Ω u x ℓ (2 * h) h (2 * h) lam Lam 1 y hΩ hu hSb hSΩ hyS one_pos le_rfl ?_ hhi
    (fun p hp => ?_) y hyS hh.le (by linarith) z hz _ (by positivity) ?_
  · rw [NNReal.coe_one, AffineMap.homothety_one, AffineMap.coe_id, image_id]
    exact (MeasureTheory.Measure.smul_restrict_le_of_subset convexSection_subset hlo)
  · have := hℓ p (convexSection_subset hp)
    rw [map_sub]
    linarith
  · rw [NNReal.coe_one, one_pow, mul_one, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    calc (C : ℝ) * Lam * (2 * h) ^ n ≤ C * (κ * lam) * (2 * h) ^ n := by gcongr
      _ = lam * h ^ n * (C * κ * 2 ^ n) := by rw [mul_pow]; ring
      _ < lam * h ^ n * (C * κ * 2 ^ n + 1) := by gcongr; exact lt_add_one _

variable {μ}

/-- **Small sections shrink to their centre.** Let `u` be convex on an open set `Ω`, with
`λ μ ≤ MA_u ≤ Λ μ` on `Ω` for the Monge–Ampère measure of `u` extended by `⊤` off `Ω`, where
`0 < λ`. Let `ℓ` be a supporting slope of `u` at `x ∈ Ω` such that the section `S(x, H)` of height
`H > 0` is bounded with closure inside `Ω`. Then every ball about `x` contains the sections
`S(x, k)` of all sufficiently small heights `k`. -/
theorem eventually_convexSection_subset_ball_of_mongeAmpereMeasure_bounds {Ω : Set E}
    [DecidablePred (· ∈ Ω)] {u : E → ℝ} {x : E} {ℓ : E →ₗ[ℝ] ℝ} {H : ℝ} {lam Lam : ℝ≥0}
    (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u) (hx : x ∈ Ω)
    (hℓ : ∀ y ∈ Ω, u x + (ℓ y - ℓ x) ≤ u y) (hH : 0 < H)
    (hSb : Bornology.IsBounded (convexSection Ω u x ℓ H))
    (hSΩ : closure (convexSection Ω u x ℓ H) ⊆ Ω) (hlam : 0 < lam)
    (hlo : (lam : ℝ≥0∞) • μ.restrict Ω ≤
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤))
    (hhi : mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) ≤
      (Lam : ℝ≥0∞) • μ.restrict Ω) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in 𝓝 0, convexSection Ω u x ℓ k ⊆ Metric.ball x η := by
  obtain ⟨t, ht, -, hchord⟩ :=
    μ.exists_forall_add_smul_sub_mem_convexSection_two_mul (Lam / lam)
  refine eventually_convexSection_subset_ball hH ht hη hSb fun k hk z hz => ?_
  have h := isBounded_convexSection_and_closure_subset_of_le
    (show 2 * (k / 2) ≤ H by linarith) ⟨hSb, hSΩ⟩
  have hk0 : 0 < k / 2 := pos_of_mem_convexSection (hℓ z (convexSection_subset hz)) hz
  have := hchord Ω u x ℓ (k / 2) lam Lam hΩ hu hℓ h.1 h.2 hlam (by rw [div_mul_cancel₀ _ hlam.ne'])
    hlo hhi z hz x (mem_convexSection_iff.2 ⟨hx, by simpa using hk0⟩)
  rwa [mul_div_cancel₀ _ two_ne_zero] at this

end TauCeti
