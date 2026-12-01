/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction
import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

/-!
# Localizing a superlevel set of the maximal function

Let `μ` be an additive Haar measure on a real normed space `E` of dimension `d`, let
`B_r = B(x₀, r)` and suppose that the maximal function of `f ≥ 0` is at most `t` at some point
`y ∈ B_r`. Balls about the points of `B_r` larger than `r` lie in a ball about `y` of three times
the radius, so on them the averages of `f` are at most `3ᵈ t`: above the level `3ᵈ t`, the maximal
function of `f` on `B_r` only sees balls of radius at most `r`, which lie in `B_{2r}`. If on
`B_{2r}` the function `f` is split as `f ≤ g + h`, with the averages of `h` over the balls of radius
at most `r` about the points of `B_r` bounded by `T`, then for `N ≥ 3ᵈ t` and `N ≥ 2 T`

`μ (B_r ∩ {M f > N}) ≤ 2 · 4ᵈ (∫_{B_{2r}} g) / N`

(`TauCeti.measure_ball_inter_lt_maximalFunction_le`), by the weak type `(1, 1)` bound for the
maximal function of `1_{B_{2r}} g`. The two comparisons of averages behind it are
`TauCeti.setLAverage_ball_le_three_pow_mul_of_maximalFunction_le` for the large balls and
`TauCeti.setLAverage_ball_le_maximalFunction_indicator_add` for the small ones.

A bound `M (1_s ‖h‖ₑ ^ k) (x) ≤ c` on the maximal function at a point `x` of a ball `B ⊆ s` bounds
the real average of `‖h‖ ^ k` over `B` by `2ᵈ c`
(`TauCeti.setAverage_norm_rpow_le_two_pow_mul_of_maximalFunction_indicator_le`), by the
comparison of the centred maximal function with the uncentred one.

This is the localization step of the Caffarelli–Peral and Byun–Wang approach to `W^{1,p}`
estimates. There `f = |∇u|²`, `h = |∇w|²` for a solution `w` of a nearby constant-coefficient
equation, whose gradient is bounded, and `g = |∇(u - w)|²`, whose integral is small; the lemma
then says that `{M |∇u|² > N}` occupies a small fraction of `B_r` as soon as `B_r` contains one
point where `M |∇u|² ≤ t`, for `N` large compared with `t`.

## References

* L. A. Caffarelli, I. Peral, *On `W^{1,p}` estimates for elliptic equations in divergence form*,
  Comm. Pure Appl. Math. **51** (1998), 1–21.
* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310.
-/

public section

open MeasureTheory Metric Module Set
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- If the maximal function of `f` is at most `t` at a point `y` with `dist x y < 2 r`, then the
average of `f` over every ball about `x` of radius larger than `r` is at most `3ᵈ t`, with `d` the
dimension. -/
theorem setLAverage_ball_le_three_pow_mul_of_maximalFunction_le {f : E → ℝ≥0∞} {x y : E}
    {r ρ : ℝ} {t : ℝ≥0∞} (hxy : dist x y < 2 * r) (hrρ : r < ρ)
    (hfy : maximalFunction μ f y ≤ t) :
    ⨍⁻ z in ball x ρ, f z ∂μ ≤ 3 ^ finrank ℝ E * t := by
  have hρ : 0 < ρ := (lt_of_le_of_lt (by linarith [dist_nonneg (x := x) (y := y)]) hrρ)
  have hsub : ball x ρ ⊆ ball y (3 * ρ) := fun z hz => by
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z x y]
  have hμρ : μ (ball x ρ) ≠ 0 := (measure_ball_pos μ x hρ).ne'
  have hμρ' : μ (ball x ρ) ≠ ∞ := measure_ball_lt_top.ne
  have hball3 : μ (ball y (3 * ρ)) = 3 ^ finrank ℝ E * μ (ball x ρ) := by
    rw [Measure.addHaar_ball_mul_of_pos μ y (by norm_num : (0 : ℝ) < 3),
      Measure.addHaar_ball_center μ x, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hint : ∫⁻ z in ball x ρ, f z ∂μ ≤ 3 ^ finrank ℝ E * t * μ (ball x ρ) := by
    calc ∫⁻ z in ball x ρ, f z ∂μ ≤ ∫⁻ z in ball y (3 * ρ), f z ∂μ := lintegral_mono_set hsub
      _ ≤ μ (ball y (3 * ρ)) * maximalFunction μ f y := by
          simpa only [eNorm_eq_self] using
            setLIntegral_ball_le_measure_mul_maximalFunction (f := f) (μ := μ)
              (measure_ball_lt_top (x := y) (r := 3 * ρ)).ne
      _ ≤ μ (ball y (3 * ρ)) * t := by gcongr
      _ = 3 ^ finrank ℝ E * t * μ (ball x ρ) := by rw [hball3, mul_right_comm]
  rw [setLAverage_eq, ENNReal.div_le_iff hμρ hμρ']
  exact hint

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- On a ball `B(x, ρ)` with `x ∈ B(x₀, r)` and `ρ ≤ r`, so that `B(x, ρ) ⊆ B(x₀, 2 r)`, the average
of `f ≤ g + h` is at most the maximal function of `1_{B(x₀, 2 r)} g` at `x` plus a bound `T` for the
average of `h`. -/
theorem setLAverage_ball_le_maximalFunction_indicator_add {f g h : E → ℝ≥0∞} {x₀ x : E}
    {r ρ : ℝ} {T : ℝ≥0∞} (hx : x ∈ ball x₀ r) (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hg : AEMeasurable g (μ.restrict (ball x₀ (2 * r))))
    (hfgh : ∀ᵐ x ∂μ.restrict (ball x₀ (2 * r)), f x ≤ g x + h x)
    (hh : ⨍⁻ z in ball x ρ, h z ∂μ ≤ T) :
    ⨍⁻ z in ball x ρ, f z ∂μ ≤ maximalFunction μ ((ball x₀ (2 * r)).indicator g) x + T := by
  have hsub2 : ball x ρ ⊆ ball x₀ (2 * r) := fun z hz => by
    rw [mem_ball] at hz hx ⊢
    linarith [dist_triangle z x x₀]
  have hfgh' : ∀ᵐ z ∂μ.restrict (ball x ρ),
      f z ≤ (ball x₀ (2 * r)).indicator g z + h z := by
    refine (ae_restrict_mem measurableSet_ball).mp ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub2 hfgh] with z hz hzm
    simpa only [indicator_of_mem (hsub2 hzm)] using hz
  have hg' : AEMeasurable ((ball x₀ (2 * r)).indicator g) (μ.restrict (ball x ρ)) :=
    ((hg.indicator measurableSet_ball).mono_measure (Measure.restrict_mono hsub2 le_rfl))
  calc ⨍⁻ z in ball x ρ, f z ∂μ ≤ ⨍⁻ z in ball x ρ, ((ball x₀ (2 * r)).indicator g z + h z) ∂μ :=
        laverage_mono_ae hfgh'
    _ = ⨍⁻ z in ball x ρ, (ball x₀ (2 * r)).indicator g z ∂μ + ⨍⁻ z in ball x ρ, h z ∂μ := by
        simp only [setLAverage_eq]
        rw [lintegral_add_left' hg', ENNReal.add_div]
    _ ≤ maximalFunction μ ((ball x₀ (2 * r)).indicator g) x + T := by
        gcongr
        simpa only [eNorm_eq_self] using
          setLAverage_le_maximalFunction μ ((ball x₀ (2 * r)).indicator g) x hρ

/-- **Localizing a superlevel set of the maximal function.** Let `μ` be an additive Haar measure in
dimension `d`, let `f ≤ g + h` almost everywhere on `B(x₀, 2 r)` with `g` almost everywhere
measurable there, and suppose that the averages of `h` over the balls of radius at most `r` about
the points of `B(x₀, r)` are at most `T`. If the maximal function of `f` is at most `t` at some
point of `B(x₀, r)`, then for every level `N` with `3ᵈ t ≤ N` and `2 T ≤ N`

`μ (B(x₀, r) ∩ {M f > N}) ≤ 2 · 4ᵈ (∫_{B(x₀, 2 r)} g) / N`. -/
theorem measure_ball_inter_lt_maximalFunction_le {f g h : E → ℝ≥0∞} {x₀ y : E} {r : ℝ}
    {t T N : ℝ≥0∞} (hy : y ∈ ball x₀ r) (hfy : maximalFunction μ f y ≤ t)
    (hg : AEMeasurable g (μ.restrict (ball x₀ (2 * r))))
    (hfgh : ∀ᵐ x ∂μ.restrict (ball x₀ (2 * r)), f x ≤ g x + h x)
    (hh : ∀ x ∈ ball x₀ r, ∀ ρ, 0 < ρ → ρ ≤ r → ⨍⁻ z in ball x ρ, h z ∂μ ≤ T)
    (hN3 : 3 ^ finrank ℝ E * t ≤ N) (hNT : 2 * T ≤ N) :
    μ (ball x₀ r ∩ {x | N < maximalFunction μ f x}) ≤
      2 * 4 ^ finrank ℝ E * (∫⁻ x in ball x₀ (2 * r), g x ∂μ) / N := by
  have hT : T ≤ N / 2 := by
    rw [ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), mul_comm]
    exact hNT
  -- Above the level `N`, the maximal function of `f` on `B(x₀, r)` is controlled by that of
  -- `1_{B(x₀, 2 r)} g`: balls of radius larger than `r` see averages at most `3ᵈ t ≤ N`.
  have hsub : ball x₀ r ∩ {x | N < maximalFunction μ f x} ⊆
      {x | N / 2 < maximalFunction μ ((ball x₀ (2 * r)).indicator g) x} := by
    rintro x ⟨hx, hxN⟩
    obtain ⟨ρ, hρ, hlt⟩ := lt_maximalFunction_iff.mp hxN
    simp only [eNorm_eq_self] at hlt
    have hρr : ρ ≤ r := by
      by_contra! hrρ
      have hxy : dist x y < 2 * r := by
        rw [mem_ball] at hx hy
        linarith [dist_triangle_right x y x₀]
      exact (hlt.trans_le ((setLAverage_ball_le_three_pow_mul_of_maximalFunction_le hxy hrρ
        hfy).trans hN3)).false
    -- So `N < M g' x + T ≤ M g' x + N / 2`, whence `N / 2 < M g' x`.
    have h1 := (hlt.trans_le (setLAverage_ball_le_maximalFunction_indicator_add hx hρ hρr hg hfgh
      (hh x hx ρ hρ hρr))).trans_le (add_le_add_right hT _)
    rw [mem_ofPred_eq]
    by_contra! hle
    have h2 := add_le_add_left hle (N / 2)
    rw [ENNReal.add_halves] at h2
    exact (h1.trans_le h2).false
  -- The weak type `(1, 1)` bound for `1_{B(x₀, 2 r)} g`.
  calc μ (ball x₀ r ∩ {x | N < maximalFunction μ f x})
      ≤ μ {x | N / 2 < maximalFunction μ ((ball x₀ (2 * r)).indicator g) x} := measure_mono hsub
    _ ≤ 4 ^ finrank ℝ E * (∫⁻ x, ‖(ball x₀ (2 * r)).indicator g x‖ₑ ∂μ) / (N / 2) :=
        measure_lt_maximalFunction_le μ _
    _ = 2 * 4 ^ finrank ℝ E * (∫⁻ x in ball x₀ (2 * r), g x ∂μ) / N := by
        simp only [eNorm_eq_self, lintegral_indicator measurableSet_ball]
        rw [div_eq_mul_inv, ENNReal.inv_div (.inl ENNReal.ofNat_ne_top) (.inl two_ne_zero),
          div_eq_mul_inv, div_eq_mul_inv]
        ring

/-- If the maximal function of `1_s ‖h‖ₑ ^ k`, for `k > 0`, is at most `c` at a point `x` of a ball
`B ⊆ s`, then the average of `‖h‖ ^ k` over `B` is at most `2ᵈ c`, with `d` the dimension. This is
`TauCeti.ofReal_setAverage_norm_rpow_le_two_pow_mul_maximalFunction` for `1_s h`, read in real
numbers. -/
theorem setAverage_norm_rpow_le_two_pow_mul_of_maximalFunction_indicator_le {G : Type*}
    [NormedAddCommGroup G] {h : E → G} {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) {s : Set E}
    {x y : E} {r : ℝ} (hx : x ∈ ball y r) (hs : ball y r ⊆ s)
    (hM : maximalFunction μ (s.indicator fun z => ‖h z‖ₑ ^ k) x ≤ ENNReal.ofReal c) :
    ⨍ z in ball y r, ‖h z‖ ^ k ∂μ ≤ 2 ^ finrank ℝ E * c := by
  have h1 := ofReal_setAverage_norm_rpow_le_two_pow_mul_maximalFunction μ hk.le hx
    (h := s.indicator h)
  have hind : (fun z => ‖s.indicator h z‖ₑ ^ k) = s.indicator fun z => ‖h z‖ₑ ^ k := by
    funext z
    by_cases hz : z ∈ s <;> simp [hz, ENNReal.zero_rpow_of_pos hk]
  rw [setAverage_congr_fun measurableSet_ball
    (ae_of_all _ fun z hz => by rw [indicator_of_mem (hs hz)]), hind] at h1
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  gcongr

end TauCeti
