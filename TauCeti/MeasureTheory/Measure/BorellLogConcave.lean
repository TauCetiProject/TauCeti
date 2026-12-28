/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.Measure.LogConcave
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Measure.Ball.Semicontinuity

/-!
# Borell's characterization of log-concave measures

A measure `μ` on a real vector space is *log-concave in Borell's sense*
(`MeasureTheory.Measure.IsBorellLogConcave`) if
`μ A ^ (1 - θ) * μ B ^ θ ≤ μ ((1 - θ) • A + θ • B)` for all nonempty compact sets `A`, `B` and
all `θ ∈ [0, 1]`. The sets are nonempty because `0 • ∅ + B = ∅`.

A measure with a log-concave density with respect to a Haar measure is log-concave in Borell's
sense, by the Prékopa–Leindler inequality. Borell's theorem is the converse: on a
finite-dimensional real normed space, a locally finite measure which is log-concave in Borell's
sense and is not carried by a proper affine subspace has a log-concave density with respect to
every Haar measure. Together with the forward direction, this characterizes the absolutely
continuous log-concave measures by the Brunn–Minkowski type inequality alone, and this
characterization passes to weak limits: an absolutely continuous weak limit of probability
measures with log-concave densities has a log-concave density.

## The proof of the converse

Write `S x r = μ (closedBall x r) / ρ (closedBall x r)` for the ratio of `μ` to a Haar measure
`ρ` on the closed ball of radius `r` about `x`. Since
`(1 - θ) • closedBall x r + θ • closedBall y r` is the closed ball of radius `r` about
`(1 - θ) • x + θ • y`, and all these balls have the same Haar measure, Borell's inequality reads
`S x r ^ (1 - θ) * S y r ^ θ ≤ S ((1 - θ) • x + θ • y) r`.

*Absolute continuity.* Let `N` be the set of points where `S x r → ∞` as `r → 0⁺`.
By the Besicovitch differentiation theorem, `S x r` tends to the finite Radon–Nikodym derivative
`ρ`-almost everywhere, so `ρ N = 0`, and `μ`-almost every point of a `ρ`-null set lies in `N`.
If `x ∈ N` and `S y r` is eventually bounded below by a positive constant, which holds for
`μ`-almost every `y`, then the midpoint of `x` and `y` lies in `N`. So if `N` were nonempty, the
image of a `μ`-conull set under a homothety of ratio `1 / 2` would be `ρ`-null, `μ` would be
carried by `N`, and `N`, a convex `ρ`-null set, would lie in a proper affine subspace. Hence
`N = ∅` and `μ ≪ ρ`.

*The density.* The function `x ↦ liminf_k S x (1 / (k + 1))` is measurable, since the measure of
a closed ball is upper semicontinuous in its centre, and log-concave, since lower limits preserve
the inequality above. By the differentiation theorem it agrees `ρ`-almost everywhere with the
Radon–Nikodym derivative of `μ`, so it is a density of `μ`.

## Main definitions

* `MeasureTheory.Measure.IsBorellLogConcave μ`: the measure `μ` is log-concave in Borell's sense.

## Main results

* `IsCompact.smul_cthickening_add_smul_cthickening_subset`: a weighted Minkowski combination of
  closed thickenings of compact sets lies in the closed thickening of the combination.
* `MeasureTheory.Measure.HasLogConcaveDensity.isBorellLogConcave`: a measure with a log-concave
  Haar density is log-concave in Borell's sense.
* `Convex.isBorellLogConcave_smul_restrict`: in particular, so is the uniform measure of a convex
  body, while `MeasureTheory.Measure.not_isBorellLogConcave_smul_restrict_Icc_union_Icc` shows
  that the uniform measure of `[0, 1] ∪ [2, 3]` is not.
* `MeasureTheory.Measure.IsBorellLogConcave.absolutelyContinuous`: a locally finite measure which
  is log-concave in Borell's sense and not carried by a proper affine subspace is absolutely
  continuous with respect to every Haar measure.
* `MeasureTheory.Measure.IsBorellLogConcave.hasLogConcaveDensity`: **Borell's theorem**, such a
  measure has a log-concave density with respect to every Haar measure.
* `MeasureTheory.Measure.hasLogConcaveDensity_iff_isBorellLogConcave`: a locally finite measure
  absolutely continuous with respect to a Haar measure has a log-concave density if and only if it
  is log-concave in Borell's sense.
* `MeasureTheory.ProbabilityMeasure.isBorellLogConcave_of_tendsto`: a weak limit of probability
  measures that are log-concave in Borell's sense is log-concave in Borell's sense.
* `MeasureTheory.ProbabilityMeasure.hasLogConcaveDensity_of_tendsto`: an absolutely continuous
  weak limit of probability measures with log-concave Haar densities has a log-concave Haar
  density.

## References

* C. Borell, *Convex set functions in d-space*, Period. Math. Hungar. **6** (1975), 111–136.
* S. Brazitikos, A. Giannopoulos, P. Valettas and B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*, Mathematical Surveys and Monographs **196**, AMS, 2014, Chapter 2.

The statements follow Borell and Brazitikos et al.; the proof of the converse given here, by the
differentiation of measures, differs from Borell's.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal Pointwise

/-- A weighted Minkowski combination of closed thickenings of compact sets lies in the closed
thickening of the combination. -/
theorem IsCompact.smul_cthickening_add_smul_cthickening_subset {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {A B : Set E} (hA : IsCompact A)
    (hB : IsCompact B) {δ : ℝ} (hδ : 0 ≤ δ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (1 - θ) • cthickening δ A + θ • cthickening δ B ⊆ cthickening δ ((1 - θ) • A + θ • B) := by
  rw [hA.cthickening_eq_biUnion_closedBall hδ, hB.cthickening_eq_biUnion_closedBall hδ]
  rintro _ ⟨_, ⟨a', ha', rfl⟩, _, ⟨b', hb', rfl⟩, rfl⟩
  obtain ⟨a, ha, ha'⟩ := mem_iUnion₂.1 ha'
  obtain ⟨b, hb, hb'⟩ := mem_iUnion₂.1 hb'
  refine mem_cthickening_of_dist_le _ ((1 - θ) • a + θ • b) δ _
    (add_mem_add (smul_mem_smul_set ha) (smul_mem_smul_set hb)) ?_
  rw [mem_closedBall, dist_eq_norm] at ha' hb'
  have h := convex_closedBall (0 : E) δ (mem_closedBall_zero_iff.2 ha')
    (mem_closedBall_zero_iff.2 hb') (sub_nonneg.2 hθ₁) hθ₀ (sub_add_cancel 1 θ)
  rw [mem_closedBall_zero_iff] at h
  rw [dist_eq_norm]
  convert h using 2
  module

namespace MeasureTheory.Measure

section Defs

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
  {μ : Measure E}

/-- A measure `μ` is **log-concave in Borell's sense** if
`μ A ^ (1 - θ) * μ B ^ θ ≤ μ ((1 - θ) • A + θ • B)` for all nonempty compact sets `A` and `B`
and all `θ ∈ [0, 1]`. -/
def IsBorellLogConcave (μ : Measure E) : Prop :=
  ∀ ⦃A B : Set E⦄, IsCompact A → IsCompact B → A.Nonempty → B.Nonempty → ∀ ⦃θ : ℝ⦄, 0 ≤ θ →
    θ ≤ 1 → μ A ^ (1 - θ) * μ B ^ θ ≤ μ ((1 - θ) • A + θ • B)

/-- Log-concavity in Borell's sense unfolded into its inequality for compact sets. -/
theorem isBorellLogConcave_iff :
    μ.IsBorellLogConcave ↔ ∀ ⦃A B : Set E⦄, IsCompact A → IsCompact B → A.Nonempty →
      B.Nonempty → ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 →
        μ A ^ (1 - θ) * μ B ^ θ ≤ μ ((1 - θ) • A + θ • B) :=
  Iff.rfl

/-- Borell's inequality for a measure log-concave in Borell's sense. -/
theorem IsBorellLogConcave.measure_rpow_mul_measure_rpow_le (hμ : μ.IsBorellLogConcave)
    {A B : Set E} (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    μ A ^ (1 - θ) * μ B ^ θ ≤ μ ((1 - θ) • A + θ • B) :=
  hμ hA hB hAne hBne hθ₀ hθ₁

/-- A measure with the Prékopa–Leindler property at every weight in `[0, 1]` is log-concave in
Borell's sense. -/
theorem isBorellLogConcave_of_forall_hasPrekopaLeindler [T2Space E] [OpensMeasurableSpace E]
    (h : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) : μ.IsBorellLogConcave :=
  fun _ _ hA hB hAne hBne _ hθ₀ hθ₁ ↦ (h hθ₀ hθ₁).measure_rpow_mul_measure_rpow_le hθ₀ hθ₁
    hA.measurableSet.nullMeasurableSet hB.measurableSet.nullMeasurableSet hAne hBne

end Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- **A measure with a log-concave Haar density is log-concave in Borell's sense**, by the
Prékopa–Leindler inequality. -/
theorem HasLogConcaveDensity.isBorellLogConcave {ρ : Measure E} [ρ.IsAddHaarMeasure]
    (hμ : μ.HasLogConcaveDensity ρ) : μ.IsBorellLogConcave :=
  isBorellLogConcave_of_forall_hasPrekopaLeindler fun _ hθ₀ hθ₁ ↦
    hμ.hasPrekopaLeindler hθ₀ hθ₁ (hasPrekopaLeindler_of_isAddHaarMeasure ρ hθ₀ hθ₁)

omit [BorelSpace E] in
/-- Borell's inequality for closed balls of the same radius. -/
theorem IsBorellLogConcave.measure_closedBall_rpow_mul_le (hμ : μ.IsBorellLogConcave) {r : ℝ}
    (hr : 0 ≤ r) (x y : E) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    μ (closedBall x r) ^ (1 - θ) * μ (closedBall y r) ^ θ ≤
      μ (closedBall ((1 - θ) • x + θ • y) r) := by
  refine (hμ (isCompact_closedBall x r) (isCompact_closedBall y r) (nonempty_closedBall.2 hr)
    (nonempty_closedBall.2 hr) hθ₀ hθ₁).trans (measure_mono ?_)
  simpa only [← cthickening_singleton _ hr, smul_set_singleton, singleton_add_singleton] using
    isCompact_singleton.smul_cthickening_add_smul_cthickening_subset isCompact_singleton hr hθ₀ hθ₁

/-- The restriction of a Haar measure to a measurable convex set, scaled by any constant, is
log-concave in Borell's sense. This includes the uniform measure of a convex body. -/
theorem _root_.Convex.isBorellLogConcave_smul_restrict {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {s : Set E} (hs : Convex ℝ s) (hsm : MeasurableSet s) (c : ℝ≥0∞) :
    (c • ρ.restrict s).IsBorellLogConcave :=
  isBorellLogConcave_of_forall_hasPrekopaLeindler fun _ hθ₀ hθ₁ ↦
    ((hasPrekopaLeindler_of_isAddHaarMeasure ρ hθ₀ hθ₁).restrict hθ₀ hθ₁ hsm hs).smul hθ₀ hθ₁ c

section Converse

variable {ρ : Measure E} [ρ.IsAddHaarMeasure]

/-- Borell's inequality for the ratio of `μ` to a Haar measure on closed balls of the same
radius. -/
private theorem IsBorellLogConcave.ratio_rpow_mul_le (hμ : μ.IsBorellLogConcave) {r : ℝ}
    (hr : 0 ≤ r) (x y : E) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (μ (closedBall x r) / ρ (closedBall x r)) ^ (1 - θ) *
        (μ (closedBall y r) / ρ (closedBall y r)) ^ θ ≤
      μ (closedBall ((1 - θ) • x + θ • y) r) / ρ (closedBall ((1 - θ) • x + θ • y) r) := by
  simp only [addHaar_closedBall_center ρ _ r, div_eq_mul_inv]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.2 hθ₁), ENNReal.mul_rpow_of_nonneg _ _ hθ₀,
    mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hθ₁) hθ₀, sub_add_cancel,
    ENNReal.rpow_one]
  gcongr
  exact hμ.measure_closedBall_rpow_mul_le hr x y hθ₀ hθ₁

/-- If the ratio of `μ` to a Haar measure on small balls about `x` tends to infinity, and on
small balls about `y` it is eventually at least `c ≠ 0`, then it tends to infinity about every
point `(1 - θ) • x + θ • y` with `0 ≤ θ < 1`. -/
private theorem IsBorellLogConcave.tendsto_ratio_top_of_eventually_le (hμ : μ.IsBorellLogConcave)
    {x y : E}
    (hx : Tendsto (fun r ↦ μ (closedBall x r) / ρ (closedBall x r)) (𝓝[>] 0) (𝓝 ∞))
    {c : ℝ≥0∞} (hc : c ≠ 0) (hy : ∀ᶠ r in 𝓝[>] 0, c ≤ μ (closedBall y r) / ρ (closedBall y r))
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    Tendsto (fun r ↦ μ (closedBall ((1 - θ) • x + θ • y) r) /
      ρ (closedBall ((1 - θ) • x + θ • y) r)) (𝓝[>] 0) (𝓝 ∞) := by
  have hpow := ((ENNReal.continuous_rpow_const (y := 1 - θ)).tendsto ∞).comp hx
  simp only [Function.comp_def, ENNReal.top_rpow_of_pos (sub_pos.2 hθ₁)] at hpow
  have hcθ : c ^ θ ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hc, not_lt.2 hθ₀]
  have hmul := ENNReal.Tendsto.mul_const hpow (.inl ENNReal.top_ne_zero) (b := c ^ θ)
  rw [ENNReal.top_mul hcθ] at hmul
  refine tendsto_nhds_top_mono hmul ?_
  filter_upwards [hy, self_mem_nhdsWithin] with r hr hr0
  calc _ ≤ (μ (closedBall x r) / ρ (closedBall x r)) ^ (1 - θ) *
        (μ (closedBall y r) / ρ (closedBall y r)) ^ θ := by gcongr
    _ ≤ _ := hμ.ratio_rpow_mul_le (le_of_lt hr0) x y hθ₀ hθ₁.le

/-- For a measure log-concave in Borell's sense, the set of points about which the ratio of `μ`
to a Haar measure on small balls tends to infinity is convex. -/
private theorem IsBorellLogConcave.convex_setOf_tendsto_ratio_top (hμ : μ.IsBorellLogConcave) :
    Convex ℝ {x | Tendsto (fun r ↦ μ (closedBall x r) / ρ (closedBall x r)) (𝓝[>] 0) (𝓝 ∞)} := by
  intro x hx y hy a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  rcases (show b ≤ 1 by linarith).lt_or_eq with hb1 | rfl
  · exact hμ.tendsto_ratio_top_of_eventually_le hx one_ne_zero
      (hy.eventually_const_le ENNReal.one_lt_top) hb hb1
  · simpa using hy

variable [IsLocallyFiniteMeasure μ]

omit [ρ.IsAddHaarMeasure] in
/-- Almost everywhere for a locally finite measure `μ`, the ratio of `μ` to a locally finite
measure `ρ` on small balls tends to the inverse of the Radon–Nikodym derivative of `ρ` with
respect to `μ`. -/
private theorem ae_tendsto_ratio_inv_rnDeriv [IsLocallyFiniteMeasure ρ]
    (hρ : ∀ x : E, ∀ r > 0, ρ (closedBall x r) ≠ 0) :
    ∀ᵐ x ∂μ, Tendsto (fun r ↦ μ (closedBall x r) / ρ (closedBall x r)) (𝓝[>] 0)
      (𝓝 (ρ.rnDeriv μ x)⁻¹) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ρ μ] with x hx
  refine (tendsto_inv_iff.2 hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact ENNReal.inv_div (.inr measure_closedBall_lt_top.ne) (.inr (hρ x r hr))

omit [IsLocallyFiniteMeasure μ] in
/-- By the differentiation theorem, the ratio of a locally finite measure `μ` to a Haar measure
`ρ` on small balls tends to infinity only on a `ρ`-null set. -/
private theorem measure_setOf_tendsto_ratio_top_eq_zero [IsLocallyFiniteMeasure μ] :
    ρ {x | Tendsto (fun r ↦ μ (closedBall x r) / ρ (closedBall x r)) (𝓝[>] 0) (𝓝 ∞)} = 0 := by
  refine measure_mono_null ?_
    (ae_iff.1 ((Besicovitch.ae_tendsto_rnDeriv μ ρ).and (rnDeriv_lt_top μ ρ)))
  rintro x hx ⟨h, hlt⟩
  exact hlt.ne (tendsto_nhds_unique h hx)

/-- The ratio of a locally finite measure `μ` to a Haar measure `ρ` on small balls tends to
infinity at `μ`-almost every point of a `ρ`-null set. -/
private theorem measure_diff_setOf_tendsto_ratio_top_eq_zero {T : Set E} (hT : ρ T = 0) :
    μ (T \ {x | Tendsto (fun r ↦ μ (closedBall x r) / ρ (closedBall x r)) (𝓝[>] 0) (𝓝 ∞)}) =
      0 := by
  have hT' : MeasurableSet (toMeasurable ρ T) := measurableSet_toMeasurable ρ T
  have h0 : ∀ᵐ x ∂μ, x ∈ toMeasurable ρ T → ρ.rnDeriv μ x = 0 := by
    have hint : ∫⁻ x in toMeasurable ρ T, ρ.rnDeriv μ x ∂μ = 0 :=
      nonpos_iff_eq_zero.1
        ((setLIntegral_rnDeriv_le _).trans_eq (by rw [measure_toMeasurable, hT]))
    rw [lintegral_eq_zero_iff (measurable_rnDeriv ρ μ)] at hint
    exact (ae_restrict_iff' hT').1 hint
  refine measure_mono_null (sdiff_subset_sdiff_left (subset_toMeasurable ρ T))
    (measure_mono_null ?_ (ae_iff.1 (h0.and
      (ae_tendsto_ratio_inv_rnDeriv fun x r hr ↦ (measure_closedBall_pos ρ x hr).ne'))))
  rintro x ⟨hxT, hxN⟩ ⟨h1, h2⟩
  have hx : Tendsto (fun r ↦ μ (closedBall x r) / ρ (closedBall x r)) (𝓝[>] 0) (𝓝 ∞) := by
    simpa [h1 hxT] using h2
  exact hxN hx

variable (ρ) in
/-- **Absolute continuity of Borell log-concave measures.** On a finite-dimensional real normed
space, a locally finite measure which is log-concave in Borell's sense and is not carried by a
proper affine subspace is absolutely continuous with respect to every Haar measure. -/
theorem IsBorellLogConcave.absolutelyContinuous (hμ : μ.IsBorellLogConcave)
    (hP : ∀ s : AffineSubspace ℝ E, s ≠ ⊤ → μ (s : Set E)ᶜ ≠ 0) : μ ≪ ρ := by
  set N : Set E :=
    {x | Tendsto (fun r ↦ μ (closedBall x r) / ρ (closedBall x r)) (𝓝[>] 0) (𝓝 ∞)}
  have hNρ : ρ N = 0 := measure_setOf_tendsto_ratio_top_eq_zero
  -- The set `N` is empty: otherwise `μ` would be carried by `N`, hence by a proper affine
  -- subspace.
  have hNe : N = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 hne
    set D : Set E :=
      {y | ∃ c ≠ 0, ∀ᶠ r in 𝓝[>] 0, c ≤ μ (closedBall y r) / ρ (closedBall y r)}
    -- `μ`-almost every point lies in `D` ...
    have hDc : μ Dᶜ = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 ((ae_tendsto_ratio_inv_rnDeriv
        fun x r hr ↦ (measure_closedBall_pos ρ x hr).ne').and (rnDeriv_lt_top ρ μ)))
      rintro y hy ⟨h, hlt⟩
      obtain ⟨c, hc0, hc⟩ := exists_between (ENNReal.inv_pos.2 hlt.ne)
      exact hy ⟨c, hc0.ne', h.eventually_const_le hc⟩
    -- ... and the homothety of ratio `1 / 2` about `x` maps `D` into `N`, so `D` is `ρ`-null.
    have hhom : AffineMap.homothety x (1 / 2 : ℝ) '' D ⊆ N := by
      rintro _ ⟨y, ⟨c, hc, hy⟩, rfl⟩
      rw [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module]
      exact hμ.tendsto_ratio_top_of_eventually_le hx hc hy (by norm_num) (by norm_num)
    have hDρ : ρ D = 0 := by
      have h := measure_mono_null hhom hNρ
      rw [addHaar_image_homothety] at h
      exact (mul_eq_zero.1 h).resolve_left (by simp)
    have hNc : μ Nᶜ = 0 := by
      refine measure_mono_null (fun y hy ↦ ?_)
        (measure_union_null (measure_diff_setOf_tendsto_ratio_top_eq_zero hDρ) hDc)
      by_cases hyD : y ∈ D
      · exact .inl ⟨hyD, hy⟩
      · exact .inr hyD
    have hspan : affineSpan ℝ N ≠ ⊤ := by
      intro htop
      obtain ⟨z, hz⟩ := (hμ.convex_setOf_tendsto_ratio_top (ρ := ρ)
        ).interior_nonempty_iff_affineSpan_eq_top.2 htop
      exact (isOpen_interior.measure_pos ρ ⟨z, hz⟩).ne' (measure_mono_null interior_subset hNρ)
    exact hP _ hspan (measure_mono_null (compl_subset_compl.2 (subset_affineSpan ℝ N)) hNc)
  intro T hT
  have h : μ (T \ N) = 0 := measure_diff_setOf_tendsto_ratio_top_eq_zero hT
  simpa [hNe] using h

variable (ρ) in
/-- **Borell's theorem.** On a finite-dimensional real normed space, a locally finite measure
which is log-concave in Borell's sense and is not carried by a proper affine subspace has a
log-concave density with respect to every Haar measure. -/
theorem IsBorellLogConcave.hasLogConcaveDensity (hμ : μ.IsBorellLogConcave)
    (hP : ∀ s : AffineSubspace ℝ E, s ≠ ⊤ → μ (s : Set E)ᶜ ≠ 0) : μ.HasLogConcaveDensity ρ := by
  have hac := hμ.absolutelyContinuous ρ hP
  -- The density is the lower limit of the ratio of `μ` to `ρ` on balls of radius `1 / (k + 1)`.
  set g : ℕ → E → ℝ≥0∞ := fun k x ↦
    μ (closedBall x (1 / (k + 1))) / ρ (closedBall x (1 / (k + 1))) with hg
  have hr : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun k ↦ Nat.one_div_pos_of_nat⟩
  refine (hasLogConcaveDensity_iff).2 ⟨fun x ↦ liminf (fun k ↦ g k x) atTop, ?_, ?_, ?_⟩
  · refine Measurable.liminf fun k ↦ ?_
    simp only [hg, addHaar_closedBall_center ρ _ (1 / ((k : ℝ) + 1))]
    exact (upperSemicontinuous_measure_closedBall μ _).measurable.div_const _
  · rw [TauCeti.logConcave_def]
    intro x y a b ha hb hab
    obtain rfl : a = 1 - b := by linarith
    calc liminf (fun k ↦ g k x) atTop ^ (1 - b) * liminf (fun k ↦ g k y) atTop ^ b
        = liminf (fun k ↦ g k x ^ (1 - b)) atTop * liminf (fun k ↦ g k y ^ b) atTop := by
          rw [ENNReal.liminf_rpow _ ha, ENNReal.liminf_rpow _ hb]
      _ ≤ liminf (fun k ↦ g k x ^ (1 - b) * g k y ^ b) atTop := ENNReal.le_liminf_mul
      _ ≤ liminf (fun k ↦ g k ((1 - b) • x + b • y)) atTop :=
          liminf_le_liminf (.of_forall fun k ↦
            hμ.ratio_rpow_mul_le Nat.one_div_pos_of_nat.le x y hb (by linarith))
  · calc μ = ρ.withDensity (μ.rnDeriv ρ) := (withDensity_rnDeriv_eq μ ρ hac).symm
      _ = _ := withDensity_congr_ae <| by
          filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ ρ] with x hx
          exact ((hx.comp hr).liminf_eq).symm

/-- **Borell's characterization.** A locally finite measure on a finite-dimensional real normed
space that is absolutely continuous with respect to a Haar measure `ρ` has a log-concave density
with respect to `ρ` if and only if it is log-concave in Borell's sense. -/
theorem hasLogConcaveDensity_iff_isBorellLogConcave (hac : μ ≪ ρ) :
    μ.HasLogConcaveDensity ρ ↔ μ.IsBorellLogConcave := by
  refine ⟨HasLogConcaveDensity.isBorellLogConcave, fun hμ ↦ ?_⟩
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simpa using
      HasLogConcaveDensity.of_withDensity (ρ := ρ) measurable_const (TauCeti.logConcave_const 0)
  refine hμ.hasLogConcaveDensity ρ (fun s hs h ↦ hμ0 ?_)
  rw [← measure_univ_eq_zero, ← union_compl_self (s : Set E)]
  exact measure_union_null (hac (addHaar_affineSubspace ρ s hs)) h

end Converse

/-- A nonzero multiple of Lebesgue measure on `[0, 1] ∪ [2, 3]`, in particular its uniform
probability measure, is not log-concave in Borell's sense: for `A = [0, 1 / 2]` and
`B = [5 / 2, 3]`, the midpoint combination `(A + B) / 2 = [5 / 4, 7 / 4]` misses the support. -/
theorem not_isBorellLogConcave_smul_restrict_Icc_union_Icc {c : ℝ≥0∞} (hc : c ≠ 0) :
    ¬ (c • volume.restrict (Icc (0 : ℝ) 1 ∪ Icc 2 3)).IsBorellLogConcave := by
  intro h
  have hS : MeasurableSet (Icc (0 : ℝ) 1 ∪ Icc 2 3) := measurableSet_Icc.union measurableSet_Icc
  have key := h (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)) (isCompact_Icc (a := (5 / 2 : ℝ))
    (b := 3)) (nonempty_Icc.2 (by norm_num)) (nonempty_Icc.2 (by norm_num))
    (θ := 1 / 2) (by norm_num) (by norm_num)
  have hA : Icc (0 : ℝ) (1 / 2) ∩ (Icc 0 1 ∪ Icc 2 3) = Icc 0 (1 / 2) :=
    inter_eq_left.2 (subset_union_of_subset_left (Icc_subset_Icc le_rfl (by norm_num)) _)
  have hB : Icc (5 / 2 : ℝ) 3 ∩ (Icc 0 1 ∪ Icc 2 3) = Icc (5 / 2) 3 :=
    inter_eq_left.2 (subset_union_of_subset_right (Icc_subset_Icc (by norm_num) le_rfl) _)
  have hmid : ((1 - 1 / 2 : ℝ) • Icc (0 : ℝ) (1 / 2) + (1 / 2 : ℝ) • Icc (5 / 2) 3) ∩
      (Icc 0 1 ∪ Icc 2 3) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨_, ⟨a, ⟨ha₀, ha₁⟩, rfl⟩, _, ⟨b, ⟨hb₀, hb₁⟩, rfl⟩, rfl⟩, hS'⟩
    simp only [smul_eq_mul, mem_union, mem_Icc] at hS'
    rcases hS' with ⟨-, h1⟩ | ⟨h2, -⟩ <;> linarith
  simp only [smul_apply, restrict_apply' hS, hA, hB, hmid, Real.volume_Icc, measure_empty,
    smul_eq_mul, mul_zero] at key
  have h3 : (3 : ℝ) - 5 / 2 = 1 / 2 - 0 := by norm_num
  rw [h3, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)] at key
  norm_num at key
  exact hc key

end MeasureTheory.Measure

namespace MeasureTheory.ProbabilityMeasure

open Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Borell's inequality for the open thickenings of two compact sets, bounded by the closed
thickening of their combination. -/
private theorem _root_.MeasureTheory.Measure.IsBorellLogConcave.measure_thickening_rpow_mul_le
    {ν : Measure E} (hν : ν.IsBorellLogConcave) {A B : Set E} (hA : IsCompact A)
    (hB : IsCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ν (thickening δ A) ^ (1 - θ) * ν (thickening δ B) ^ θ ≤
      ν (cthickening δ ((1 - θ) • A + θ • B)) :=
  calc ν (thickening δ A) ^ (1 - θ) * ν (thickening δ B) ^ θ
      ≤ ν (cthickening δ A) ^ (1 - θ) * ν (cthickening δ B) ^ θ := by
        gcongr <;> exact thickening_subset_cthickening _ _
    _ ≤ ν ((1 - θ) • cthickening δ A + θ • cthickening δ B) :=
        hν hA.cthickening hB.cthickening (hAne.mono (self_subset_cthickening A))
          (hBne.mono (self_subset_cthickening B)) hθ₀ hθ₁
    _ ≤ ν (cthickening δ ((1 - θ) • A + θ • B)) :=
        measure_mono (hA.smul_cthickening_add_smul_cthickening_subset hB hδ hθ₀ hθ₁)

/-- **Log-concavity in Borell's sense passes to weak limits.** A weak limit of probability
measures that are eventually log-concave in Borell's sense is log-concave in Borell's sense. -/
theorem isBorellLogConcave_of_tendsto {ι : Type*} {L : Filter ι} [L.NeBot]
    {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E} (hlim : Tendsto μs L (𝓝 μ))
    (hμs : ∀ᶠ i in L, (μs i : Measure E).IsBorellLogConcave) :
    (μ : Measure E).IsBorellLogConcave := by
  intro A B hA hB hAne hBne θ hθ₀ hθ₁
  set C := (1 - θ) • A + θ • B
  have hC : IsCompact C :=
    (hA.image (continuous_const_smul _)).add (hB.image (continuous_const_smul _))
  -- Bound the measure of every closed thickening of `C`, then let the thickening shrink to `C`.
  have key : ∀ δ > 0, (μ : Measure E) A ^ (1 - θ) * (μ : Measure E) B ^ θ ≤
      (μ : Measure E) (cthickening δ C) := by
    intro δ hδ
    calc (μ : Measure E) A ^ (1 - θ) * (μ : Measure E) B ^ θ
        ≤ (μ : Measure E) (thickening δ A) ^ (1 - θ) *
            (μ : Measure E) (thickening δ B) ^ θ := by
          gcongr
          · exact self_subset_thickening hδ A
          · exact self_subset_thickening hδ B
      _ ≤ liminf (fun i ↦ (μs i : Measure E) (thickening δ A)) L ^ (1 - θ) *
            liminf (fun i ↦ (μs i : Measure E) (thickening δ B)) L ^ θ := by
          gcongr
          · exact le_liminf_measure_open_of_tendsto hlim isOpen_thickening
          · exact le_liminf_measure_open_of_tendsto hlim isOpen_thickening
      _ ≤ liminf (fun i ↦ (μs i : Measure E) (thickening δ A) ^ (1 - θ) *
            (μs i : Measure E) (thickening δ B) ^ θ) L := by
          rw [ENNReal.liminf_rpow _ (sub_nonneg.2 hθ₁), ENNReal.liminf_rpow _ hθ₀]
          exact ENNReal.le_liminf_mul
      _ ≤ liminf (fun i ↦ (μs i : Measure E) (cthickening δ C)) L :=
          liminf_le_liminf (hμs.mono fun i hi ↦
            hi.measure_thickening_rpow_mul_le hA hB hAne hBne hδ.le hθ₀ hθ₁)
      _ ≤ limsup (fun i ↦ (μs i : Measure E) (cthickening δ C)) L := liminf_le_limsup
      _ ≤ (μ : Measure E) (cthickening δ C) :=
          limsup_measure_closed_le_of_tendsto hlim isClosed_cthickening
  exact ge_of_tendsto ((tendsto_measure_cthickening_of_isCompact hC).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Ioi 0) fun δ hδ ↦ key δ hδ)

/-- **Absolutely continuous weak limits of log-concave probability measures are log-concave.**
If probability measures with log-concave densities with respect to a Haar measure `ρ` converge
weakly to a probability measure `μ ≪ ρ`, then `μ` has a log-concave density with respect to
`ρ`. -/
theorem hasLogConcaveDensity_of_tendsto {ρ : Measure E} [ρ.IsAddHaarMeasure] {ι : Type*}
    {L : Filter ι} [L.NeBot] {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hlim : Tendsto μs L (𝓝 μ)) (hμs : ∀ᶠ i in L, (μs i : Measure E).HasLogConcaveDensity ρ)
    (hac : (μ : Measure E) ≪ ρ) : (μ : Measure E).HasLogConcaveDensity ρ :=
  (hasLogConcaveDensity_iff_isBorellLogConcave hac).2 <|
    isBorellLogConcave_of_tendsto hlim (hμs.mono fun _ hi ↦ hi.isBorellLogConcave)

end MeasureTheory.ProbabilityMeasure
