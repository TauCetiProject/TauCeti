/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
import Mathlib.Analysis.Calculus.Monotone
import TauCeti.Analysis.BoundedVariation.CutByBall.Basic
import TauCeti.Analysis.BoundedVariation.DensityEstimates
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.BoundedVariation.OneDimensional.LocalClassification
import TauCeti.Analysis.BoundedVariation.OneDimensional.Perimeter
import TauCeti.Analysis.BoundedVariation.OneDimensional.ReducedBoundary
import TauCeti.Analysis.BoundedVariation.RelativeIsoperimetric
import TauCeti.Analysis.BoundedVariation.Sobolev.Basic
import TauCeti.Analysis.Calculus.PowerGrowth
import TauCeti.Basic.Real.ConjExponents
import TauCeti.LinearAlgebra.Dimension.FinrankOne
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The lower density estimates at the reduced and essential boundaries

Let `E` be a finite-dimensional real inner product space of dimension `n ≥ 2` with an additive Haar
measure `μ`, let `Ω` be an open subset of `E` and let `x` be a point of the reduced boundary `∂*s`
of a set `s` in `Ω` (`TauCeti.reducedBoundary`). This file proves the **lower density estimates**:
for every `t > 1` and every small `r > 0`,

`r ^ n ≤ K ^ n μ(s ∩ ball x r)`,    `r ^ n ≤ K ^ n μ(ball x r \ s)`,

(`TauCeti.eventually_ofReal_pow_le_mul_measure_inter_ball`,
`TauCeti.eventually_ofReal_pow_le_mul_measure_ball_sdiff`) and

`r ^ (n - 1) ≤ K ^ (n - 1) C' P(s; ball x r)`

(`TauCeti.eventually_ofReal_pow_le_mul_perimeter_ball`), where `K = (1 + t) n C`, `C` is the
constant `MeasureTheory.eLpNormLESNormFDerivOneConst μ p` of the Gagliardo–Nirenberg–Sobolev
inequality with `p = n / (n - 1)`, and `C' = 2 ^ (n + 1) μ(ball 0 1) ^ (-1/n)` is the constant of
the relative isoperimetric inequality `TauCeti.min_measure_inter_measure_sdiff_rpow_le_perimeter`.
The constants depend only on `n`, `μ` and `t`. Together with the upper density estimate
`TauCeti.eventually_perimeter_ball_le`, they say that near a point of the reduced boundary both
`s` and its complement fill a definite proportion of every small ball, and the perimeter measure of
the ball is comparable to `r ^ (n - 1)`. These are the estimates behind the compactness of the
blow-ups of `s` at points of `∂*s` in De Giorgi's structure theorem and the inclusion of `∂*s`
in the essential boundary (`TauCeti.reducedBoundary_subset_essentialBoundary`).

In dimension one, writing `μ = c • volume`, the perimeter bound takes the sharp form
`c ≤ |Dχ_s| (closedBall x r)` for every small `r > 0`
(`TauCeti.eventually_addHaarScalarFactor_le_variationMeasure_closedBall_of_finrank_eq_one`); for
Lebesgue measure, `c = 1`. Every small ball around `x` meets both `s` and its complement in
positive measure, and an open interval charged by a set and by its complement has Lebesgue
perimeter at least one (`TauCeti.Real.one_le_perimeter_of_ordConnected`).

At a point `x` of the essential boundary `∂ᵉs`, the proportion of `s` in `closedBall x r` tends
neither to `0` nor to `1` as `r → 0⁺`, so both `s` and its complement fill a positive proportion
of arbitrarily small balls around `x`
(`TauCeti.exists_pos_frequently_ofReal_mul_measure_closedBall_le`).
Combined with the normalized relative isoperimetric inequality in dimension `n ≥ 2` and local
constancy in dimension `1`, this gives `c r ^ (n - 1) ≤ P(s; ball x r)` for some `c > 0` and
arbitrarily small `r > 0` (`TauCeti.exists_pos_frequently_ofReal_mul_pow_le_perimeter_ball`),
hence a criterion excluding points with `P(s; ball x r) / r ^ (n - 1) → 0` from `∂ᵉs`
(`TauCeti.notMem_essentialBoundary_of_tendsto_perimeter_ball_div`) and positive upper
`(n - 1)`-dimensional density of `|Dχ_s|` on `∂ᵉs ∩ Ω`
(`TauCeti.exists_pos_frequently_ofReal_mul_pow_le_variationMeasure_closedBall`).

Write `m(ρ) = μ(s ∩ ball x ρ)`. Cutting `s` by the ball of radius `ρ` adds at most `m'(ρ)` to its
perimeter (`TauCeti.ae_perimeter_inter_ball_le`), and at the reduced boundary
`P(s; ball x ρ) ≤ t m'(ρ)` for small `ρ`
(`TauCeti.eventually_variationMeasure_closedBall_le_mul_enorm_setIntegral`,
`TauCeti.enorm_setIntegral_polarDensity_closedBall_le_of_hasDerivWithinAt`). The nonsharp
isoperimetric inequality `TauCeti.measure_rpow_le_perimeter` applied to `s ∩ ball x ρ` then gives
the differential inequality `m(ρ) ^ (1 - 1/n) ≤ (1 + t) C m'(ρ)` for almost every small `ρ`, which
integrates to `r ≤ K m(r) ^ (1/n)` (`TauCeti.mul_le_mul_rpow_of_rpow_one_sub_le_mul_deriv`). The
complement has the same reduced boundary, and the relative isoperimetric inequality turns the two
volume bounds into the perimeter bound.

Neither finite perimeter, finite measure nor measurability of `s` in the whole space is assumed: a
point of the reduced boundary already forces `s` to have locally finite perimeter in `Ω`, and the
essential-boundary perimeter lower bound needs only null-measurability near `x`.

## References

* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Theorem 16.2.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  §5.7.2, Lemma 5.8.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace Set Filter Metric Module
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {s : Set E} {x : E} {p : ℝ≥0}

/-- **The differential inequality at the reduced boundary.** For a null-measurable `s`, a point
`x` of its reduced boundary in `Ω` and `t > 1`, the function `m(ρ) = μ(s ∩ ball x ρ)` satisfies
`m(ρ) ^ (1 - 1/n) ≤ (1 + t) C m'(ρ)` at almost every small radius `ρ`. -/
private theorem exists_ae_measureReal_inter_ball_rpow_le
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) (hs : NullMeasurableSet s μ)
    (hx : x ∈ reducedBoundary μ Ω s) {t : ℝ≥0} (ht : 1 < t) :
    ∃ ε > 0, ∀ᵐ ρ, ρ ∈ Ioo 0 ε → μ.real (s ∩ ball x ρ) ^ (1 - (finrank ℝ E : ℝ)⁻¹) ≤
      ((1 + t) * eLpNormLESNormFDerivOneConst μ p : ℝ≥0) *
        deriv (fun ρ => μ.real (s ∩ ball x ρ)) ρ := by
  obtain ⟨hu, hfin⟩ := locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hx
  obtain ⟨ε₁, hε₁, hε₁Ω⟩ :=
    nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds (reducedBoundary_subset hx))
  obtain ⟨ε₂, hε₂, hε₂t⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_variationMeasure_closedBall_le_mul_enorm_setIntegral hx ht)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  set m := fun ρ => μ.real (s ∩ ball x ρ)
  set C := eLpNormLESNormFDerivOneConst μ p
  have hexp : 1 - (finrank ℝ E : ℝ)⁻¹ = (p : ℝ)⁻¹ := by simpa using hp.coe.one_sub_inv
  filter_upwards [ae_perimeter_inter_ball_le hs x,
    (monotone_measureReal_inter_ball μ s x).ae_differentiableAt] with ρ hcut hdiff hρ
  have hρΩ : closedBall x ρ ⊆ Ω :=
    (closedBall_subset_closedBall (hρ.2.le.trans (min_le_left _ _))).trans hε₁Ω
  have hD : 0 ≤ deriv m ρ := (monotone_measureReal_inter_ball μ s x).deriv_nonneg
  -- At the reduced boundary, `P(s; ball x ρ) ≤ |Dχ_s| (closedBall x ρ) ≤ t m'(ρ)`.
  have hP : perimeter μ ⟨ball x ρ, isOpen_ball⟩ s ≤ t * ENNReal.ofReal (deriv m ρ) := by
    refine (perimeter_ball_le_variationMeasure_closedBall hu hfin
      (ball_subset_closedBall.trans hρΩ)).trans
      ((hε₂t ⟨hρ.1, hρ.2.trans_le (min_le_right _ _)⟩).trans ?_)
    gcongr
    exact enorm_setIntegral_polarDensity_closedBall_le_of_hasDerivWithinAt hs hρΩ
      hdiff.hasDerivAt.hasDerivWithinAt
  have hfin' : μ (s ∩ ball x ρ) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  -- The isoperimetric inequality for `s ∩ ball x ρ`, and cutting `s` by the ball.
  have key : μ (s ∩ ball x ρ) ^ (p : ℝ)⁻¹ ≤ ENNReal.ofReal (((1 + t) * C : ℝ≥0) * deriv m ρ) := by
    calc μ (s ∩ ball x ρ) ^ (p : ℝ)⁻¹ ≤ C * perimeter μ ⊤ (s ∩ ball x ρ) :=
          measure_rpow_le_perimeter (hs.inter measurableSet_ball.nullMeasurableSet) hfin' hp
      _ ≤ C * (t * ENNReal.ofReal (deriv m ρ) + ENNReal.ofReal (deriv m ρ)) := by
          gcongr
          exact hcut.trans (add_le_add_left hP _)
      _ = ENNReal.ofReal (((1 + t) * C : ℝ≥0) * deriv m ρ) := by
          rw [ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
          push_cast
          ring
  rw [← ofReal_measureReal hfin', ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  rwa [hexp]

/-- The lower volume density estimate at the reduced boundary, for a null-measurable set, in the
form `r ≤ K m(r) ^ (1/n)`. -/
private theorem eventually_ofReal_le_mul_measure_inter_ball_rpow_of_nullMeasurableSet
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) (hs : NullMeasurableSet s μ)
    (hx : x ∈ reducedBoundary μ Ω s) {t : ℝ≥0} (ht : 1 < t) :
    ∀ᶠ r in 𝓝[>] 0, ENNReal.ofReal r ≤
      ((1 + t) * finrank ℝ E * eLpNormLESNormFDerivOneConst μ p : ℝ≥0) *
        μ (s ∩ ball x r) ^ (finrank ℝ E : ℝ)⁻¹ := by
  obtain ⟨ε, hε, h⟩ := exists_ae_measureReal_inter_ball_rpow_le hp hs hx ht
  have hn : (0 : ℝ) < finrank ℝ E := by
    exact_mod_cast zero_lt_two.trans_le hp.two_le_of_natCast
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hfin : μ (s ∩ ball x r) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  -- Integrate the differential inequality on `(0, r)`.
  have hode := mul_le_mul_rpow_of_rpow_one_sub_le_mul_deriv hr.1.le
    ((monotone_measureReal_inter_ball μ s x).monotoneOn _) measureReal_nonneg
    (fun ρ hρ => ENNReal.toReal_pos (measure_inter_ball_pos hx hρ.1).ne'
      (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne))
    NNReal.zero_le_coe
    (h.mono fun ρ hρ hρr => hρ ⟨hρr.1, hρr.2.trans hr.2⟩)
  rw [← ofReal_measureReal hfin, ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul NNReal.zero_le_coe]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_le_iff₀ hn] at hode
  refine hode.trans_eq ?_
  push_cast
  ring

/-- The lower volume density estimate at the reduced boundary in the form `r ≤ K m(r) ^ (1/n)`. -/
private theorem eventually_ofReal_le_mul_measure_inter_ball_rpow
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) (hx : x ∈ reducedBoundary μ Ω s) {t : ℝ≥0}
    (ht : 1 < t) :
    ∀ᶠ r in 𝓝[>] 0, ENNReal.ofReal r ≤
      ((1 + t) * finrank ℝ E * eLpNormLESNormFDerivOneConst μ p : ℝ≥0) *
        μ (s ∩ ball x r) ^ (finrank ℝ E : ℝ)⁻¹ := by
  -- Replace `s` by the null-measurable set `s ∩ Ω`, which agrees with `s` in small balls.
  have hx' : x ∈ reducedBoundary μ Ω (s ∩ Ω) := by rwa [reducedBoundary_inter_opens]
  obtain ⟨ε, hε, hεΩ⟩ := Metric.mem_nhds_iff.1 (Ω.isOpen.mem_nhds (reducedBoundary_subset hx))
  filter_upwards [eventually_ofReal_le_mul_measure_inter_ball_rpow_of_nullMeasurableSet hp
    (nullMeasurableSet_inter_of_mem_reducedBoundary hx) hx' ht, Ioo_mem_nhdsGT hε] with r h hr
  rwa [inter_assoc, inter_eq_right.2 ((ball_subset_ball hr.2.le).trans hεΩ)] at h

/-- **The lower volume density estimate at the reduced boundary.** Let `E` have dimension `n ≥ 2`
and let `p = n / (n - 1)`. At a point `x` of the reduced boundary of `s` in `Ω`, for every `t > 1`
and every small `r > 0`,

`r ^ n ≤ ((1 + t) n C) ^ n μ(s ∩ ball x r)`,

where `C` is the constant `MeasureTheory.eLpNormLESNormFDerivOneConst μ p` of the
Gagliardo–Nirenberg–Sobolev inequality. -/
theorem eventually_ofReal_pow_le_mul_measure_inter_ball
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) (hx : x ∈ reducedBoundary μ Ω s) {t : ℝ≥0}
    (ht : 1 < t) :
    ∀ᶠ r in 𝓝[>] 0, ENNReal.ofReal (r ^ finrank ℝ E) ≤
      ((1 + t) * finrank ℝ E * eLpNormLESNormFDerivOneConst μ p : ℝ≥0) ^ finrank ℝ E *
        μ (s ∩ ball x r) := by
  have hn : finrank ℝ E ≠ 0 := (zero_lt_two.trans_le hp.two_le_of_natCast).ne'
  filter_upwards [eventually_ofReal_le_mul_measure_inter_ball_rpow hp hx ht,
    self_mem_nhdsWithin] with r h (hr : 0 < r)
  rw [ENNReal.ofReal_pow hr.le]
  refine (pow_le_pow_left₀ zero_le h _).trans_eq ?_
  rw [mul_pow, ENNReal.rpow_inv_natCast_pow hn]

/-- **The lower volume density estimate for the complement.** Let `E` have dimension `n ≥ 2` and
let `p = n / (n - 1)`. At a point `x` of the reduced boundary of `s` in `Ω`, for every `t > 1` and
every small `r > 0`,

`r ^ n ≤ ((1 + t) n C) ^ n μ(ball x r \ s)`,

where `C` is the constant `MeasureTheory.eLpNormLESNormFDerivOneConst μ p` of the
Gagliardo–Nirenberg–Sobolev inequality. -/
theorem eventually_ofReal_pow_le_mul_measure_ball_sdiff
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) (hx : x ∈ reducedBoundary μ Ω s) {t : ℝ≥0}
    (ht : 1 < t) :
    ∀ᶠ r in 𝓝[>] 0, ENNReal.ofReal (r ^ finrank ℝ E) ≤
      ((1 + t) * finrank ℝ E * eLpNormLESNormFDerivOneConst μ p : ℝ≥0) ^ finrank ℝ E *
        μ (ball x r \ s) := by
  simpa only [sdiff_eq_compl_inter] using
    eventually_ofReal_pow_le_mul_measure_inter_ball hp
      (by rwa [reducedBoundary_compl] : x ∈ reducedBoundary μ Ω sᶜ) ht

/-- **The lower perimeter density estimate at the reduced boundary.** Let `E` have dimension
`n ≥ 2`, let `p = n / (n - 1)` and let `ω = μ(ball 0 1)`. At a point `x` of the reduced boundary of
`s` in `Ω`, for every `t > 1` and every small `r > 0`,

`r ^ (n - 1) ≤ ((1 + t) n C) ^ (n - 1) 2 ^ (n + 1) ω ^ (-1/n) P(s; ball x r)`,

where `C` is the constant `MeasureTheory.eLpNormLESNormFDerivOneConst μ p` of the
Gagliardo–Nirenberg–Sobolev inequality. -/
theorem eventually_ofReal_pow_le_mul_perimeter_ball
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) (hx : x ∈ reducedBoundary μ Ω s) {t : ℝ≥0}
    (ht : 1 < t) :
    ∀ᶠ r in 𝓝[>] 0, ENNReal.ofReal (r ^ (finrank ℝ E - 1)) ≤
      ((1 + t) * finrank ℝ E * eLpNormLESNormFDerivOneConst μ p : ℝ≥0) ^ (finrank ℝ E - 1) *
        ENNReal.ofReal (2 ^ (finrank ℝ E + 1) / μ.real (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹) *
          perimeter μ ⟨ball x r, isOpen_ball⟩ s := by
  have hn := hp.two_le_of_natCast
  have hs := nullMeasurableSet_restrict_of_mem_reducedBoundary hx
  obtain ⟨ε, hε, hεΩ⟩ := Metric.mem_nhds_iff.1 (Ω.isOpen.mem_nhds (reducedBoundary_subset hx))
  have hxc : x ∈ reducedBoundary μ Ω sᶜ := by rwa [reducedBoundary_compl]
  filter_upwards [eventually_ofReal_le_mul_measure_inter_ball_rpow hp hx ht,
    eventually_ofReal_le_mul_measure_inter_ball_rpow hp hxc ht, Ioo_mem_nhdsGT hε]
    with r h₁ h₂ hr
  set K := ((1 + t) * finrank ℝ E * eLpNormLESNormFDerivOneConst μ p : ℝ≥0)
  rw [← sdiff_eq_compl_inter] at h₂
  -- Both `s` and its complement fill a proportion of the ball, so the smaller one does.
  have hmin : ENNReal.ofReal r ≤ K * min (μ (s ∩ ball x r)) (μ (ball x r \ s)) ^
      (finrank ℝ E : ℝ)⁻¹ := by
    rcases min_choice (μ (s ∩ ball x r)) (μ (ball x r \ s)) with h | h <;> rw [h] <;> assumption
  have hiso := min_measure_inter_measure_sdiff_rpow_le_perimeter hn
    (hs.mono (Measure.restrict_mono ((ball_subset_ball hr.2.le).trans hεΩ) le_rfl))
    (Ω := ⟨ball x r, isOpen_ball⟩) subset_rfl
  have hexp : (finrank ℝ E : ℝ)⁻¹ * ((finrank ℝ E - 1 : ℕ) : ℝ) = 1 - (finrank ℝ E : ℝ)⁻¹ := by
    rw [Nat.cast_sub (one_le_two.trans hn)]
    field_simp
    ring
  rw [ENNReal.ofReal_pow hr.1.le, mul_assoc]
  refine (pow_le_pow_left₀ zero_le hmin _).trans ?_
  rw [mul_pow, ← ENNReal.rpow_natCast (_ ^ _), ← ENNReal.rpow_mul, hexp]
  gcongr

/-- **The lower density estimate for the perimeter measure.** Let `E` have dimension `n ≥ 2`, let
`p = n / (n - 1)` and let `ω = μ(ball 0 1)`. At a point `x` of the reduced boundary of `s` in `Ω`,
for every `t > 1` and every small `r > 0`,

`r ^ (n - 1) ≤ ((1 + t) n C) ^ (n - 1) 2 ^ (n + 1) ω ^ (-1/n) |Dχ_s| (closedBall x r)`,

where `C` is the constant `MeasureTheory.eLpNormLESNormFDerivOneConst μ p` of the
Gagliardo–Nirenberg–Sobolev inequality. -/
theorem eventually_ofReal_pow_le_mul_variationMeasure_closedBall
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) (hx : x ∈ reducedBoundary μ Ω s) {t : ℝ≥0}
    (ht : 1 < t) :
    ∀ᶠ r in 𝓝[>] 0, ENNReal.ofReal (r ^ (finrank ℝ E - 1)) ≤
      ((1 + t) * finrank ℝ E * eLpNormLESNormFDerivOneConst μ p : ℝ≥0) ^ (finrank ℝ E - 1) *
        ENNReal.ofReal (2 ^ (finrank ℝ E + 1) / μ.real (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹) *
          variationMeasure μ Ω (s.indicator 1) (((↑) : Ω → E) ⁻¹' closedBall x r) := by
  filter_upwards [eventually_ofReal_pow_le_mul_perimeter_ball hp hx ht,
    eventually_perimeter_ball_le_variationMeasure_closedBall_of_mem_reducedBoundary hx]
    with r h hP
  exact h.trans (mul_le_mul_right hP _)

/-- **The lower density estimate for the perimeter measure in dimension one.** Let `E` have
dimension one, and let `c` be the factor `μ.addHaarScalarFactor volume` with `μ = c • volume`. At
a point `x` of the reduced boundary of `s` in `Ω`, every small closed ball around `x` has
perimeter measure `|Dχ_s| (closedBall x r)` at least `c`. For Lebesgue measure, `c = 1`. -/
theorem eventually_addHaarScalarFactor_le_variationMeasure_closedBall_of_finrank_eq_one
    (hn : finrank ℝ E = 1) (hx : x ∈ reducedBoundary μ Ω s) :
    ∀ᶠ r in 𝓝[>] 0, (μ.addHaarScalarFactor volume : ℝ≥0∞) ≤
      variationMeasure μ Ω (s.indicator 1) (((↑) : Ω → E) ⁻¹' closedBall x r) := by
  have hμv : μ ≪ volume := Measure.absolutelyContinuous_isAddHaarMeasure μ volume
  have hvμ : volume ≪ μ := Measure.absolutelyContinuous_isAddHaarMeasure volume μ
  obtain ⟨ε, hε, hεΩ⟩ := Metric.mem_nhds_iff.1 (Ω.isOpen.mem_nhds (reducedBoundary_subset hx))
  filter_upwards [eventually_perimeter_ball_le_variationMeasure_closedBall_of_mem_reducedBoundary
    hx, Ioo_mem_nhdsGT hε] with r hr hrε
  refine le_trans ?_ hr
  -- Scale `μ` to Lebesgue measure, then transport to the real line along a linear isometry
  -- equivalence.
  conv_rhs => rw [Measure.isAddLeftInvariant_eq_smul μ volume]
  rw [perimeter_def, totalVariationOn_smul_measure, ← perimeter_def]
  refine le_mul_of_one_le_right zero_le ?_
  let e : ℝ ≃ₗᵢ[ℝ] E :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).equiv (stdOrthonormalBasis ℝ E) (finCongr hn.symm)
  have he : MeasurePreserving e := e.measurePreserving
  rw [← e.perimeter_comap he e.symm.continuous.measurable]
  have hV : ((Opens.comap (e : C(ℝ, E)) ⟨ball x r, isOpen_ball⟩ : Opens ℝ) : Set ℝ) =
      e ⁻¹' ball x r := Opens.coe_comap _ _
  have hmeas (u : Set E) : volume (e ⁻¹' u ∩ e ⁻¹' ball x r) = volume (u ∩ ball x r) := by
    rw [← preimage_inter, he.measure_preimage_emb e.toMeasurableEquiv.measurableEmbedding]
  refine Real.one_le_perimeter_of_ordConnected ?_ ?_ ?_ ?_
  · rw [hV]
    exact (((nullMeasurableSet_restrict_of_mem_reducedBoundary hx).mono
      (Measure.restrict_mono ((ball_subset_ball hrε.2.le).trans hεΩ) le_rfl)).mono_ac
      (hvμ.restrict _)).preimage (he.restrict_preimage measurableSet_ball).quasiMeasurePreserving
  · rw [hV]
    exact convex_iff_ordConnected.1 ((convex_ball x r).linear_preimage e.toLinearMap)
  · rw [hV, hmeas]
    exact fun h => (measure_inter_ball_pos hx hrε.1).ne' (hμv h)
  · rw [hV, ← preimage_compl, hmeas]
    exact fun h => (measure_inter_ball_pos (s := sᶜ) (by rwa [reducedBoundary_compl]) hrε.1).ne'
      (hμv h)

/-- **The reduced boundary lies in the essential boundary.** Against an additive Haar measure on a
finite-dimensional real inner product space, at every point of the reduced boundary of `s` in an
open set `Ω`, `s` has neither density zero nor density one. -/
theorem reducedBoundary_subset_essentialBoundary :
    reducedBoundary μ Ω s ⊆ essentialBoundary μ s := by
  rcases le_or_gt (finrank ℝ E) 1 with hn | hn
  · exact reducedBoundary_subset_essentialBoundary_of_finrank_le_one hn
  · intro x hx
    set q := NNReal.conjExponent (finrank ℝ E)
    have hp : NNReal.HolderConjugate (finrank ℝ E) q := .conjExponent (by exact_mod_cast hn)
    have hc : (((1 + 2) * finrank ℝ E * eLpNormLESNormFDerivOneConst μ q : ℝ≥0) : ℝ≥0∞) ^
        finrank ℝ E ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
    rw [mem_essentialBoundary, mem_essentialInterior, mem_essentialExterior]
    refine ⟨fun h1 => ?_,
      not_hasDensityAt_zero_of_eventually_ofReal_pow_le_mul_measure_inter_ball hc
        (eventually_ofReal_pow_le_mul_measure_inter_ball hp hx one_lt_two)⟩
    -- Density one of `s` is density one of the null-measurable `s ∩ Ω`, and hence density zero of
    -- its complement, which contains `ball x r \ s` for small `r`.
    have hs := nullMeasurableSet_inter_of_mem_reducedBoundary hx
    have h1' : HasDensityAt μ (s ∩ Ω) x 1 :=
      (hasDensityAt_inter_of_mem_nhds (Ω.isOpen.mem_nhds (reducedBoundary_subset hx))).2 h1
    refine not_hasDensityAt_zero_of_eventually_ofReal_pow_le_mul_measure_inter_ball hc ?_
      (by simpa using h1'.compl hs (Metric.eventually_measure_closedBall_ne_zero_ne_top μ x))
    filter_upwards [eventually_ofReal_pow_le_mul_measure_ball_sdiff hp hx one_lt_two] with r hr
    refine hr.trans ?_
    gcongr
    exact fun y hy => ⟨.inl hy.2, hy.1⟩

/-- Normalized perimeter lower bound at the essential boundary: if `s` is null-measurable on a
neighborhood `U` of `x ∈ ∂ᵉs`, then `c ≤ P(s; ball x r) / r ^ (n - 1)` for some `c > 0` and
arbitrarily small `r > 0`. -/
private theorem exists_pos_frequently_le_perimeter_ball_div
    {U : Set E} (hU : U ∈ 𝓝 x) (hs : NullMeasurableSet s (μ.restrict U))
    (hx : x ∈ essentialBoundary μ s) :
    ∃ c > 0, ∃ᶠ r in 𝓝[>] 0, ENNReal.ofReal c ≤
      perimeter μ ⟨ball x r, isOpen_ball⟩ s / ENNReal.ofReal r ^ (finrank ℝ E - 1) := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  rcases lt_or_ge (finrank ℝ E) 2 with hn | hn
  · rcases subsingleton_or_finrank_eq_one_of_le_one (Nat.lt_succ_iff.1 hn) with _ | h1
    · simp at hx
    · set a := Measure.addHaarScalarFactor μ volume
      refine ⟨(a : ℝ), Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume,
        (Eventually.frequently (Ioo_mem_nhdsGT hε)).mono fun r ⟨hr0, hrε⟩ => ?_⟩
      have hsr : NullMeasurableSet s (μ.restrict (ball x r)) :=
        hs.mono (Measure.restrict_mono ((ball_subset_ball hrε.le).trans hεU) le_rfl)
      rw [h1, Nat.sub_self, pow_zero, div_one, ENNReal.ofReal_coe_nnreal]
      by_contra! hlt
      exact notMem_essentialBoundary_of_ae_eq_empty_or_univ isOpen_ball (mem_ball_self hr0)
        (ae_eq_empty_or_univ_of_perimeter_ball_lt h1 hsr hlt) hx
  · obtain ⟨a, ha, hfreq⟩ := exists_pos_frequently_ofReal_mul_measure_closedBall_le hx
    obtain ⟨C, hCpos, hC⟩ := exists_min_div_closedBall_rpow_le_mul_perimeter_div hn μ
    set q : ℝ := 1 - (finrank ℝ E : ℝ)⁻¹
    have hq : 0 ≤ q :=
      sub_nonneg.2 (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ finrank ℝ E)))
    refine ⟨a ^ q / C, by positivity,
      (hfreq.and_eventually (Ioo_mem_nhdsGT hε)).mono fun r ⟨⟨h₁, h₂⟩, hr0, hrε⟩ => ?_⟩
    have hiso := hC hr0 (hs.mono (Measure.restrict_mono ((ball_subset_ball hrε.le).trans hεU)
      le_rfl))
    have hcb0 : μ (closedBall x r) ≠ 0 := (measure_closedBall_pos μ x hr0).ne'
    have hcbtop : μ (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
    have hmin : ENNReal.ofReal a ≤
        min (μ (s ∩ closedBall x r)) (μ (closedBall x r \ s)) / μ (closedBall x r) := by
      rw [ENNReal.le_div_iff_mul_le (.inl hcb0) (.inl hcbtop)]
      exact le_min h₁ h₂
    rw [ENNReal.ofReal_div_of_pos (NNReal.coe_pos.2 hCpos), ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_rpow_of_nonneg ha.le hq]
    refine ENNReal.div_le_of_le_mul ?_
    exact (ENNReal.rpow_le_rpow hmin hq).trans (hiso.trans_eq (mul_comm _ _))

/-- **Perimeter lower bound at the essential boundary.** Let `s` be null-measurable on a
neighborhood `U` of a point `x` of its essential boundary. Then for some `c > 0` and arbitrarily
small radii `r > 0`, the perimeter of `s` in `ball x r` is at least `c r ^ (n - 1)`, where
`n = dim E`. -/
theorem exists_pos_frequently_ofReal_mul_pow_le_perimeter_ball
    {U : Set E} (hU : U ∈ 𝓝 x) (hs : NullMeasurableSet s (μ.restrict U))
    (hx : x ∈ essentialBoundary μ s) :
    ∃ c > 0, ∃ᶠ r in 𝓝[>] 0,
      ENNReal.ofReal (c * r ^ (finrank ℝ E - 1)) ≤ perimeter μ ⟨ball x r, isOpen_ball⟩ s := by
  obtain ⟨c, hc, hfreq⟩ := exists_pos_frequently_le_perimeter_ball_div hU hs hx
  refine ⟨c, hc, (hfreq.and_eventually self_mem_nhdsWithin).mono fun r ⟨hr, (hr0 : 0 < r)⟩ => ?_⟩
  have hr0_pow : ENNReal.ofReal r ^ (finrank ℝ E - 1) ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.2 hr0).ne'
  have hrtop_pow : ENNReal.ofReal r ^ (finrank ℝ E - 1) ≠ ∞ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_pow hr0.le]
  exact (ENNReal.le_div_iff_mul_le (.inl hr0_pow) (.inl hrtop_pow)).1 hr

/-- If `s` is null-measurable on a neighborhood `U` of `x` and
`P(s; ball x r) / r ^ (n - 1) → 0` as `r → 0⁺`, then `x` does not lie in the essential boundary
of `s`. -/
theorem notMem_essentialBoundary_of_tendsto_perimeter_ball_div
    {U : Set E} (hU : U ∈ 𝓝 x) (hs : NullMeasurableSet s (μ.restrict U))
    (htend : Tendsto (fun r : ℝ => perimeter μ ⟨ball x r, isOpen_ball⟩ s /
      ENNReal.ofReal r ^ (finrank ℝ E - 1)) (𝓝[>] 0) (𝓝 0)) :
    x ∉ essentialBoundary μ s := by
  intro hx
  obtain ⟨c, hc, hfreq⟩ := exists_pos_frequently_le_perimeter_ball_div hU hs hx
  exact (ENNReal.ofReal_pos.2 hc).not_ge (ge_of_tendsto_of_frequently htend hfreq)

/-- **The perimeter measure at the essential boundary.** For a set `s` of locally finite perimeter
in an open set `Ω` and a point `x ∈ Ω` of the essential boundary of `s`, the perimeter measure
`|Dχ_s|` has positive upper `(n - 1)`-dimensional density at `x`: for some `c > 0` and arbitrarily
small radii `r > 0`, `c r ^ (n - 1) ≤ |Dχ_s|(closedBall x r)`. -/
theorem exists_pos_frequently_ofReal_mul_pow_le_variationMeasure_closedBall
    (hu : LocallyIntegrableOn (s.indicator (1 : E → ℝ)) Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (s.indicator 1) ≠ ∞)
    (hxΩ : x ∈ Ω) (hx : x ∈ essentialBoundary μ s) :
    ∃ c > 0, ∃ᶠ r in 𝓝[>] 0, ENNReal.ofReal (c * r ^ (finrank ℝ E - 1)) ≤
      variationMeasure μ Ω (s.indicator 1) (((↑) : Ω → E) ⁻¹' closedBall x r) := by
  obtain ⟨c, hc, hfreq⟩ := exists_pos_frequently_ofReal_mul_pow_le_perimeter_ball
    (Ω.isOpen.mem_nhds hxΩ)
    ((aemeasurable_indicator_const_iff (1 : ℝ)).1 hu.aestronglyMeasurable.aemeasurable) hx
  exact ⟨c, hc, (hfreq.and_eventually (eventually_perimeter_ball_le_variationMeasure_closedBall
    hu hfin hxΩ)).mono fun _ h => h.1.trans h.2⟩

end TauCeti
