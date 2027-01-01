/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Regular
public import TauCeti.MeasureTheory.Group.Convolution.Basic
import Mathlib.Algebra.Group.TypeTags.Pointwise
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Group.Pointwise
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Group.Convolution.AlmostPeriods
import TauCeti.MeasureTheory.Group.Convolution.CrootSisask
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.MeasureTheory.Measure.Regular.NullMeasurable

/-!
# Almost periods inside the product set `A⁻¹ * A * B * B⁻¹`

Let `G` be a group with a measure `μ` invariant under left translation and inversion, and write
`μ_U = (μ.real U)⁻¹ • U.indicator 1` for the normalised indicator of a set `U`. For sets `A` and
`B` of finite positive measure, the triple convolution

`h = μ_{A⁻¹} ⋆ 1_{A * B} ⋆ μ_{B⁻¹}`

equals `1` at the identity and is supported in `A⁻¹ * A * B * B⁻¹`. So a point `x` lies in that
product set as soon as `‖h 1 - h x‖ < 1`. By the Croot–Sisask lemma, every set `S` with
`μ (S * A⁻¹) ≤ K * μ A` contains a large set `T` such that translating by an element of `T⁻¹ * T`
moves `h` uniformly by at most `ε`. Elements of `(T⁻¹ * T) ^ n` then move `h` by at most `n * ε`,
and so `(T⁻¹ * T) ^ n ⊆ A⁻¹ * A * B * B⁻¹` if `n * ε < 1`.

This is the step of Sanders' proof of the quasi-polynomial Bogolyubov–Ruzsa lemma that precedes
Fourier analysis. In a compact abelian group, and for a set `A` of density `α`, it gives a set
`T ⊆ A` of measure at least `exp (-C * log (e / α) ^ 4)` whose iterated differences
`n • (T - T)` lie in `2 • A - 2 • A` for all `n` up to a multiple of `log (e / α)`.

## Main results

* `MeasureTheory.triple_mconvolution_apply_eq_one` and
  `MeasureTheory.support_triple_mconvolution_subset`: the value and the support of a triple
  convolution `μ_U ⋆ 1_B ⋆ μ_W`.
* `MeasureTheory.mem_mul_mul_of_norm_triple_mconvolution_sub_lt_one`: the resulting criterion for
  membership in `U * B * W`.
* `MeasureTheory.mem_mul_mul_of_norm_mconvolution_sub_add_lt_one`: the same criterion for the
  average `w ⋆ h` of `h` over almost periods. Averaging damps the Fourier coefficients of `h`
  outside the large spectrum of the weight `w`.
* `MeasureTheory.exists_isCompact_subset_norm_triple_mconvolution_sub_le`: almost periods of `h`
  for sets of small doubling, after `A` and `B` are replaced by compact subsets of at least half
  their measure. This makes the product `A * B` measurable, so no hypothesis on it is needed.
* `MeasureTheory.exists_isCompact_subset_norm_triple_mconvolution_sub_le_of_le_measureReal`: the
  same for sets of density at least `α` in a probability space, with an explicit lower bound for
  the measure of the set of almost periods.
* `MeasureTheory.exists_subset_pow_subset_inv_mul_mul_mul_inv` and
  `MeasureTheory.exists_subset_pow_subset_inv_mul_mul_mul_inv_of_le_measureReal`: the consequences
  for product sets, with additive versions.
* `MeasureTheory.exists_subset_nsmul_sub_subset_two_nsmul_sub_two_nsmul`: the form
  `n • (T - T) ⊆ 2 • A - 2 • A` in abelian groups.

The topological results apply to Haar measure on a second-countable compact group, to Haar measure
on a second-countable locally compact abelian group, and to the counting measure on a countable
discrete group.

## References

* E. Croot and O. Sisask, *A probabilistic technique for finding almost-periods of convolutions*,
  Geom. Funct. Anal. 20 (2010), 1367–1396.
* T. Sanders, *On the Bogolyubov–Ruzsa lemma*, Anal. PDE 5 (2012), 627–655, §3.
* T. Sanders, *The structure theory of set addition revisited*, Bull. Amer. Math. Soc. 50 (2013),
  93–127, §§7–8.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise

namespace MeasureTheory

open Measure

variable {G 𝕜 : Type*} {mG : MeasurableSpace G} [RCLike 𝕜] [Group G] {μ : Measure G}

/-- The triple convolution `μ_U ⋆ 1_B ⋆ μ_W` averages `1_B (u⁻¹ * x * w⁻¹)` over `u ∈ U` and
`w ∈ W`. So it equals `1` at every point `x` with `U⁻¹ * x * W⁻¹ ⊆ B`. -/
theorem triple_mconvolution_apply_eq_one [MeasurableMul G] [MeasurableInv G]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {U B W : Set G}
    (hU : NullMeasurableSet U μ) (hU₀ : μ U ≠ 0) (hU₁ : μ U ≠ ∞)
    (hW : NullMeasurableSet W μ) (hW₀ : μ W ≠ 0) (hW₁ : μ W ≠ ∞) {x : G}
    (h : ∀ u ∈ U, ∀ w ∈ W, u⁻¹ * x * w⁻¹ ∈ B) :
    (((μ.real U)⁻¹ • U.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) ⋆ₘ[μ]
      ((μ.real W)⁻¹ • W.indicator 1)) x = 1 := by
  have : IsProbabilityMeasure μ[|U] := cond_isProbabilityMeasure_of_finite hU₀ hU₁
  have hU' : ∀ᵐ u ∂μ[|U], u ∈ U := ae_cond_mem₀ hU
  -- The inner convolution equals `1` wherever the weight `μ_W (y⁻¹ * x)` does not vanish.
  have hinner (y : G) (hy : y⁻¹ * x ∈ W) :
      ((μ.real U)⁻¹ • U.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) y = 1 := by
    rw [measureReal_inv_smul_indicator_one_mconvolution_apply hU]
    have : ∀ᵐ u ∂μ[|U], B.indicator (1 : G → 𝕜) (u⁻¹ * y) = 1 := by
      filter_upwards [hU'] with u hu
      have := h u hu _ hy
      rw [indicator_of_mem (by simpa [mul_assoc] using this), Pi.one_apply]
    rw [integral_congr_ae this]
    simp
  calc _ = ∫ y, ((μ.real W)⁻¹ • W.indicator (1 : G → 𝕜)) (y⁻¹ * x) ∂μ := by
        rw [mconvolution_def]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        by_cases hy : y⁻¹ * x ∈ W
        · simp only [hinner y hy, one_mul]
        · simp [hy]
    _ = ∫ y, ((μ.real W)⁻¹ • W.indicator (1 : G → 𝕜)) y ∂μ := by
        have := const_mconvolution_of_isInvInvariant (μ := μ) (1 : 𝕜)
          ((μ.real W)⁻¹ • W.indicator (1 : G → 𝕜))
        simpa [mconvolution_def] using congrFun this x
    _ = 1 := integral_measureReal_inv_smul_indicator_one hW hW₀ hW₁

/-- A triple convolution of scaled indicators of `U`, `B` and `W` is supported in `U * B * W`. -/
theorem support_triple_mconvolution_subset (U B W : Set G) (a b : ℝ) :
    Function.support ((a • U.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) ⋆ₘ[μ]
      (b • W.indicator 1)) ⊆ U * B * W :=
  (support_mconvolution_subset _ _ μ).trans <| mul_subset_mul
    ((support_mconvolution_subset _ _ μ).trans <| mul_subset_mul
      ((Function.support_const_smul_subset _ _).trans support_indicator_subset)
      support_indicator_subset)
    ((Function.support_const_smul_subset _ _).trans support_indicator_subset)

/-- If `U⁻¹ * W⁻¹ ⊆ B` and the value of `μ_U ⋆ 1_B ⋆ μ_W` at `x` is at distance less than `1` from
its value at the identity, which is `1`, then `x ∈ U * B * W`. -/
theorem mem_mul_mul_of_norm_triple_mconvolution_sub_lt_one [MeasurableMul G] [MeasurableInv G]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {U B W : Set G}
    (hU : NullMeasurableSet U μ) (hU₀ : μ U ≠ 0) (hU₁ : μ U ≠ ∞)
    (hW : NullMeasurableSet W μ) (hW₀ : μ W ≠ 0) (hW₁ : μ W ≠ ∞) (hUWB : U⁻¹ * W⁻¹ ⊆ B) {x : G}
    (hx : ‖(((μ.real U)⁻¹ • U.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) ⋆ₘ[μ]
          ((μ.real W)⁻¹ • W.indicator 1)) 1 -
        (((μ.real U)⁻¹ • U.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) ⋆ₘ[μ]
          ((μ.real W)⁻¹ • W.indicator 1)) x‖ < 1) :
    x ∈ U * B * W := by
  refine support_triple_mconvolution_subset (𝕜 := 𝕜) (μ := μ) U B W (μ.real U)⁻¹ (μ.real W)⁻¹
    fun hx₀ ↦ hx.ne ?_
  rw [hx₀, triple_mconvolution_apply_eq_one hU hU₀ hU₁ hW hW₀ hW₁ fun u hu w hw ↦ hUWB ?_]
  · simp
  · rw [mul_one]
    exact mul_mem_mul (inv_mem_inv.2 hu) (inv_mem_inv.2 hw)

/-- **Membership in a product set from an averaged convolution.** Let `h = μ_U ⋆ 1_B ⋆ μ_W` with
`U⁻¹ * W⁻¹ ⊆ B`, and let translation by any element of `P` move `h` uniformly by at most `δ`. Let
`w` be a weight supported in `P` with `∫ w = 1`. If
`‖(w ⋆ h) x - (w ⋆ h) 1‖ + 2 * δ * ∫ ‖w‖ < 1`, then `x ∈ U * B * W`. For `P = (T⁻¹ * T) ^ n` the
weight can be an `n`-fold convolution power of `μ_{T⁻¹} ⋆ μ_T`. -/
theorem mem_mul_mul_of_norm_mconvolution_sub_add_lt_one [MeasurableMul₂ G] [MeasurableInv G]
    [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {U B W P : Set G}
    (hU : NullMeasurableSet U μ) (hU₀ : μ U ≠ 0) (hU₁ : μ U ≠ ∞)
    (hB : NullMeasurableSet B μ) (hB₁ : μ B ≠ ∞)
    (hW : NullMeasurableSet W μ) (hW₀ : μ W ≠ 0) (hW₁ : μ W ≠ ∞) (hUWB : U⁻¹ * W⁻¹ ⊆ B)
    {h : G → 𝕜} (hh : h = ((μ.real U)⁻¹ • U.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) ⋆ₘ[μ]
      ((μ.real W)⁻¹ • W.indicator 1)) {δ : ℝ}
    (hP : ∀ y ∈ P, ∀ x, ‖h (y⁻¹ * x) - h x‖ ≤ δ)
    {w : G → 𝕜} (hw : Integrable w μ) (hw₁ : ∫ y, w y ∂μ = 1) (hwP : Function.support w ⊆ P)
    {x : G}
    (hx : ‖(w ⋆ₘ[μ] h) x - (w ⋆ₘ[μ] h) 1‖ + 2 * (δ * ∫ y, ‖w y‖ ∂μ) < 1) :
    x ∈ U * B * W := by
  have hh_meas : AEStronglyMeasurable h μ := by
    have hF : Integrable ((μ.real U)⁻¹ • U.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) μ :=
      (((integrableOn_const hU₁).integrable_indicator₀ hU).smul _).mconvolution
        ((integrableOn_const hB₁).integrable_indicator₀ hB)
    rw [hh]
    exact hF.1.mconvolution ((aestronglyMeasurable_const.indicator₀ hW).const_smul _)
  have hclose (z : G) : ‖(w ⋆ₘ[μ] h) z - h z‖ ≤ δ * ∫ y, ‖w y‖ ∂μ :=
    norm_mconvolution_sub_le hw hw₁
      (hw.1.mul (hh_meas.comp_measurePreserving (Measure.measurePreserving_inv_mul_right μ z)))
      (.of_forall fun y hy ↦ hP y (hwP hy) z)
  refine mem_mul_mul_of_norm_triple_mconvolution_sub_lt_one (𝕜 := 𝕜) hU hU₀ hU₁ hW hW₀ hW₁ hUWB ?_
  rw [← hh]
  calc ‖h 1 - h x‖
      = ‖((w ⋆ₘ[μ] h) x - h x) - ((w ⋆ₘ[μ] h) 1 - h 1) - ((w ⋆ₘ[μ] h) x - (w ⋆ₘ[μ] h) 1)‖ := by
        congr 1; ring
    _ ≤ ‖(w ⋆ₘ[μ] h) x - h x‖ + ‖(w ⋆ₘ[μ] h) 1 - h 1‖ + ‖(w ⋆ₘ[μ] h) x - (w ⋆ₘ[μ] h) 1‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ < 1 := by linarith [hclose x, hclose 1]

/-- A set of finite positive measure has a compact closed subset of at least half its measure. -/
private theorem exists_isCompact_isClosed_measure_le_two_mul [TopologicalSpace G]
    [IsTopologicalGroup G] [BorelSpace G] [μ.InnerRegularCompactLTTop] {A : Set G}
    (hA : NullMeasurableSet A μ) (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) :
    ∃ K ⊆ A, IsCompact K ∧ IsClosed K ∧ μ A ≤ 2 * μ K := by
  obtain ⟨K, hKA, hK, hKcl, hμ⟩ :=
    hA.exists_isCompact_isClosed_lt_add hA₁ (ENNReal.half_pos hA₀).ne'
  refine ⟨K, hKA, hK, hKcl, ?_⟩
  have h : μ A / 2 ≤ μ K := by
    nth_rw 1 [← ENNReal.add_halves (μ A)] at hμ
    exact (lt_of_add_lt_add_right hμ).le
  calc μ A = 2 * (μ A / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * μ K := by gcongr

/-- If `μ (A * B) ≤ M * μ B`, then `log (μ (A * B) / μ B⁻¹) ≤ log M`. -/
private theorem log_measureReal_mul_div_le [MeasurableMul G] [MeasurableInv G]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {A B : Set G} (hA : A.Nonempty) (hB₀ : μ B ≠ 0)
    (hB₁ : μ B ≠ ∞) {M : ℝ} (hAB : μ (A * B) ≤ ENNReal.ofReal M * μ B) :
    Real.log (μ.real (A * B) / μ.real B⁻¹) ≤ Real.log M := by
  have htop : ENNReal.ofReal M * μ B ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB₁
  have hM : 1 ≤ M := one_le_of_measure_mul_le hB₀ hB₁ hA hAB
  have hBr : 0 < μ.real B := ENNReal.toReal_pos hB₀ hB₁
  have hpos : 0 < μ.real (A * B) := ENNReal.toReal_pos
    ((pos_iff_ne_zero.2 hB₀).trans_le (measure_le_measure_mul_of_nonempty hA)).ne'
    (ne_top_of_le_ne_top htop hAB)
  have hinv : μ.real B⁻¹ = μ.real B := by simp only [measureReal_def, measure_inv]
  rw [hinv]
  refine Real.log_le_log (by positivity) ((div_le_iff₀ hBr).2 ?_)
  simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hM)] using
    ENNReal.toReal_mono htop hAB

/-- **Almost periods of `μ_{A⁻¹} ⋆ 1_{A * B} ⋆ μ_{B⁻¹}` for sets of small doubling.** Let `A` and
`B` have finite positive measure, with `μ (S * A⁻¹) ≤ K * μ A` and `μ (A * B) ≤ M * μ B`, and let
`ε > 0`. Then there are compact sets `A₀ ⊆ A` and `B₀ ⊆ B` of at least half the measure, and a
measurable `T ⊆ S` with `μ.real S / (2 * (2 * K) ^ k) ≤ μ.real T` for
`k = ⌈256 e² ⌈max 1 (log (2 * M))⌉₊ / ε²⌉₊`, such that translating by any element of `(T⁻¹ * T) ^ n`
moves `μ_{A₀⁻¹} ⋆ 1_{A₀ * B₀} ⋆ μ_{B₀⁻¹}` uniformly by at most `n * ε`. -/
theorem exists_isCompact_subset_norm_triple_mconvolution_sub_le
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [MeasurableMul₂ G]
    [SigmaFinite μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant] [μ.InnerRegularCompactLTTop]
    {A B S : Set G} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    (hS : NullMeasurableSet S μ) (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) (hB₀ : μ B ≠ 0) (hB₁ : μ B ≠ ∞)
    {K M : ℝ} (hSA : μ (S * A⁻¹) ≤ ENNReal.ofReal K * μ A)
    (hAB : μ (A * B) ≤ ENNReal.ofReal M * μ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ ⊆ A, ∃ B₀ ⊆ B, IsCompact A₀ ∧ IsClosed A₀ ∧ IsCompact B₀ ∧ IsClosed B₀ ∧
      μ A ≤ 2 * μ A₀ ∧ μ B ≤ 2 * μ B₀ ∧
      ∃ T ⊆ S, MeasurableSet T ∧
        μ.real S / (2 * (2 * K) ^ ⌈256 * Real.exp 1 ^ 2 *
          (⌈max (1 : ℝ) (Real.log (2 * M))⌉₊ : ℝ) / ε ^ 2⌉₊) ≤ μ.real T ∧
        ∀ n : ℕ, ∀ x ∈ (T⁻¹ * T) ^ n, ∀ y : G,
          ‖(((μ.real A₀⁻¹)⁻¹ • A₀⁻¹.indicator (1 : G → 𝕜) ⋆ₘ[μ] (A₀ * B₀).indicator 1) ⋆ₘ[μ]
              ((μ.real B₀⁻¹)⁻¹ • B₀⁻¹.indicator 1)) (x⁻¹ * y) -
            (((μ.real A₀⁻¹)⁻¹ • A₀⁻¹.indicator (1 : G → 𝕜) ⋆ₘ[μ] (A₀ * B₀).indicator 1) ⋆ₘ[μ]
              ((μ.real B₀⁻¹)⁻¹ • B₀⁻¹.indicator 1)) y‖ ≤ n * ε := by
  obtain ⟨A₀, hA₀A, hA₀c, hA₀cl, hA₀μ⟩ := exists_isCompact_isClosed_measure_le_two_mul hA hA₀ hA₁
  obtain ⟨B₀, hB₀B, hB₀c, hB₀cl, hB₀μ⟩ := exists_isCompact_isClosed_measure_le_two_mul hB hB₀ hB₁
  have hA₀0 : μ A₀ ≠ 0 := fun h ↦ hA₀ (by simpa [h] using hA₀μ)
  have hB₀0 : μ B₀ ≠ 0 := fun h ↦ hB₀ (by simpa [h] using hB₀μ)
  have hA₀1 : μ A₀ ≠ ∞ := measure_ne_top_of_subset hA₀A hA₁
  have hB₀1 : μ B₀ ≠ ∞ := measure_ne_top_of_subset hB₀B hB₁
  have hAB₀ : μ (A₀ * B₀) ≤ ENNReal.ofReal (2 * M) * μ B₀ := by
    calc μ (A₀ * B₀) ≤ μ (A * B) := measure_mono (mul_subset_mul hA₀A hB₀B)
      _ ≤ ENNReal.ofReal M * (2 * μ B₀) := hAB.trans (by gcongr)
      _ = _ := by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; ring
  have hSA₀ : μ (S * A₀⁻¹) ≤ ENNReal.ofReal (2 * K) * μ A₀⁻¹ := by
    calc μ (S * A₀⁻¹) ≤ μ (S * A⁻¹) := measure_mono (mul_subset_mul_left (inv_subset_inv.2 hA₀A))
      _ ≤ ENNReal.ofReal K * (2 * μ A₀) := hSA.trans (by gcongr)
      _ = _ := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, measure_inv]; ring
  have hABtop : μ (A₀ * B₀) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB₀1) hAB₀
  obtain ⟨T, hTS, hT, hTμ, hTap⟩ := exists_subset_norm_triple_mconvolution_sub_le (𝕜 := 𝕜)
    hA₀cl.measurableSet.inv.nullMeasurableSet hS
    (hB₀cl.mul_left_of_isCompact hA₀c).measurableSet.nullMeasurableSet
    hB₀cl.measurableSet.inv.nullMeasurableSet (by rwa [measure_inv]) (by rwa [measure_inv])
    hABtop (by rwa [measure_inv]) (by rwa [measure_inv]) hSA₀ hε
  refine ⟨A₀, hA₀A, B₀, hB₀B, hA₀c, hA₀cl, hB₀c, hB₀cl, hA₀μ, hB₀μ, T, hTS, hT, ?_,
    fun n x hx y ↦ norm_comp_inv_mul_sub_le_of_mem_pow hTap n hx y⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  have hK : 1 ≤ 2 * K := by
    refine one_le_of_measure_mul_le ?_ ?_ hSne hSA₀ <;> rwa [measure_inv]
  have hlog := log_measureReal_mul_div_le (nonempty_of_measure_ne_zero hA₀0) hB₀0 hB₀1 hAB₀
  refine le_trans ?_ hTμ
  gcongr

/-- The lower bound for the measure of the set of almost periods, for sets of density `α`. -/
private theorem exp_neg_le_div_two_mul_pow {α ε : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) :
    Real.exp (-(4000 * Real.log (Real.exp 1 / α) ^ 2 / ε ^ 2)) ≤
      α / (2 * (2 * α⁻¹) ^ ⌈256 * Real.exp 1 ^ 2 *
        (⌈max (1 : ℝ) (Real.log (2 * α⁻¹))⌉₊ : ℝ) / ε ^ 2⌉₊) := by
  have hL : Real.log (Real.exp 1 / α) = 1 + Real.log α⁻¹ := by
    rw [Real.log_div (Real.exp_pos 1).ne' hα.ne', Real.log_exp, Real.log_inv, sub_eq_add_neg]
  set L := Real.log (Real.exp 1 / α)
  have hlogα : 0 ≤ Real.log α⁻¹ := Real.log_nonneg (one_le_inv₀ hα |>.2 hα₁)
  have hL₁ : 1 ≤ L := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog2α : Real.log (2 * α⁻¹) = Real.log 2 + Real.log α⁻¹ :=
    Real.log_mul two_ne_zero (inv_ne_zero hα.ne')
  set k := ⌈256 * Real.exp 1 ^ 2 * (⌈max (1 : ℝ) (Real.log (2 * α⁻¹))⌉₊ : ℝ) / ε ^ 2⌉₊
  have hm : (⌈max (1 : ℝ) (Real.log (2 * α⁻¹))⌉₊ : ℝ) ≤ 2 * L := by
    refine (Nat.ceil_lt_add_one (zero_le_one.trans (le_max_left _ _))).le.trans ?_
    have : max (1 : ℝ) (Real.log (2 * α⁻¹)) ≤ L := max_le hL₁ (by linarith)
    linarith
  have he : Real.exp 1 ^ 2 ≤ 7.39 := by
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hε₂ : 1 ≤ L / ε ^ 2 := by
    rw [one_le_div (by positivity)]
    exact (pow_le_one₀ hε.le hε₁).trans hL₁
  have hk : (k : ℝ) ≤ 3785 * (L / ε ^ 2) := by
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    have : 256 * Real.exp 1 ^ 2 * (⌈max (1 : ℝ) (Real.log (2 * α⁻¹))⌉₊ : ℝ) / ε ^ 2 ≤
        256 * 7.39 * (2 * L) / ε ^ 2 := by gcongr
    have h' : 256 * 7.39 * (2 * L) / ε ^ 2 = 3783.68 * (L / ε ^ 2) := by ring
    linarith
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_div hα.ne' (by positivity),
    Real.log_mul two_ne_zero (by positivity), Real.log_pow, hlog2α]
  have h₁ : (k : ℝ) * (Real.log 2 + Real.log α⁻¹) ≤ 3785 * (L / ε ^ 2) * L := by
    gcongr
    linarith
  have h₂ : L ≤ L / ε ^ 2 * L := le_mul_of_one_le_left (by linarith) hε₂
  have h₃ : 4000 * L ^ 2 / ε ^ 2 = 4000 * (L / ε ^ 2 * L) := by ring
  have h₄ : Real.log α = -Real.log α⁻¹ := by rw [Real.log_inv, neg_neg]
  rw [h₃, h₄]
  linarith

/-- **Almost periods of `μ_{A⁻¹} ⋆ 1_{A * B} ⋆ μ_{B⁻¹}` for dense sets.** Let `μ` be a probability
measure, let `A` and `B` have measure at least `α > 0`, and let `0 < ε ≤ 1`. Then there are compact
sets `A₀ ⊆ A` and `B₀ ⊆ B` of at least half the measure, and a measurable `T ⊆ A` of measure at
least `exp (-4000 * log (e / α) ^ 2 / ε ^ 2)`, such that translating by any element of
`(T⁻¹ * T) ^ n` moves `μ_{A₀⁻¹} ⋆ 1_{A₀ * B₀} ⋆ μ_{B₀⁻¹}` uniformly by at most `n * ε`. -/
theorem exists_isCompact_subset_norm_triple_mconvolution_sub_le_of_le_measureReal
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [MeasurableMul₂ G]
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant] [μ.InnerRegularCompactLTTop]
    {A B : Set G} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ) {α : ℝ} (hα : 0 < α)
    (hαA : α ≤ μ.real A) (hαB : α ≤ μ.real B) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ A₀ ⊆ A, ∃ B₀ ⊆ B, IsCompact A₀ ∧ IsClosed A₀ ∧ IsCompact B₀ ∧ IsClosed B₀ ∧
      μ A ≤ 2 * μ A₀ ∧ μ B ≤ 2 * μ B₀ ∧
      ∃ T ⊆ A, MeasurableSet T ∧
        Real.exp (-(4000 * Real.log (Real.exp 1 / α) ^ 2 / ε ^ 2)) ≤ μ.real T ∧
        ∀ n : ℕ, ∀ x ∈ (T⁻¹ * T) ^ n, ∀ y : G,
          ‖(((μ.real A₀⁻¹)⁻¹ • A₀⁻¹.indicator (1 : G → 𝕜) ⋆ₘ[μ] (A₀ * B₀).indicator 1) ⋆ₘ[μ]
              ((μ.real B₀⁻¹)⁻¹ • B₀⁻¹.indicator 1)) (x⁻¹ * y) -
            (((μ.real A₀⁻¹)⁻¹ • A₀⁻¹.indicator (1 : G → 𝕜) ⋆ₘ[μ] (A₀ * B₀).indicator 1) ⋆ₘ[μ]
              ((μ.real B₀⁻¹)⁻¹ • B₀⁻¹.indicator 1)) y‖ ≤ n * ε := by
  have hne {C : Set G} (hC : α ≤ μ.real C) : μ C ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top μ C)).1 (hα.trans_le hC).ne'
  have hdouble {C : Set G} (D : Set G) (hC : α ≤ μ.real C) :
      μ D ≤ ENNReal.ofReal α⁻¹ * μ C := by
    refine prob_le_one.trans ?_
    rw [← ofReal_measureReal (measure_ne_top μ C), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.one_le_ofReal, ← inv_mul_cancel₀ hα.ne']
    gcongr
  obtain ⟨A₀, hA₀A, B₀, hB₀B, hA₀c, hA₀cl, hB₀c, hB₀cl, hA₀μ, hB₀μ, T, hTA, hT, hTμ, hTap⟩ :=
    exists_isCompact_subset_norm_triple_mconvolution_sub_le (𝕜 := 𝕜) hA hB hA (hne hαA)
      (measure_ne_top _ _) (hne hαB) (measure_ne_top _ _) (hdouble _ hαA) (hdouble _ hαB) hε
  refine ⟨A₀, hA₀A, B₀, hB₀B, hA₀c, hA₀cl, hB₀c, hB₀cl, hA₀μ, hB₀μ, T, hTA, hT, ?_, hTap⟩
  refine ((exp_neg_le_div_two_mul_pow hα (hαA.trans measureReal_le_one) hε hε₁).trans ?_).trans hTμ
  gcongr

/-- If translations by `P ^ n` move `μ_{A₀⁻¹} ⋆ 1_{A₀ * B₀} ⋆ μ_{B₀⁻¹}` by at most `n / (n + 1)`,
then `P ^ n` lies in `A⁻¹ * A * B * B⁻¹`. -/
private theorem pow_subset_of_forall_norm_triple_mconvolution_sub_le [TopologicalSpace G]
    [IsTopologicalGroup G] [BorelSpace G] [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    {A B A₀ B₀ P : Set G} (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) (hB₀ : μ B ≠ 0) (hB₁ : μ B ≠ ∞)
    (hA₀A : A₀ ⊆ A) (hB₀B : B₀ ⊆ B) (hA₀cl : IsClosed A₀) (hB₀cl : IsClosed B₀)
    (hA₀μ : μ A ≤ 2 * μ A₀) (hB₀μ : μ B ≤ 2 * μ B₀) {n : ℕ} (hP : ∀ x ∈ P ^ n, ∀ y : G,
      ‖(((μ.real A₀⁻¹)⁻¹ • A₀⁻¹.indicator (1 : G → ℝ) ⋆ₘ[μ] (A₀ * B₀).indicator 1) ⋆ₘ[μ]
          ((μ.real B₀⁻¹)⁻¹ • B₀⁻¹.indicator 1)) (x⁻¹ * y) -
        (((μ.real A₀⁻¹)⁻¹ • A₀⁻¹.indicator (1 : G → ℝ) ⋆ₘ[μ] (A₀ * B₀).indicator 1) ⋆ₘ[μ]
          ((μ.real B₀⁻¹)⁻¹ • B₀⁻¹.indicator 1)) y‖ ≤ n * (1 / (n + 1) : ℝ)) :
    P ^ n ⊆ A⁻¹ * A * B * B⁻¹ := by
  have hA₀0 : μ A₀⁻¹ ≠ 0 := fun h ↦ hA₀ (by simpa [(measure_inv μ A₀).symm.trans h] using hA₀μ)
  have hB₀0 : μ B₀⁻¹ ≠ 0 := fun h ↦ hB₀ (by simpa [(measure_inv μ B₀).symm.trans h] using hB₀μ)
  have hA₀1 : μ A₀⁻¹ ≠ ∞ := by rw [measure_inv]; exact measure_ne_top_of_subset hA₀A hA₁
  have hB₀1 : μ B₀⁻¹ ≠ ∞ := by rw [measure_inv]; exact measure_ne_top_of_subset hB₀B hB₁
  intro x hx
  have hlt : (n : ℝ) * (1 / (n + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    exact lt_add_one _
  have hmem : x ∈ A₀⁻¹ * (A₀ * B₀) * B₀⁻¹ :=
    mem_mul_mul_of_norm_triple_mconvolution_sub_lt_one (𝕜 := ℝ)
      hA₀cl.measurableSet.inv.nullMeasurableSet hA₀0 hA₀1
      hB₀cl.measurableSet.inv.nullMeasurableSet hB₀0 hB₀1 (by rw [inv_inv, inv_inv])
      (by simpa using (hP x hx x).trans_lt hlt)
  rw [← mul_assoc] at hmem
  exact mul_subset_mul (mul_subset_mul (mul_subset_mul (inv_subset_inv.2 hA₀A) hA₀A) hB₀B)
    (inv_subset_inv.2 hB₀B) hmem

/-- **Iterated quotients inside `A⁻¹ * A * B * B⁻¹`, for sets of small doubling.** Let `A` and `B`
have finite positive measure, with `μ (S * A⁻¹) ≤ K * μ A` and `μ (A * B) ≤ M * μ B`. For every `n`
there is a measurable `T ⊆ S` with `(T⁻¹ * T) ^ n ⊆ A⁻¹ * A * B * B⁻¹` and
`μ.real S / (2 * (2 * K) ^ k) ≤ μ.real T`, where `k = ⌈256 e² ⌈max 1 (log (2 * M))⌉₊ (n + 1)²⌉₊`. -/
theorem exists_subset_pow_subset_inv_mul_mul_mul_inv
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [MeasurableMul₂ G]
    [SigmaFinite μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant] [μ.InnerRegularCompactLTTop]
    {A B S : Set G} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    (hS : NullMeasurableSet S μ) (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) (hB₀ : μ B ≠ 0) (hB₁ : μ B ≠ ∞)
    {K M : ℝ} (hSA : μ (S * A⁻¹) ≤ ENNReal.ofReal K * μ A)
    (hAB : μ (A * B) ≤ ENNReal.ofReal M * μ B) (n : ℕ) :
    ∃ T ⊆ S, MeasurableSet T ∧
      μ.real S / (2 * (2 * K) ^ ⌈256 * Real.exp 1 ^ 2 *
        (⌈max (1 : ℝ) (Real.log (2 * M))⌉₊ : ℝ) * (n + 1) ^ 2⌉₊) ≤ μ.real T ∧
      (T⁻¹ * T) ^ n ⊆ A⁻¹ * A * B * B⁻¹ := by
  obtain ⟨A₀, hA₀A, B₀, hB₀B, -, hA₀cl, -, hB₀cl, hA₀μ, hB₀μ, T, hTS, hT, hTμ, hTap⟩ :=
    exists_isCompact_subset_norm_triple_mconvolution_sub_le (𝕜 := ℝ) hA hB hS hA₀ hA₁ hB₀ hB₁
      hSA hAB (ε := 1 / (n + 1)) (by positivity)
  refine ⟨T, hTS, hT, by simpa [div_eq_mul_inv] using hTμ, ?_⟩
  exact pow_subset_of_forall_norm_triple_mconvolution_sub_le hA₀ hA₁ hB₀ hB₁ hA₀A hB₀B hA₀cl
    hB₀cl hA₀μ hB₀μ (hTap n)

/-- **Iterated quotients inside `A⁻¹ * A * B * B⁻¹`, for dense sets.** Let `μ` be a probability
measure and let `A` and `B` have measure at least `α > 0`. For every `n` there is a measurable
`T ⊆ A` with `(T⁻¹ * T) ^ n ⊆ A⁻¹ * A * B * B⁻¹`, of measure at least
`exp (-4000 * (n + 1) ^ 2 * log (e / α) ^ 2)`. -/
theorem exists_subset_pow_subset_inv_mul_mul_mul_inv_of_le_measureReal
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [MeasurableMul₂ G]
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant] [μ.InnerRegularCompactLTTop]
    {A B : Set G} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ) {α : ℝ} (hα : 0 < α)
    (hαA : α ≤ μ.real A) (hαB : α ≤ μ.real B) (n : ℕ) :
    ∃ T ⊆ A, MeasurableSet T ∧
      Real.exp (-(4000 * (n + 1) ^ 2 * Real.log (Real.exp 1 / α) ^ 2)) ≤ μ.real T ∧
      (T⁻¹ * T) ^ n ⊆ A⁻¹ * A * B * B⁻¹ := by
  have hne {C : Set G} (hC : α ≤ μ.real C) : μ C ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top μ C)).1 (hα.trans_le hC).ne'
  obtain ⟨A₀, hA₀A, B₀, hB₀B, -, hA₀cl, -, hB₀cl, hA₀μ, hB₀μ, T, hTS, hT, hTμ, hTap⟩ :=
    exists_isCompact_subset_norm_triple_mconvolution_sub_le_of_le_measureReal (𝕜 := ℝ) hA hB hα
      hαA hαB (ε := 1 / (n + 1)) (by positivity)
      (div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity))
  refine ⟨T, hTS, hT, le_trans (le_of_eq ?_) hTμ, ?_⟩
  · congr 2
    field_simp
  exact pow_subset_of_forall_norm_triple_mconvolution_sub_le (hne hαA) (measure_ne_top _ _)
    (hne hαB) (measure_ne_top _ _) hA₀A hB₀B hA₀cl hB₀cl hA₀μ hB₀μ (hTap n)

section Additive

variable {G : Type*} {mG : MeasurableSpace G} [AddGroup G] {μ : Measure G}

/-- The type tag `Multiplicative.ofAdd` turns powers of sets into multiples of sets. -/
private theorem preimage_ofAdd_pow (P : Set (Multiplicative G)) (n : ℕ) :
    Multiplicative.ofAdd ⁻¹' (P ^ n) = n • (Multiplicative.ofAdd ⁻¹' P : Set G) := by
  have h (Q : Set (Multiplicative G)) :
      Multiplicative.ofAdd ⁻¹' Q = (Multiplicative.toAdd '' Q : Set G) :=
    (Multiplicative.toAdd.image_eq_preimage_symm Q).symm
  rw [h, h, Multiplicative.toAdd_image_nsmul]

/-- **Iterated differences inside `-A + A + B + -B`, for sets of small doubling.** Let `A` and `B`
have finite positive measure, with `μ (S + -A) ≤ K * μ A` and `μ (A + B) ≤ M * μ B`. For every `n`
there is a measurable `T ⊆ S` with `n • (-T + T) ⊆ -A + A + B + -B` and
`μ.real S / (2 * (2 * K) ^ k) ≤ μ.real T`, where `k = ⌈256 e² ⌈max 1 (log (2 * M))⌉₊ (n + 1)²⌉₊`. -/
theorem exists_subset_nsmul_subset_neg_add_add_add_neg
    [TopologicalSpace G] [IsTopologicalAddGroup G] [BorelSpace G] [MeasurableAdd₂ G]
    [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] [μ.InnerRegularCompactLTTop]
    {A B S : Set G} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    (hS : NullMeasurableSet S μ) (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) (hB₀ : μ B ≠ 0) (hB₁ : μ B ≠ ∞)
    {K M : ℝ} (hSA : μ (S + -A) ≤ ENNReal.ofReal K * μ A)
    (hAB : μ (A + B) ≤ ENNReal.ofReal M * μ B) (n : ℕ) :
    ∃ T ⊆ S, MeasurableSet T ∧
      μ.real S / (2 * (2 * K) ^ ⌈256 * Real.exp 1 ^ 2 *
        (⌈max (1 : ℝ) (Real.log (2 * M))⌉₊ : ℝ) * (n + 1) ^ 2⌉₊) ≤ μ.real T ∧
      n • (-T + T) ⊆ -A + A + B + -B := by
  -- `Multiplicative G` has the same sets, products and measures as `G`, definitionally.
  obtain ⟨T, hTS, hT, hTμ, hTn⟩ := exists_subset_pow_subset_inv_mul_mul_mul_inv
    (G := Multiplicative G) (μ := μ) hA hB hS hA₀ hA₁ hB₀ hB₁ hSA hAB n
  exact ⟨T, hTS, hT, hTμ, (preimage_ofAdd_pow (T⁻¹ * T) n).symm.subset.trans hTn⟩

/-- **Iterated differences inside `-A + A + B + -B`, for dense sets.** Let `μ` be a probability
measure and let `A` and `B` have measure at least `α > 0`. For every `n` there is a measurable
`T ⊆ A` with `n • (-T + T) ⊆ -A + A + B + -B`, of measure at least
`exp (-4000 * (n + 1) ^ 2 * log (e / α) ^ 2)`. -/
theorem exists_subset_nsmul_subset_neg_add_add_add_neg_of_le_measureReal
    [TopologicalSpace G] [IsTopologicalAddGroup G] [BorelSpace G] [MeasurableAdd₂ G]
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] [μ.InnerRegularCompactLTTop]
    {A B : Set G} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ) {α : ℝ} (hα : 0 < α)
    (hαA : α ≤ μ.real A) (hαB : α ≤ μ.real B) (n : ℕ) :
    ∃ T ⊆ A, MeasurableSet T ∧
      Real.exp (-(4000 * (n + 1) ^ 2 * Real.log (Real.exp 1 / α) ^ 2)) ≤ μ.real T ∧
      n • (-T + T) ⊆ -A + A + B + -B := by
  -- `Multiplicative G` has the same sets, products and measures as `G`, definitionally.
  obtain ⟨T, hTA, hT, hTμ, hTn⟩ := exists_subset_pow_subset_inv_mul_mul_mul_inv_of_le_measureReal
    (G := Multiplicative G) (μ := μ) hA hB hα hαA hαB n
  exact ⟨T, hTA, hT, hTμ, (preimage_ofAdd_pow (T⁻¹ * T) n).symm.subset.trans hTn⟩

end Additive

attribute [to_additive existing]
  exists_subset_pow_subset_inv_mul_mul_mul_inv
attribute [to_additive existing]
  exists_subset_pow_subset_inv_mul_mul_mul_inv_of_le_measureReal

/-- **Iterated differences inside `2 • A - 2 • A`.** In an abelian group with an invariant
probability measure, let `A` have measure at least `α > 0`. For every `n` there is a measurable
`T ⊆ A` with `n • (T - T) ⊆ 2 • A - 2 • A`, of measure at least
`exp (-4000 * (n + 1) ^ 2 * log (e / α) ^ 2)`. -/
theorem exists_subset_nsmul_sub_subset_two_nsmul_sub_two_nsmul {G : Type*} {mG : MeasurableSpace G}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [BorelSpace G]
    [MeasurableAdd₂ G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    [μ.IsNegInvariant] [μ.InnerRegularCompactLTTop] {A : Set G} (hA : NullMeasurableSet A μ)
    {α : ℝ} (hα : 0 < α) (hαA : α ≤ μ.real A) (n : ℕ) :
    ∃ T ⊆ A, MeasurableSet T ∧
      Real.exp (-(4000 * (n + 1) ^ 2 * Real.log (Real.exp 1 / α) ^ 2)) ≤ μ.real T ∧
      n • (T - T) ⊆ 2 • A - 2 • A := by
  obtain ⟨T, hTA, hT, hTμ, hTn⟩ :=
    exists_subset_nsmul_subset_neg_add_add_add_neg_of_le_measureReal hA hA hα hαA hαA n
  refine ⟨T, hTA, hT, hTμ, ?_⟩
  have h : 2 • A - 2 • A = -A + A + A + -A := by
    rw [two_nsmul, sub_eq_add_neg, neg_add]; ac_rfl
  rwa [h, sub_eq_add_neg, add_comm T]

end MeasureTheory
