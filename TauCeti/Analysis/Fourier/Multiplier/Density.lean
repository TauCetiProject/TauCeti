/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import TauCeti.Analysis.Fourier.TestFunctionDensity
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Integral.Bochner.OperatorField

/-!
# Testing Fourier multiplier estimates on Schwartz data and test functions

For an essentially bounded, operator-norm Bochner measurable symbol, an estimate on Schwartz
frequency data extends to every integrable datum whose inverse transform lies in `Lᵖ`, for
`1 ≤ p < ∞`. Joint density controls the frequency data in `L¹` and their inverse transforms in
`Lᵖ`; continuity of the inverse Fourier integral and Fatou's lemma pass the estimate to the limit.

For an arbitrary Fourier symbol, which need only have strongly measurable fixed-vector orbits, an
estimate on smooth compactly supported spatial inputs extends in the same way
(`TauCeti.eLpNorm_fourierInv_clm_apply_le_of_forall_hasCompactSupport`). Here the essential
symbol bound controls the inverse transforms pointwise by the `L¹` distance of the data.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§5.2–5.3.
-/

public section

open MeasureTheory ContinuousLinearMap Filter
open scoped ENNReal NNReal FourierTransform SchwartzMap Topology

namespace TauCeti

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- An estimate on Schwartz frequency data extends to the full inverse Fourier core. -/
theorem eLpNorm_fourierInv_clm_apply_le_of_forall_schwartzMap {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {m : V → X →L[ℂ] Y}
    (hm : AEStronglyMeasurable m) {B : ℝ} (hb : ∀ᵐ ξ, ‖m ξ‖ ≤ B) {C : ℝ≥0}
    (hS : ∀ s : 𝓢(V, X), eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (s ξ))) p volume ≤
      (C : ℝ≥0∞) * eLpNorm (𝓕⁻ (s : V → X)) p volume)
    {v : V → X} (hv : Integrable v) (hvp : MemLp (𝓕⁻ v) p volume) :
    eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (v ξ))) p volume ≤ (C : ℝ≥0∞) * eLpNorm (𝓕⁻ v) p volume := by
  obtain ⟨s, h1, hpv⟩ := hv.exists_schwartzMap_tendsto_eLpNorm_sub_and_fourierInv_sub hp hvp
  have hmTop : MemLp m ∞ := memLp_top_of_bound hm B hb
  have hdata (f : V → X) (hf : Integrable f) : Integrable (fun ξ ↦ m ξ (f ξ)) :=
    hf.clm_apply_of_forall
      (fun x ↦ (ContinuousLinearMap.apply ℂ Y x).continuous.comp_aestronglyMeasurable hm) hb
  have hD := (ContinuousLinearMap.id ℂ (X →L[ℂ] Y)).tendsto_eLpNorm_bilin_sub
    (p := ∞) (q := 1) (r := 1) (f := fun _ : ℕ ↦ m)
    (g := fun n ↦ (s n : V → X)) hmTop (memLp_one_iff_integrable.2 hv)
    (by simp) h1
  have hL := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
    (fun n ↦ memLp_one_iff_integrable.2 (hdata _ (s n).integrable)) _
    (memLp_one_iff_integrable.2 (hdata v hv))).2 hD
  have hF := (Real.Lp.fourierTransformInvCLM V Y).continuous.tendsto _ |>.comp hL
  have hpoint (x : V) : Tendsto (fun n ↦ 𝓕⁻ (fun ξ ↦ m ξ (s n ξ)) x) atTop
      (𝓝 (𝓕⁻ (fun ξ ↦ m ξ (v ξ)) x)) := by
    simpa only [Function.comp_def, Real.Lp.fourierTransformInvCLM_apply,
      Real.Lp.fourierTransformInv_toLp]
      using (continuous_eval_const x).tendsto _ |>.comp hF
  have hnorm : Tendsto (fun n ↦ eLpNorm (𝓕⁻ (s n : V → X)) p volume) atTop
      (𝓝 (eLpNorm (𝓕⁻ v) p volume)) := by
    have ht := tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := (0 : V → X))
      (by simpa only [eLpNorm_sub_comm] using hpv)
    simpa only [sub_zero] using ht
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n ↦ (hdata _ (s n).integrable).continuous_fourierInv.aestronglyMeasurable) _
    (hdata v hv).continuous_fourierInv.aestronglyMeasurable (.of_forall hpoint)).trans
      ((liminf_le_liminf (.of_forall fun n ↦ hS (s n))).trans_eq
        (ENNReal.Tendsto.const_mul hnorm (.inr ENNReal.coe_ne_top)).liminf_eq)

/-- An estimate on smooth compactly supported spatial inputs extends to the full inverse Fourier
core. The symbol need only be a Fourier symbol: its fixed-vector orbits are strongly measurable,
but it need not be Bochner measurable in operator norm. -/
theorem eLpNorm_fourierInv_clm_apply_le_of_forall_hasCompactSupport {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {m : V → X →L[ℂ] Y} (hm : IsFourierSymbol volume m) {C : ℝ≥0}
    (hφ : ∀ φ : V → X, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      eLpNorm (𝓕⁻ fun ξ ↦ m ξ (𝓕 φ ξ)) p volume ≤ C * eLpNorm φ p volume)
    {v : V → X} (hv : Integrable v) (hvp : MemLp (𝓕⁻ v) p volume) :
    eLpNorm (𝓕⁻ fun ξ ↦ m ξ (v ξ)) p volume ≤ C * eLpNorm (𝓕⁻ v) p volume := by
  obtain ⟨B, hB⟩ := (isFourierSymbol_iff.1 hm).1
  -- Approximate the datum jointly by transforms of test functions.
  have happrox (j : ℕ) : ∃ φ : V → X, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      eLpNorm (v - 𝓕 φ) 1 volume + eLpNorm (𝓕⁻ v - φ) p volume < (j + 1 : ℝ≥0∞)⁻¹ :=
    hv.exists_contDiff_hasCompactSupport_eLpNorm_sub_fourier_add_eLpNorm_fourierInv_sub_lt hp
      hvp (by simp)
  choose φ hφd hφc hφε using happrox
  have hjlim : Tendsto (fun j : ℕ ↦ (j + 1 : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun j ↦ eLpNorm (v - 𝓕 (φ j)) 1 volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hjlim (fun _ ↦ bot_le)
      fun j ↦ le_self_add.trans (hφε j).le
  have hpv : Tendsto (fun j ↦ eLpNorm (𝓕⁻ v - φ j) p volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hjlim (fun _ ↦ bot_le)
      fun j ↦ le_add_self.trans (hφε j).le
  have hFφ (j : ℕ) : Integrable (𝓕 (φ j)) := by
    have hψ : ⇑((hφc j).toSchwartzMap (hφd j)) = φ j := funext ((hφc j).toSchwartzMap_toFun _)
    rw [← hψ, ← SchwartzMap.fourier_coe]
    exact (𝓕 ((hφc j).toSchwartzMap (hφd j)) : 𝓢(V, X)).integrable
  -- The outputs converge pointwise, since the data converge in `L¹`.
  have hpt (x : V) : Tendsto (fun j ↦ 𝓕⁻ (fun ξ ↦ m ξ (𝓕 (φ j) ξ)) x) atTop
      (𝓝 (𝓕⁻ (fun ξ ↦ m ξ (v ξ)) x)) := by
    rw [tendsto_iff_edist_tendsto_0]
    have hBl := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.ofReal_ne_top (r := max B 0)))
    rw [mul_zero] at hBl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBl (fun _ ↦ bot_le)
      fun j ↦ ?_
    have hsub : (fun ξ ↦ m ξ (𝓕 (φ j) ξ)) - (fun ξ ↦ m ξ (v ξ)) =
        fun ξ ↦ m ξ ((𝓕 (φ j) - v) ξ) := funext fun ξ ↦ by simp
    rw [eDist_eq_eNorm_sub, ← Pi.sub_apply (𝓕⁻ _),
      ← (hm.integrable_apply (hFφ j)).fourierInv_sub (hm.integrable_apply hv), hsub,
      eLpNorm_sub_comm, eLpNorm_one_eq_lintegral_eNorm ((hFφ j).sub hv).aestronglyMeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (Real.enorm_fourierInv_le_lintegral_enorm _ x).trans (lintegral_mono_ae ?_)
    filter_upwards [hB] with ξ hξ
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal ((m ξ).le_of_opNorm_le (hξ.trans (le_max_left _ _)) _)
  have hnorm : Tendsto (fun j ↦ eLpNorm (φ j) p volume) atTop (𝓝 (eLpNorm (𝓕⁻ v) p volume)) := by
    simpa only [sub_zero] using
      tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := (0 : V → X)) hpv
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun j ↦ (hm.integrable_apply (hFφ j)).continuous_fourierInv.aestronglyMeasurable) _
    (hm.integrable_apply hv).continuous_fourierInv.aestronglyMeasurable (.of_forall hpt)).trans
      ((liminf_le_liminf (.of_forall fun j ↦ hφ _ (hφd j) (hφc j))).trans_eq
        (ENNReal.Tendsto.const_mul hnorm (.inr ENNReal.coe_ne_top)).liminf_eq)

end TauCeti
