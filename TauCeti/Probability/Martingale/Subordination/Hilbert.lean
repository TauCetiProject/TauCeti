/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Burkholder.Measurability
public import TauCeti.Analysis.SpecialFunctions.Pow.Burkholder.Integrability
public import TauCeti.Probability.Martingale.Difference.Hilbert
public import TauCeti.Probability.Martingale.OnCover
import TauCeti.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Subordination
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Differential subordination of Hilbert-valued martingales

Domination of the initial norm and of every jump norm through a finite horizon implies
the terminal Lᵖ comparison with coefficient `max p (Real.conjExponent p) - 1`.
The two martingales may take values in different Hilbert spaces, and their ranges need
not be finite. The terminal estimate also allows infinite Lᵖ seminorms.
No sigma-finiteness assumption is needed for ordinary martingales. The version for
martingales on a cover assumes a sigma-finite initial conditioning level and also allows
levels outside L¹ on infinite measure spaces.

The expected radial Burkholder function decreases at each step. Its affine supporting
vectors are localized on increasing past-measurable sets where they are bounded;
martingale cancellation then applies, and integrability of the radial function allows
passage to the whole space. No integrability assumption on the supporting vectors is needed.
The pointwise input is `TauCeti.burkholderU_add_le`; the bounded pairings cancel by
`MeasureTheory.Martingale.integrable_inner_increment_and_integral_eq_zero`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 344–353.
* D. L. Burkholder, *Sharp inequalities for martingales and stochastic integrals*,
  Astérisque 157–158 (1988), pp. 75–94.
* The Tau Ceti contributors, [Earlier simple-martingale formalization][earlier], source of
  the integrated affine support argument, adapted here to ordinary paths and finite-horizon
  hypotheses.

[earlier]: https://github.com/TauCetiProject/TauCeti/pull/58935
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory.Martingale

open TauCeti

variable {Ω H K : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

section Increment

variable {ι : Type*} [Preorder ι] {F : Filtration ι m} {f : ι → Ω → H} {g : ι → Ω → K}

private theorem setIntegral_burkholderU_le_of_bounded_support
    (hf : Martingale f F μ) (hg : Martingale g F μ) {p : ℝ} (hp : 1 < p)
    {i j : ι} (hij : i ≤ j) [SigmaFinite (μ.trim (F.le i))]
    (hUi : Integrable (fun ω ↦ burkholderU p ‖f i ω‖ ‖g i ω‖) μ)
    (hUj : Integrable (fun ω ↦ burkholderU p ‖f j ω‖ ‖g j ω‖) μ)
    (hsub : ∀ᵐ ω ∂μ, ‖g j ω - g i ω‖ ≤ ‖f j ω - f i ω‖)
    {s : Set Ω} (hs : MeasurableSet[F i] s) {B : ℝ} (hB : 0 ≤ B)
    (hsB : ∀ ω ∈ s, ‖burkholderSlope p (f i ω) (g i ω)‖ ≤ B) :
    ∫ ω in s, burkholderU p ‖f j ω‖ ‖g j ω‖ ∂μ ≤
      ∫ ω in s, burkholderU p ‖f i ω‖ ‖g i ω‖ ∂μ := by
  let S := s.indicator (fun ω ↦ burkholderSlope p (f i ω) (g i ω))
  have hSm : StronglyMeasurable[F i] S :=
    ((hf.stronglyAdapted i).burkholderSlope (hg.stronglyAdapted i) p).indicator hs
  have hStop : MemLp S ∞ μ := memLp_top_of_bound
    (hSm.mono (F.le i)).aestronglyMeasurable B (.of_forall fun ω ↦ by
      by_cases hω : ω ∈ s
      · simpa only [S, indicator_of_mem hω] using hsB ω hω
      · simp [S, hω, hB])
  obtain ⟨hleft, hzF⟩ := hf.integrable_inner_increment_and_integral_eq_zero hij
    hSm.fst.aestronglyMeasurable hStop.fst
  obtain ⟨hright, hzG⟩ := hg.integrable_inner_increment_and_integral_eq_zero hij
    hSm.snd.aestronglyMeasurable hStop.snd
  have hle := integral_mono_ae (hUj.indicator (F.le i s hs))
    (((hUi.indicator (F.le i s hs)).add hleft).add hright) (hsub.mono fun ω hω ↦ by
      by_cases hωs : ω ∈ s
      · simpa only [indicator_of_mem hωs, S, Pi.add_apply, add_sub_cancel] using
          burkholderU_add_le hp (f i ω) (f j ω - f i ω) (g i ω) (g j ω - g i ω) hω
      · simp [S, hωs])
  rw [integral_add' ((hUi.indicator (F.le i s hs)).add hleft) hright,
    integral_add' (hUi.indicator (F.le i s hs)) hleft, hzF, hzG, add_zero,
    add_zero, integral_indicator (F.le i s hs), integral_indicator (F.le i s hs)] at hle
  exact hle

/-- The expected radial Burkholder function decreases across any subordinate Hilbert
martingale increment whose later values belong to Lᵖ. The time index may be any preorder.
For p > 1, no boundedness, finite-range or sigma-finiteness assumption is needed. -/
theorem integral_burkholderU_le_of_subordinate_increment
    (hf : Martingale f F μ) (hg : Martingale g F μ) {p : ℝ} (hp : 1 < p)
    {i j : ι} (hij : i ≤ j)
    (hfj : MemLp (f j) (.ofReal p) μ) (hgj : MemLp (g j) (.ofReal p) μ)
    (hsub : ∀ᵐ ω ∂μ, ‖g j ω - g i ω‖ ≤ ‖f j ω - f i ω‖) :
    ∫ ω, burkholderU p ‖f j ω‖ ‖g j ω‖ ∂μ ≤
      ∫ ω, burkholderU p ‖f i ω‖ ‖g i ω‖ ∂μ := by
  by_cases hσ : SigmaFinite (μ.trim (F.le i))
  · let s (n : ℕ) := {ω | ‖burkholderSlope p (f i ω) (g i ω)‖ ≤ (n : ℝ)}
    have hs (n : ℕ) : MeasurableSet[F i] (s n) :=
      measurableSet_le ((hf.stronglyAdapted i).burkholderSlope
        (hg.stronglyAdapted i) p).norm.measurable measurable_const
    have hc : AECover μ atTop s := ⟨.of_forall fun ω ↦
      tendsto_natCast_atTop_atTop.eventually_ge_atTop
        ‖burkholderSlope p (f i ω) (g i ω)‖, fun n ↦ F.le i _ (hs n)⟩
    have hUi := (hf.memLp_of_le hij (ENNReal.one_le_ofReal.mpr hp.le) hfj).integrable_burkholderU
      hp.le (hg.memLp_of_le hij (ENNReal.one_le_ofReal.mpr hp.le) hgj)
    have hUj := hfj.integrable_burkholderU hp.le hgj
    exact le_of_tendsto_of_tendsto (hc.integral_tendsto_of_countably_generated hUj)
      (hc.integral_tendsto_of_countably_generated hUi) (.of_forall fun n ↦
      hf.setIntegral_burkholderU_le_of_bounded_support hg hp hij hUi hUj hsub (hs n)
        (Nat.cast_nonneg n) (fun _ hω ↦ hω))
  · have hzeroF := hf.ae_eq_zero_of_not_sigmaFinite hσ
    have hzeroG := hg.ae_eq_zero_of_not_sigmaFinite hσ
    have hUi : (fun ω ↦ burkholderU p ‖f i ω‖ ‖g i ω‖) =ᵐ[μ] 0 := by
      filter_upwards [hzeroF, hzeroG] with ω hfω hgω
      simp [hfω, hgω]
    rw [integral_congr_ae hUi]
    simp only [Pi.zero_apply, integral_zero]
    apply integral_nonpos_of_ae
    filter_upwards [hsub, hzeroF, hzeroG] with ω hω hfω hgω
    simp only [hfω, hgω, Pi.zero_apply, sub_zero] at hω
    exact burkholderU_nonpos hp (norm_nonneg _) (norm_nonneg _) hω

end Increment

variable {F : Filtration ℕ m} {f : ℕ → Ω → H} {g : ℕ → Ω → K}

/-- Along Hilbert-valued martingales with subordinate jumps through `n`, the expected
radial Burkholder function at `n` is at most its initial expectation. Both terminal
values belong to Lᵖ with p > 1; the conditioning measures need not be sigma-finite. -/
theorem integral_burkholderU_le_initial_of_subordinate_increments
    (hf : Martingale f F μ) (hg : Martingale g F μ) {p : ℝ} (hp : 1 < p) {n : ℕ}
    (hfn : MemLp (f n) (.ofReal p) μ) (hgn : MemLp (g n) (.ofReal p) μ)
    (hsub : ∀ j < n, ∀ᵐ ω ∂μ, ‖g (j + 1) ω - g j ω‖ ≤ ‖f (j + 1) ω - f j ω‖) :
    ∫ ω, burkholderU p ‖f n ω‖ ‖g n ω‖ ∂μ ≤
      ∫ ω, burkholderU p ‖f 0 ω‖ ‖g 0 ω‖ ∂μ := by
  have hp₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  have hanti : AntitoneOn (fun j ↦ ∫ ω, burkholderU p ‖f j ω‖ ‖g j ω‖ ∂μ) (Iic n) :=
    antitoneOn_of_succ_le ordConnected_Iic fun j _ _ hj ↦ by
      have hjn : j + 1 ≤ n := hj
      exact hf.integral_burkholderU_le_of_subordinate_increment hg hp j.le_succ
        (hf.memLp_of_le hjn hp₁ hfn) (hg.memLp_of_le hjn hp₁ hgn) (hsub j (by omega))
  exact hanti (by simp) (by simp) (Nat.zero_le n)

/-- For Hilbert-valued martingales, initial norm domination and subordinate jumps give
the terminal Lᵖ estimate with coefficient `max p (Real.conjExponent p) - 1` for p > 1.
The seminorms may be infinite. The ambient measure may be infinite, and the conditioning
measures need not be sigma-finite. -/
theorem eLpNorm_le_of_differential_subordination
    (hf : Martingale f F μ) (hg : Martingale g F μ)
    {p : ℝ} (hp : 1 < p) {n : ℕ}
    (h₀ : ∀ᵐ ω ∂μ, ‖g 0 ω‖ ≤ ‖f 0 ω‖)
    (hsub : ∀ j < n, ∀ᵐ ω ∂μ, ‖g (j + 1) ω - g j ω‖ ≤ ‖f (j + 1) ω - f j ω‖) :
    eLpNorm (g n) (.ofReal p) μ ≤
      .ofReal (max p (Real.conjExponent p) - 1) * eLpNorm (f n) (.ofReal p) μ := by
  by_cases htop : eLpNorm (f n) (.ofReal p) μ = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (sub_pos.mpr (lt_max_of_lt_left hp))).ne']
    exact le_top
  have hL : MemLp (f n) (.ofReal p) μ :=
    (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp))).2
      (lt_top_iff_ne_top.mpr htop)
  have hp₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  have hfm (j : ℕ) (hj : j ≤ n) := hf.memLp_of_le hj hp₁ hL
  have hgm₀ := (hfm 0 (Nat.zero_le n)).of_le
    (hg.integrable 0).aestronglyMeasurable h₀
  have hgm (j : ℕ) (hj : j ≤ n) : MemLp (g j) (.ofReal p) μ :=
    TauCeti.memLp_of_dominated_succ (Nat.zero_le j)
      (fun k _ hk ↦ hfm k (hk.trans hj))
      (fun k _ _ ↦ ((hg.integrable (k + 1)).sub (hg.integrable k)).aestronglyMeasurable)
      hgm₀ (fun k _ hk ↦ hsub k (lt_of_lt_of_le (Nat.lt_of_succ_le hk) hj))
  have hgn := hgm n le_rfl
  have hnonpos := (hf.integral_burkholderU_le_initial_of_subordinate_increments
    hg hp hL hgn hsub).trans
    (integral_nonpos_of_ae (h₀.mono fun ω hω ↦
      burkholderU_nonpos hp (norm_nonneg _) (norm_nonneg _) hω))
  let C : ℝ≥0 := .mk (max p (Real.conjExponent p) - 1)
    (sub_nonneg.mpr (le_max_of_le_left hp.le))
  have hnorm := hL.eLpNorm_le_mul_of_ae_le_majorant_of_integral_nonpos
    (hg.integrable n).aestronglyMeasurable ENNReal.ofReal_ne_top (C := C)
    (hL.integrable_burkholderU hp.le hgn)
    (.of_forall fun ω ↦ by
      simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ p), C, NNReal.coe_mk] using
        rpow_sub_mul_rpow_le_burkholderU hp (norm_nonneg (f n ω)) (norm_nonneg (g n ω)))
    hnonpos
  simpa only [ENNReal.coe_nnreal_eq, C, NNReal.coe_mk] using hnorm

end MeasureTheory.Martingale

namespace TauCeti.MartingaleOnCover

variable {Ω H K : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {F : Filtration ℕ m} {f : ℕ → Ω → H} {g : ℕ → Ω → K}

/-- Differential subordination for Hilbert-valued martingales on a cover, including
infinite measures and Lᵖ levels outside L¹. Domination of the initial norm and of the
jump norms through `n` gives the coefficient `max p (Real.conjExponent p) - 1`. -/
theorem eLpNorm_le_of_differential_subordination
    (hf : MartingaleOnCover f F μ) (hg : MartingaleOnCover g F μ)
    [SigmaFinite (μ.trim (F.le 0))] {p : ℝ} (hp : 1 < p) {n : ℕ}
    (h₀ : ∀ᵐ ω ∂μ, ‖g 0 ω‖ ≤ ‖f 0 ω‖)
    (hsub : ∀ j < n, ∀ᵐ ω ∂μ, ‖g (j + 1) ω - g j ω‖ ≤ ‖f (j + 1) ω - f j ω‖) :
    eLpNorm (g n) (.ofReal p) μ ≤
      .ofReal (max p (Real.conjExponent p) - 1) * eLpNorm (f n) (.ofReal p) μ := by
  by_cases htop : eLpNorm (f n) (.ofReal p) μ = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (sub_pos.mpr (lt_max_of_lt_left hp))).ne']
    exact le_top
  have hL : MemLp (f n) (.ofReal p) μ :=
    (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp))).2
      (lt_top_iff_ne_top.mpr htop)
  let : SigmaFiniteFiltration μ F := ⟨fun j ↦
    sigmaFiniteTrim_mono (F.le j) (F.mono (Nat.zero_le j))⟩
  have hp₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  have hfm (j : ℕ) (hj : j ≤ n) := hf.memLp_of_le hj hp₁ hL
  have hgm₀ := (hfm 0 (Nat.zero_le n)).of_le
    ((hg.stronglyAdapted 0).mono (F.le 0)).aestronglyMeasurable h₀
  have hgm (j : ℕ) (hj : j ≤ n) :=
    hf.memLp_of_dominated_succ hg (Nat.zero_le j) hp₁ (hfm j hj) hgm₀
      (fun k _ hk ↦ hsub k (lt_of_lt_of_le (Nat.lt_of_succ_le hk) hj))
  let A := spanningSets (μ.trim (F.le 0))
  have hA (k : ℕ) : MeasurableSet[F 0] (A k) := measurableSet_spanningSets _ k
  apply eLpNorm_le_of_forall_eLpNorm_indicator_le
    ((hg.stronglyAdapted n).mono (F.le n)).aestronglyMeasurable (fun k ↦ F.le 0 _ (hA k))
  · intro k
    have : IsFiniteMeasure (μ.restrict (A k)) :=
      ⟨by simpa using measure_spanningSets_trim_lt_top (F.le 0) μ k⟩
    let t (j : ℕ) := min j n
    have ht : Monotone t := monotone_id.min monotone_const
    have hAm (j : ℕ) : MeasurableSet[(F.comp ht) j] (A k) := by
      rw [Filtration.comp_apply]
      exact F.mono (Nat.zero_le (t j)) _ (hA k)
    have hfr := (hf.comp ht).restrict hAm
    have hgr := (hg.comp ht).restrict hAm
    have hford := (martingaleOnCover_iff (fun j ↦
      ((hfm (t j) (min_le_right j n)).restrict (A k)).integrable hp₁)).mp hfr
    have hgord := (martingaleOnCover_iff (fun j ↦
      ((hgm (t j) (min_le_right j n)).restrict (A k)).integrable hp₁)).mp hgr
    have htest := hford.eLpNorm_le_of_differential_subordination hgord hp (n := n)
      (by simpa only [t, zero_min] using ae_restrict_of_ae h₀)
      (fun j hj ↦ by simpa only [t, Nat.min_eq_left (by omega : j + 1 ≤ n),
        Nat.min_eq_left (by omega : j ≤ n)] using ae_restrict_of_ae (hsub j hj))
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (F.le 0 _ (hA k)).nullMeasurableSet]
    simp only [t, Nat.min_self] at htest
    exact htest.trans (mul_le_mul' le_rfl
      (eLpNorm_mono_measure (f n) Measure.restrict_le_self))
  · exact .of_forall fun ω _ ↦ eventually_mem_spanningSets (μ.trim (F.le 0)) ω

end TauCeti.MartingaleOnCover
