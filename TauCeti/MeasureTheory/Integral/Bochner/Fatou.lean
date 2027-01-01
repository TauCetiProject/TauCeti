/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.OuterMeasure.AE

/-!
# Fatou's lemma for real integrals

An almost everywhere limit along a countably generated filter of eventually nonnegative,
integrable functions whose integrals are frequently at most `D` is integrable, with integral
at most `D`. No dominating function is needed, so integrability of the limit is a conclusion.

## Main results

* `TauCeti.lintegral_ofReal_le_of_tendsto_of_integral_le`: the lower-integral bound.
* `TauCeti.integrable_of_tendsto_of_integral_le`: integrability of the limit.
* `TauCeti.integral_le_of_tendsto_of_integral_le`: the real-integral bound.
* `TauCeti.integrableOn_and_setIntegral_le_of_tendsto`: Fatou's lemma along domains. For
  nonnegative functions `Fᵢ` integrable on domains `Uᵢ` that eventually contain almost every point
  of `s`, with `∫_{Uᵢ} Fᵢ` frequently at most `D`, the limit on `s` is integrable on `s` with
  integral at most `D`.
* `TauCeti.ae_liminf_ofReal_eq_zero_of_frequently_integral_lt`: nonnegative functions whose
  integrals are frequently arbitrarily small have lower limit zero almost everywhere. No limit of
  the functions is assumed.
* `TauCeti.ae_frequently_lt_of_frequently_integral_lt`: hence, for each `ε > 0`, almost everywhere
  the values are frequently smaller than `ε`.
* `MeasureTheory.integrable_and_integral_le_of_forall_integral_min_le`: For a finite measure
  `π`, if `V` is a.e. strongly measurable and a.e. nonnegative and `∫ min (V y) N ∂π ≤ B` for
  every natural `N`, then `V` is integrable and `∫ V ∂π ≤ B`.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace TauCeti

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
  [l.IsCountablyGenerated] {F : ι → α → ℝ} {G : α → ℝ} {D : ℝ}

/-- Fatou's lemma for lower integrals: an almost everywhere limit along a countably generated
filter of eventually nonnegative, integrable real functions whose integrals are frequently at
most `D` has lower integral at most `ENNReal.ofReal D`. -/
theorem lintegral_ofReal_le_of_tendsto_of_integral_le (hF : ∀ᶠ i in l, Integrable (F i) μ)
    (hF₀ : ∀ᶠ i in l, 0 ≤ᵐ[μ] F i)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F i x) l (𝓝 (G x)))
    (hD : ∃ᶠ i in l, ∫ x, F i x ∂μ ≤ D) :
    ∫⁻ x, ENNReal.ofReal (G x) ∂μ ≤ ENNReal.ofReal D := by
  obtain ⟨u, hu, h⟩ := exists_seq_forall_of_frequently (hD.and_eventually (hF.and hF₀))
  calc ∫⁻ x, ENNReal.ofReal (G x) ∂μ
      = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (F (u n) x)) atTop ∂μ :=
        lintegral_congr_ae <| hlim.mono fun x hx ↦
          ((ENNReal.continuous_ofReal.tendsto _).comp (hx.comp hu)).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (F (u n) x) ∂μ) atTop :=
        lintegral_liminf_le' fun n ↦ (h n).2.1.aemeasurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal D := liminf_le_of_frequently_le' <| .of_forall fun n ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (h n).2.1 (h n).2.2]
        exact ENNReal.ofReal_le_ofReal (h n).1

/-- **Fatou's lemma for real integrals**, integrability: an almost everywhere limit along a
countably generated filter of eventually nonnegative, integrable functions whose integrals are
frequently at most `D` is integrable. -/
theorem integrable_of_tendsto_of_integral_le (hF : ∀ᶠ i in l, Integrable (F i) μ)
    (hF₀ : ∀ᶠ i in l, 0 ≤ᵐ[μ] F i)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F i x) l (𝓝 (G x)))
    (hD : ∃ᶠ i in l, ∫ x, F i x ∂μ ≤ D) : Integrable G μ := by
  have : l.NeBot := (frequently_true_iff_neBot l).1 (hD.mono fun _ _ ↦ trivial)
  obtain ⟨u, hu, hFu⟩ := exists_seq_forall_of_frequently hF.frequently
  exact ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hFu n).aestronglyMeasurable)
      (hlim.mono fun x hx ↦ hx.comp hu),
    (hasFiniteIntegral_iff_ofReal
      (ae_le_of_tendsto_of_tendsto_of_frequently
        (.of_forall fun _ ↦ tendsto_const_nhds) hlim hF₀.frequently)).2 <|
      (lintegral_ofReal_le_of_tendsto_of_integral_le hF hF₀ hlim hD).trans_lt
        ENNReal.ofReal_lt_top⟩

/-- **Fatou's lemma for real integrals**, integral bound: an almost everywhere limit along a
countably generated filter of eventually nonnegative, integrable functions whose integrals are
frequently at most `D` has integral at most `D`. -/
theorem integral_le_of_tendsto_of_integral_le (hF : ∀ᶠ i in l, Integrable (F i) μ)
    (hF₀ : ∀ᶠ i in l, 0 ≤ᵐ[μ] F i)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F i x) l (𝓝 (G x)))
    (hD : ∃ᶠ i in l, ∫ x, F i x ∂μ ≤ D) : ∫ x, G x ∂μ ≤ D := by
  have : l.NeBot := (frequently_true_iff_neBot l).1 (hD.mono fun _ _ ↦ trivial)
  obtain ⟨i, hiD, hi₀⟩ := (hD.and_eventually hF₀).exists
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_le_of_tendsto_of_tendsto_of_frequently
      (.of_forall fun _ ↦ tendsto_const_nhds) hlim hF₀.frequently)
    (integrable_of_tendsto_of_integral_le hF hF₀ hlim hD).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal ((integral_nonneg_of_ae hi₀).trans hiD)
    (lintegral_ofReal_le_of_tendsto_of_integral_le hF hF₀ hlim hD)

/-- **Fatou's lemma along domains.** Let `Fᵢ` be eventually almost everywhere nonnegative and
integrable on measurable sets `Uᵢ` along a countably generated filter, with `∫_{Uᵢ} Fᵢ` frequently
at most `D`, and let almost every point of `s` eventually lie in `Uᵢ`, with `Fᵢ` converging to `G`
there. Then `G` is integrable on `s` and `∫_s G ≤ D`. Nothing is assumed of `Fᵢ` off `Uᵢ`: this is
Fatou's lemma on `s` for the `Fᵢ` extended by zero off `Uᵢ`. -/
theorem integrableOn_and_setIntegral_le_of_tendsto {U : ι → Set α} {s : Set α}
    (hU : ∀ᶠ i in l, MeasurableSet (U i)) (hF : ∀ᶠ i in l, IntegrableOn (F i) (U i) μ)
    (hF₀ : ∀ᶠ i in l, 0 ≤ᵐ[μ.restrict (U i)] F i) (hD : ∃ᶠ i in l, ∫ x in U i, F i x ∂μ ≤ D)
    (hlim : ∀ᵐ x ∂μ.restrict s, (∀ᶠ i in l, x ∈ U i) ∧ Tendsto (fun i ↦ F i x) l (𝓝 (G x))) :
    IntegrableOn G s μ ∧ ∫ x in s, G x ∂μ ≤ D := by
  -- The functions `Fᵢ`, extended by zero off `Uᵢ`, are eventually integrable and nonnegative,
  -- converge to `G` almost everywhere on `s`, and frequently have integrals at most `D`.
  have hFU : ∀ᶠ i in l, Integrable ((U i).indicator (F i)) μ ∧ 0 ≤ᵐ[μ] (U i).indicator (F i) :=
    (hU.and (hF.and hF₀)).mono fun i ⟨hUi, hFi, hF₀i⟩ ↦ ⟨hFi.integrable_indicator hUi,
      ((ae_restrict_iff' hUi).1 hF₀i).mono fun _ ↦ Set.indicator_apply_nonneg⟩
  have hlim' : ∀ᵐ x ∂μ.restrict s, Tendsto (fun i ↦ (U i).indicator (F i) x) l (𝓝 (G x)) :=
    hlim.mono fun x ⟨hxU, hx⟩ ↦ hx.congr' (hxU.mono fun _ hi ↦ (Set.indicator_of_mem hi _).symm)
  have hD' : ∃ᶠ i in l, ∫ x in s, (U i).indicator (F i) x ∂μ ≤ D :=
    (hD.and_eventually (hU.and hFU)).mono fun i ⟨hDi, hUi, hFi, hF₀i⟩ ↦
      (setIntegral_le_integral hFi hF₀i).trans ((integral_indicator hUi).trans_le hDi)
  have hFs := hFU.mono fun _ hi ↦ hi.1.restrict (s := s)
  have hF₀s := hFU.mono fun _ hi ↦ ae_restrict_of_ae (s := s) hi.2
  exact ⟨integrable_of_tendsto_of_integral_le hFs hF₀s hlim' hD',
    integral_le_of_tendsto_of_integral_le hFs hF₀s hlim' hD'⟩

/-- If eventually nonnegative, integrable functions have integrals which are frequently smaller than
any `ε > 0` along a countably generated filter, then their lower limit is zero almost everywhere. -/
theorem ae_liminf_ofReal_eq_zero_of_frequently_integral_lt (hF : ∀ᶠ i in l, Integrable (F i) μ)
    (hF₀ : ∀ᶠ i in l, 0 ≤ᵐ[μ] F i) (h : ∀ ε > 0, ∃ᶠ i in l, ∫ x, F i x ∂μ < ε) :
    ∀ᵐ x ∂μ, liminf (fun i ↦ ENNReal.ofReal (F i x)) l = 0 := by
  -- Along a sequence `u` tending to `l` the integrals tend to zero, and Fatou's lemma applies.
  obtain ⟨B, hB⟩ := l.exists_antitone_basis
  choose u hu hFu hF₀u huB using fun n : ℕ ↦
    ((h (1 / (n + 1)) Nat.one_div_pos_of_nat).and_eventually
      (hF.and (hF₀.and (hB.mem n)))).exists
  have hm (n : ℕ) : AEMeasurable (fun x ↦ ENNReal.ofReal (F (u n) x)) μ :=
    (hFu n).aemeasurable.ennreal_ofReal
  have hlim : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (F (u n) x) ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun _ ↦ zero_le) fun n ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hFu n) (hF₀u n)]
    exact ENNReal.ofReal_le_ofReal (hu n).le
  have hzero := (lintegral_eq_zero_iff' (.liminf hm)).1
    (le_antisymm ((lintegral_liminf_le' hm).trans_eq hlim.liminf_eq) zero_le)
  filter_upwards [hzero] with x hx
  exact le_antisymm ((liminf_le_liminf_of_le (hB.tendsto huB)).trans_eq hx) zero_le

/-- If eventually nonnegative, integrable functions have integrals which are frequently smaller than
any `δ > 0` along a countably generated filter, then for each `ε > 0`, at almost every point, their
values are frequently smaller than `ε`. -/
theorem ae_frequently_lt_of_frequently_integral_lt {α ι : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {l : Filter ι} [l.IsCountablyGenerated] {F : ι → α → ℝ}
    (hF : ∀ᶠ i in l, Integrable (F i) μ) (hF₀ : ∀ᶠ i in l, 0 ≤ᵐ[μ] F i)
    (h : ∀ δ > 0, ∃ᶠ i in l, ∫ x, F i x ∂μ < δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∃ᶠ i in l, F i x < ε := by
  filter_upwards [ae_liminf_ofReal_eq_zero_of_frequently_integral_lt hF hF₀ h] with x hx
  exact (frequently_lt_of_liminf_lt (by isBoundedDefault)
    (hx.trans_lt (ENNReal.ofReal_pos.2 hε))).mono fun _ ↦ (ENNReal.ofReal_lt_ofReal_iff hε).1

end TauCeti

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

public section

namespace MeasureTheory

variable {E : Type*} [MeasurableSpace E]

/-- For a finite measure `π`, if `V` is a.e. strongly measurable and a.e. nonnegative, and
`∫ min (V y) N ∂π ≤ B` for every natural `N`, then `V` is integrable and `∫ V ∂π ≤ B`. -/
theorem integrable_and_integral_le_of_forall_integral_min_le {π : Measure E} [IsFiniteMeasure π]
    {V : E → ℝ} (hV : AEStronglyMeasurable V π) (hV0 : ∀ᵐ x ∂π, 0 ≤ V x) {B : ℝ}
    (hminV : ∀ N : ℕ, ∫ y, min (V y) (N : ℝ) ∂π ≤ B) :
    Integrable V π ∧ ∫ y, V y ∂π ≤ B := by
  have hF : ∀ᶠ N : ℕ in atTop, Integrable (fun y ↦ min (V y) (N : ℝ)) π :=
    .of_forall fun N ↦ Integrable.of_mem_Icc (0 : ℝ) N (hV.aemeasurable.min aemeasurable_const)
      (hV0.mono fun _ hy ↦ ⟨le_min hy (Nat.cast_nonneg N), min_le_right _ _⟩)
  have hF₀ : ∀ᶠ N : ℕ in atTop, 0 ≤ᵐ[π] fun y ↦ min (V y) (N : ℝ) :=
    .of_forall fun _ ↦ hV0.mono fun _ hy ↦ le_min hy (Nat.cast_nonneg _)
  have hlim : ∀ᵐ y ∂π, Tendsto (fun N : ℕ ↦ min (V y) (N : ℝ)) atTop (𝓝 (V y)) :=
    ae_of_all _ fun y ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ge_atTop ⌈V y⌉₊] with N hN
      exact (min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hN))).symm
  have hD : ∃ᶠ N : ℕ in atTop, ∫ y, min (V y) (N : ℝ) ∂π ≤ B := .of_forall hminV
  exact ⟨TauCeti.integrable_of_tendsto_of_integral_le hF hF₀ hlim hD,
    TauCeti.integral_le_of_tendsto_of_integral_le hF hF₀ hlim hD⟩

end MeasureTheory

end

end
