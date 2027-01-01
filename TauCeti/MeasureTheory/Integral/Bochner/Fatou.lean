/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.OuterMeasure.AE
import TauCeti.Topology.Instances.ENNReal

/-!
# Fatou's lemma for real integrals

An almost everywhere limit along a countably generated filter of eventually nonnegative,
integrable functions whose integrals are frequently at most `D` is integrable, with integral
at most `D`. No dominating function is needed, so integrability of the limit is a conclusion.

The file also contains the equality case of the reverse Fatou lemma, for integrable functions
dominated by integrable functions which converge almost everywhere to an integrable limit.

## Main results

* `TauCeti.lintegral_ofReal_le_of_tendsto_of_integral_le`: the lower-integral bound.
* `TauCeti.integrable_of_tendsto_of_integral_le`: integrability of the limit.
* `TauCeti.integral_le_of_tendsto_of_integral_le`: the real-integral bound.
* `TauCeti.integrableOn_and_setIntegral_le_of_tendsto`: Fatou's lemma along domains. For
  nonnegative functions `Fᵢ` integrable on domains `Uᵢ` that eventually contain almost every point
  of `s`, with `∫_{Uᵢ} Fᵢ` frequently at most `D`, the limit on `s` is integrable on `s` with
  integral at most `D`.
* `TauCeti.ae_limsup_eq_of_tendsto_integral`: let `uᵢ ≤ vᵢ` be eventually integrable along a
  countably generated filter, and let `vᵢ` converge almost everywhere to an integrable `g`, with
  `∫ vᵢ → ∫ g`. If `limsup uᵢ ≤ f` almost everywhere for an integrable `f`, then convergence of
  `∫ uᵢ` to `∫ f` forces `limsup uᵢ = f` almost everywhere.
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

/-- **The equality case of the reverse Fatou lemma.** Along a countably generated filter, let
`uᵢ ≤ vᵢ` be eventually integrable, let `vᵢ` converge almost everywhere to `g`, and suppose that
`limsup uᵢ ≤ f` almost everywhere, in the sense that `uᵢ` is eventually below each number above `f`.
If `∫ uᵢ → ∫ f` and `∫ vᵢ → ∫ g`, with `f` and `g` integrable, then `limsup uᵢ = f` almost
everywhere. -/
theorem ae_limsup_eq_of_tendsto_integral [l.NeBot] {u v : ι → α → ℝ} {f g : α → ℝ}
    (hu : ∀ᶠ i in l, Integrable (u i) μ) (hv : ∀ᶠ i in l, Integrable (v i) μ)
    (hf : Integrable f μ) (hg : Integrable g μ) (huv : ∀ᶠ i in l, u i ≤ᵐ[μ] v i)
    (hvg : ∀ᵐ a ∂μ, Tendsto (fun i ↦ v i a) l (𝓝 (g a)))
    (huf : ∀ᵐ a ∂μ, ∀ c > f a, ∀ᶠ i in l, u i a < c)
    (hiu : Tendsto (fun i ↦ ∫ a, u i a ∂μ) l (𝓝 (∫ a, f a ∂μ)))
    (hiv : Tendsto (fun i ↦ ∫ a, v i a ∂μ) l (𝓝 (∫ a, g a ∂μ))) :
    ∀ᵐ a ∂μ, limsup (fun i ↦ u i a) l = f a := by
  -- Work along a sequence `s` tending to `l` on which the eventual hypotheses always hold.
  obtain ⟨s, hs, hsuv⟩ := exists_seq_forall_of_frequently (hu.and (hv.and huv)).frequently
  have hvu (n : ℕ) : Integrable (fun a ↦ v (s n) a - u (s n) a) μ := (hsuv n).2.1.sub (hsuv n).1
  have hgf : Integrable (fun a ↦ g a - f a) μ := hg.sub hf
  -- Fatou's lemma for the nonnegative differences `v (s n) - u (s n)`.
  have hfatou : ∫⁻ a, liminf (fun n ↦ ENNReal.ofReal (v (s n) a - u (s n) a)) atTop ∂μ
      ≤ ENNReal.ofReal (∫ a, (g a - f a) ∂μ) := by
    refine (lintegral_liminf_le' fun n ↦ (hvu n).aemeasurable.ennreal_ofReal).trans_eq ?_
    have h (n : ℕ) : ∫⁻ a, ENNReal.ofReal (v (s n) a - u (s n) a) ∂μ
        = ENNReal.ofReal (∫ a, v (s n) a ∂μ - ∫ a, u (s n) a ∂μ) := by
      rw [← integral_sub (hsuv n).2.1 (hsuv n).1, ofReal_integral_eq_lintegral_ofReal (hvu n)
        ((hsuv n).2.2.mono fun a ha ↦ sub_nonneg.2 ha)]
    simp only [h, integral_sub hg hf]
    exact (ENNReal.tendsto_ofReal ((hiv.sub hiu).comp hs)).liminf_eq
  have hle : ∀ᵐ a ∂μ, ENNReal.ofReal (g a - f a)
      ≤ liminf (fun n ↦ ENNReal.ofReal (v (s n) a - u (s n) a)) atTop := by
    filter_upwards [hvg, huf] with a hva hua
    exact (hva.comp hs).ofReal_sub_le_liminf fun c hc ↦ hs.eventually (hua c hc)
  -- The positive part of `g - f` has at most the integral of `g - f`, so `f ≤ g`.
  have hpos : ∫⁻ a, ENNReal.ofReal (g a - f a) ∂μ = ENNReal.ofReal (∫ a, max (g a - f a) 0 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgf.pos_part (.of_forall fun _ ↦ le_max_right _ _)]
    simp [ENNReal.ofReal_max]
  have hint : 0 ≤ ∫ a, (g a - f a) ∂μ := by
    rw [integral_sub hg hf]
    exact sub_nonneg.2 (le_of_tendsto_of_tendsto' (hiu.comp hs) (hiv.comp hs) fun n ↦
      integral_mono_ae (hsuv n).1 (hsuv n).2.1 (hsuv n).2.2)
  have hmax : ∫ a, (g a - f a) ∂μ = ∫ a, max (g a - f a) 0 ∂μ :=
    le_antisymm (integral_mono hgf hgf.pos_part fun _ ↦ le_max_left _ _)
      ((ENNReal.ofReal_le_ofReal_iff hint).1 (hpos ▸ (lintegral_mono_ae hle).trans hfatou))
  have hfg := (integral_eq_iff_of_ae_le hgf hgf.pos_part
    (.of_forall fun _ ↦ le_max_left _ _)).1 hmax
  have heq := ae_eq_of_ae_le_of_lintegral_le hle (by simp [hpos])
    (AEMeasurable.liminf fun n ↦ (hvu n).aemeasurable.ennreal_ofReal)
    (hfatou.trans_eq (by rw [hpos, hmax]))
  filter_upwards [hvg, huf, hfg, heq] with a hva hua ha hla
  -- The lower limit along `l` is at most the lower limit along `s`.
  exact hva.limsup_eq_of_liminf_ofReal_sub_le (sub_nonneg.1 (ha ▸ le_max_right _ _)) hua
    ((liminf_le_liminf_of_le hs).trans hla.ge)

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
