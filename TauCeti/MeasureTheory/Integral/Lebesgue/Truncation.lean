/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Trim
-- `Mathlib.Analysis.SpecialFunctions.Pow.Continuity` and
-- `Mathlib.MeasureTheory.Function.SpecialFunctions.Basic` are imported privately: they supply the
-- continuity and measurability of `x ↦ x ^ q` on `ℝ≥0∞` inside the proof of
-- `TauCeti.lintegral_rpow_le_of_forall_le`. `TauCeti.MeasureTheory.Integral.Prod.Basic` supplies
-- the measurability of set integrals along a jointly measurable relation, and
-- `TauCeti.MeasureTheory.Integral.Lebesgue.Indicator` the `q`-th power of an indicator.
-- `Mathlib.MeasureTheory.Integral.Lebesgue.Countable` and
-- `TauCeti.Analysis.SpecialFunctions.Pow.NNReal` supply the reduction to sets of finite measure
-- and the supremum over natural heights in the proof of
-- `TauCeti.lintegral_rpow_le_of_forall_setLIntegral_min_rpow_le`.
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Indicator
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Lebesgue integrals of truncations

The truncations `min f M` of a function `f : α → ℝ≥0∞` at finite levels `M` increase to `f`, so by
monotone convergence their Lebesgue integrals tend to that of `f` as `M → ∞`. Neither `f` nor its
integral needs to be finite.

A function `f : α → ℝ≥0∞` of finite Lebesgue integral exceeds a large constant `M` only by an
amount of small integral: `∫⁻ x, f x - M ∂μ → 0` as `M → ∞`. The excess and the truncation
`min f M` add up to `f`, so by superadditivity of the integral the integral of the excess is at
most `∫⁻ f - ∫⁻ min f M`, which tends to `0` by monotone convergence for the truncations.

Cutting the truncations off outside the sets spanning a σ-finite measure also makes every
power of them integrable, so a bound on `∫⁻ φ ^ q` proved for all `φ ≤ G` with `∫⁻ φ ^ q`
finite passes to `∫⁻ G ^ q`. This is the usual way to divide an inequality by a power of the
quantity being estimated.
In the same way, a comparison `∫⁻_S min (F, k) ^ r ≤ ∫⁻_S H` proved for the truncations at the
natural heights `k` on the sets `S` of finite measure in a sub-σ-algebra, on which the measure is
σ-finite, passes to `∫⁻ F ^ r ≤ ∫⁻ H`.

An infinite integral is not lost by discarding a set of finite measure on which the function is
bounded: the integral over the rest is still infinite.

A bound on `∫⁻ V_n² u` for the bounded truncations `V_n = W / (1 + W / (n + 1))` of a real weight
`W` passes to `W` itself by Fatou's lemma, since `V_n → W` pointwise.

## Main statements

* `TauCeti.tendsto_lintegral_min_atTop`: `∫⁻ x, min (f x) M ∂μ → ∫⁻ x, f x ∂μ` as `M → ∞`.
* `TauCeti.tendsto_lintegral_tsub_atTop`: the integral of the excess of `f` over the constant `M`
  tends to `0` as `M → ∞`.
* `TauCeti.setLIntegral_eq_top_of_forall_notMem_le`: an infinite integral is infinite over every
  set whose complement has finite measure and on whose complement the function is bounded.
* `TauCeti.lintegral_enorm_rpow_eq_setLIntegral`: the `q`-th power integral of a truncation to a
  measurable set is the truncated integral.
* `TauCeti.lintegral_rpow_le_of_forall_le`: a bound on `∫⁻ φ ^ q` for the measurable `φ ≤ G` with
  `∫⁻ φ ^ q` finite is a bound on `∫⁻ G ^ q`.
* `TauCeti.lintegral_rpow_le_of_forall_setLIntegral_min_rpow_le`: a comparison
  `∫⁻_S min (F, k) ^ r ≤ ∫⁻_S H` for all heights `k : ℕ` and all sets `S` of finite measure in a
  sub-σ-algebra on which the measure is σ-finite gives `∫⁻ F ^ r ≤ ∫⁻ H`.
* `TauCeti.measurable_rpow_mul_setLIntegral_lt`, `TauCeti.measurable_rpow_mul_setLIntegral_le`:
  the weighted upper and lower truncated integrals of `f ^ q` are measurable in the height.
* `TauCeti.lintegral_ofReal_sq_mul_le_of_forall_lintegral_div_one_add_mul_le`: Fatou's lemma for
  the truncated weights `W / (1 + W / (n + 1))`.
* `TauCeti.measurableSet_ofReal_mul_rpow_lt`, `TauCeti.measurableSet_le_ofReal_mul_rpow`: the
  regions of `ℝ × α` above and up to the graph of a height `c * t ^ γ` are measurable.
* `TauCeti.measurable_ofReal_rpow_mul_setLIntegral_rpow`: a power-weighted power of the truncated
  integrals of `f ^ pᵢ` along a jointly measurable relation is measurable in the parameter.
-/

public section

namespace TauCeti

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Integrals of truncations.** For `f : α → ℝ≥0∞`, the integrals of its truncations `min f M`
tend to the integral of `f` as the finite level `M` tends to `∞`, whether or not that integral is
finite. -/
theorem tendsto_lintegral_min_atTop {f : α → ℝ≥0∞} :
    Tendsto (fun M : ℝ≥0 ↦ ∫⁻ x, min (f x) M ∂μ) atTop (𝓝 (∫⁻ x, f x ∂μ)) := by
  -- Replace `f` by a measurable minorant with the same integral.
  obtain ⟨g, hgm, hgf, hint⟩ := exists_measurable_le_lintegral_eq μ f
  rw [hint]
  -- Monotone convergence along integer levels for `g`; the integral of `min f M` lies between
  -- the integral of `min g ⌊M⌋₊` and the integral of `f`.
  have hnat : Tendsto (fun n : ℕ ↦ ∫⁻ x, min (g x) n ∂μ) atTop (𝓝 (∫⁻ x, g x ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun _ ↦ (hgm.min measurable_const).aemeasurable)
      (.of_forall fun _ _ _ hmn ↦ min_le_min_left _ (by exact_mod_cast hmn))
      (.of_forall fun x ↦ ?_)
    simpa using tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hnat.comp tendsto_nat_floor_atTop)
    tendsto_const_nhds (fun M ↦ lintegral_mono fun x ↦ min_le_min (hgf x) ?_)
    fun _ ↦ (lintegral_mono fun _ ↦ min_le_left _ _).trans_eq hint
  simpa using ENNReal.coe_le_coe.2 (Nat.floor_le (a := M) zero_le)

/-- **Uniformly small tails.** If `f : α → ℝ≥0∞` has finite Lebesgue integral, then the integral
of its excess `f x - M` over a finite level `M` tends to `0` as `M → ∞`. -/
theorem tendsto_lintegral_tsub_atTop {f : α → ℝ≥0∞} (hfi : ∫⁻ x, f x ∂μ ≠ ∞) :
    Tendsto (fun M : ℝ≥0 ↦ ∫⁻ x, f x - M ∂μ) atTop (𝓝 0) := by
  -- The excess and the truncation at level `M` add up to `f`, and the integral is superadditive.
  have hle (M : ℝ≥0) : ∫⁻ x, f x - M ∂μ ≤ ∫⁻ x, f x ∂μ - ∫⁻ x, min (f x) M ∂μ :=
    ENNReal.le_sub_of_add_le_right
      (ne_top_of_le_ne_top hfi (lintegral_mono fun _ ↦ min_le_left _ _))
      ((le_lintegral_add _ _).trans (lintegral_mono fun x ↦ (tsub_add_min (a := f x)).le))
  have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := ∫⁻ x, f x ∂μ))
    (tendsto_lintegral_min_atTop (f := f) (μ := μ)) (.inl hfi)
  rw [tsub_self] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le) hle

/-- **An infinite integral lives where the function is large.** If `∫⁻ x, f x ∂μ = ∞` and `f` is
bounded outside a set `S` whose complement has finite measure, then the integral of `f` over `S` is
infinite. Neither `f` nor `S` needs to be measurable. -/
theorem setLIntegral_eq_top_of_forall_notMem_le {f : α → ℝ≥0∞} {S : Set α} {C : ℝ≥0}
    (hS : μ Sᶜ ≠ ∞) (hfS : ∀ x ∉ S, f x ≤ C) (hf : ∫⁻ x, f x ∂μ = ∞) :
    ∫⁻ x in S, f x ∂μ = ∞ := by
  have h := lintegral_union_le (μ := μ) f S Sᶜ
  rw [union_compl_self, setLIntegral_univ, hf, top_le_iff, ENNReal.add_eq_top] at h
  exact h.resolve_right (setLIntegral_lt_top_of_le_nnreal hS ⟨C, hfS⟩).ne

/-- The `q`-th power integral of a truncation of `f` is a truncated integral of `‖f‖ ^ q`. -/
theorem lintegral_enorm_rpow_eq_setLIntegral {E : Type*} [TopologicalSpace E]
    [ESeminormedAddMonoid E] {q : ℝ} {f g : α → E} {R : Set α} (hR : MeasurableSet R)
    (hg : g =ᵐ[μ] R.indicator f) (hq : 0 < q) :
    ∫⁻ x, ‖g x‖ₑ ^ q ∂μ = ∫⁻ x in R, ‖f x‖ₑ ^ q ∂μ := by
  rw [← lintegral_indicator hR]
  refine lintegral_congr_ae ?_
  filter_upwards [hg] with x hx
  rw [hx, eNorm_indicator_rpow R f hq]

/-- The case of `TauCeti.lintegral_rpow_le_of_forall_le` for a measurable `G`: the truncations
`min G N`, cut off outside the `N`-th spanning set of `μ`, have finite `∫⁻ φ ^ q` and increase to
`G`. -/
private theorem lintegral_rpow_le_of_forall_le_of_measurable [SigmaFinite μ] {G : α → ℝ≥0∞}
    (hG : Measurable G)
    {q : ℝ} (hq : 0 < q) {C : ℝ≥0∞} (h : ∀ φ : α → ℝ≥0∞, Measurable φ → (∀ x, φ x ≤ G x) →
      ∫⁻ x, φ x ^ q ∂μ ≠ ∞ → ∫⁻ x, φ x ^ q ∂μ ≤ C) :
    ∫⁻ x, G x ^ q ∂μ ≤ C := by
  let φ : ℕ → α → ℝ≥0∞ := fun N => (spanningSets μ N).indicator fun x => min (G x) N
  have hφm (N : ℕ) : Measurable (φ N) :=
    (hG.min measurable_const).indicator (measurableSet_spanningSets μ N)
  have hφG (N : ℕ) (x : α) : φ N x ≤ G x := indicator_le (fun x _ => min_le_left _ _) x
  have hφfin (N : ℕ) : ∫⁻ x, φ N x ^ q ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top
      (b := ∫⁻ x, (spanningSets μ N).indicator (fun _ => (N : ℝ≥0∞) ^ q) x ∂μ) ?_
      (lintegral_mono fun x => ?_)
    · rw [lintegral_indicator_const (measurableSet_spanningSets μ N)]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le (by simp))
        (measure_spanningSets_lt_top μ N).ne
    · by_cases hx : x ∈ spanningSets μ N
      · simp only [φ, indicator_of_mem hx]
        exact ENNReal.rpow_le_rpow (min_le_right _ _) hq.le
      · simp [φ, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hq]
  have hφmono : Monotone φ := fun N N' h x => by
    by_cases hx : x ∈ spanningSets μ N
    · have hx' : x ∈ spanningSets μ N' := monotone_spanningSets μ h hx
      simp only [φ, indicator_of_mem hx, indicator_of_mem hx']
      exact min_le_min_left _ (by exact_mod_cast h)
    · simp [φ, indicator_of_notMem hx]
  -- The truncations increase to `G` pointwise, hence their `q`-th powers increase to `G ^ q`.
  have hsup (x : α) : G x ^ q = ⨆ N, φ N x ^ q := by
    have hGx : G x = ⨆ N, φ N x := by
      refine le_antisymm (le_of_forall_lt fun c hc => ?_) (iSup_le fun N => hφG N x)
      obtain ⟨N₁, hN₁⟩ := ENNReal.exists_nat_gt (hc.trans_le le_top).ne
      obtain ⟨N₂, hN₂⟩ := mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ mem_univ x)
      have hx : x ∈ spanningSets μ (max N₁ N₂) := monotone_spanningSets μ (le_max_right _ _) hN₂
      refine lt_iSup_iff.2 ⟨max N₁ N₂, ?_⟩
      simp only [φ, indicator_of_mem hx]
      exact lt_min hc (hN₁.trans_le (by exact_mod_cast le_max_left N₁ N₂))
    rw [hGx]
    exact Monotone.map_iSup_of_continuousAt ENNReal.continuous_rpow_const.continuousAt
      (ENNReal.monotone_rpow_of_nonneg hq.le) (by simp [hq])
  calc ∫⁻ x, G x ^ q ∂μ = ∫⁻ x, ⨆ N, φ N x ^ q ∂μ := by simp_rw [hsup]
    _ = ⨆ N, ∫⁻ x, φ N x ^ q ∂μ :=
        lintegral_iSup (fun N => (hφm N).pow_const q) fun N N' h x =>
          ENNReal.rpow_le_rpow (hφmono h x) hq.le
    _ ≤ C := iSup_le fun N => h (φ N) (hφm N) (hφG N) (hφfin N)

/-- **Monotone convergence through truncations.** For a σ-finite measure `μ` and `0 < q`, if
`∫⁻ φ ^ q ≤ C` for every measurable `φ ≤ G` with `∫⁻ φ ^ q` finite, then `∫⁻ G ^ q ≤ C`, with no
measurability assumption on `G`. -/
theorem lintegral_rpow_le_of_forall_le [SigmaFinite μ] {G : α → ℝ≥0∞} {q : ℝ} (hq : 0 < q)
    {C : ℝ≥0∞} (h : ∀ φ : α → ℝ≥0∞, Measurable φ → (∀ x, φ x ≤ G x) →
      ∫⁻ x, φ x ^ q ∂μ ≠ ∞ → ∫⁻ x, φ x ^ q ∂μ ≤ C) :
    ∫⁻ x, G x ^ q ∂μ ≤ C := by
  -- `G` has a measurable minorant `g` with the same integral of the `q`-th power.
  obtain ⟨g, hgm, hgG, hint⟩ := exists_measurable_le_lintegral_rpow_eq (μ := μ) G hq.le
  rw [hint]
  exact lintegral_rpow_le_of_forall_le_of_measurable hgm hq
    (fun φ hφ hφg => h φ hφ fun x => (hφg x).trans (hgG x))

/-- **Removal of truncations.** Let `ν` be σ-finite on a sub-σ-algebra `m`, and `0 < r`. If for
every natural height `k` and every `m`-measurable set `S` of finite measure the truncation of `F`
satisfies `∫⁻_S min (F, k) ^ r ≤ ∫⁻_S H`, then `∫⁻ F ^ r ≤ ∫⁻ H`. Inequalities proved for bounded
functions on sets of finite measure, where finite factors may be cancelled, thus pass to `F`, which
need not be measurable. -/
theorem lintegral_rpow_le_of_forall_setLIntegral_min_rpow_le {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} {ν : Measure Ω} (hm : m ≤ m₀) [SigmaFinite (ν.trim hm)]
    {F H : Ω → ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (h : ∀ k : ℕ, ∀ S, MeasurableSet[m] S → ν S ≠ ∞ →
      ∫⁻ x in S, min (F x) k ^ r ∂ν ≤ ∫⁻ x in S, H x ∂ν) :
    ∫⁻ x, F x ^ r ∂ν ≤ ∫⁻ x, H x ∂ν := by
  -- `F` has a measurable minorant `g` with the same integral of the `r`-th power.
  obtain ⟨g, hgm, hgF, hint⟩ := exists_measurable_le_lintegral_rpow_eq (μ := ν) F hr.le
  rw [hint, lintegral_congr fun x ↦ ENNReal.rpow_eq_iSup_min_natCast_rpow (g x) hr,
    lintegral_iSup (fun k ↦ (hgm.min measurable_const).pow_const r)
      fun k l hkl x ↦ by dsimp only; gcongr]
  refine iSup_le fun k ↦ lintegral_le_of_forall_fin_meas_trim_le hm _ fun S hS hSμ ↦
    le_trans ?_ ((h k S hS hSμ).trans (setLIntegral_le_lintegral _ _))
  gcongr with x
  exact hgF x

/-- The weighted upper truncated integral of `f ^ q` is measurable in the height: it is the product
of a measurable function and a monotone or antitone one. -/
theorem measurable_rpow_mul_setLIntegral_lt {f : α → ℝ≥0∞} {c : ℝ} (q s : ℝ) :
    Measurable fun t : ℝ => ENNReal.ofReal (t ^ s) *
      ∫⁻ x in {x | ENNReal.ofReal (c * t) < f x}, f x ^ q ∂μ := by
  refine ((measurable_id.pow measurable_const).ennreal_ofReal).mul ?_
  rcases le_total 0 c with hc | hc
  · refine Antitone.measurable fun t₁ t₂ ht => lintegral_mono_set fun x hx => ?_
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by nlinarith)) hx
  · refine Monotone.measurable fun t₁ t₂ ht => lintegral_mono_set fun x hx => ?_
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by nlinarith)) hx

/-- The weighted lower truncated integral of `f ^ q` is measurable in the height: it is the product
of a measurable function and a monotone or antitone one. -/
theorem measurable_rpow_mul_setLIntegral_le {f : α → ℝ≥0∞} {c : ℝ} (q s : ℝ) :
    Measurable fun t : ℝ => ENNReal.ofReal (t ^ s) *
      ∫⁻ x in {x | f x ≤ ENNReal.ofReal (c * t)}, f x ^ q ∂μ := by
  refine ((measurable_id.pow measurable_const).ennreal_ofReal).mul ?_
  rcases le_total 0 c with hc | hc
  · refine Monotone.measurable fun t₁ t₂ ht => lintegral_mono_set fun x hx => ?_
    exact le_trans hx (ENNReal.ofReal_le_ofReal (by nlinarith))
  · refine Antitone.measurable fun t₁ t₂ ht => lintegral_mono_set fun x hx => ?_
    exact le_trans hx (ENNReal.ofReal_le_ofReal (by nlinarith))

/-- **Fatou's lemma for truncated weights.** A bound on `∫⁻ V_n² u` for all the truncations
`V_n = W / (1 + W / (n + 1))` of a weight `W` holds for `W` itself, since `V_n → W` pointwise. -/
theorem lintegral_ofReal_sq_mul_le_of_forall_lintegral_div_one_add_mul_le
    {W u : α → ℝ} (hW : AEMeasurable W μ) (hu : AEMeasurable u μ) {C : ℝ≥0∞}
    (h : ∀ n : ℕ,
      ∫⁻ x, ENNReal.ofReal ((W x / (1 + 1 / ((n : ℝ) + 1) * W x)) ^ 2 * u x) ∂μ ≤ C) :
    ∫⁻ x, ENNReal.ofReal (W x ^ 2 * u x) ∂μ ≤ C := by
  have hlim (x : α) : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((W x / (1 + 1 / ((n : ℝ) + 1) * W x)) ^ 2 * u x)) atTop
      (𝓝 (ENNReal.ofReal (W x ^ 2 * u x))) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ ENNReal.ofReal ((W x / (1 + ε * W x)) ^ 2 * u x)) 0 :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (((continuousAt_const.div (continuousAt_const.add
          (continuousAt_id.mul continuousAt_const)) (by simp)).pow 2).mul continuousAt_const)
    have h := hc.tendsto
    simp only [zero_mul, add_zero, div_one] at h
    exact h.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  calc ∫⁻ x, ENNReal.ofReal (W x ^ 2 * u x) ∂μ
      = ∫⁻ x, liminf (fun n : ℕ ↦
          ENNReal.ofReal ((W x / (1 + 1 / ((n : ℝ) + 1) * W x)) ^ 2 * u x)) atTop ∂μ :=
        lintegral_congr fun x ↦ (hlim x).liminf_eq.symm
    _ ≤ liminf (fun n : ℕ ↦
          ∫⁻ x, ENNReal.ofReal ((W x / (1 + 1 / ((n : ℝ) + 1) * W x)) ^ 2 * u x) ∂μ) atTop :=
        lintegral_liminf_le' fun n ↦ (((hW.div (aemeasurable_const.add
          (aemeasurable_const.mul hW))).pow_const 2).mul hu).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall h)

/-- The region of `ℝ × α` above the graph of the height `c * t ^ γ` is measurable. -/
theorem measurableSet_ofReal_mul_rpow_lt {f : α → ℝ≥0∞} (hf : Measurable f) (c γ : ℝ) :
    MeasurableSet {z : ℝ × α | ENNReal.ofReal (c * z.1 ^ γ) < f z.2} :=
  measurableSet_lt ((measurable_fst.pow_const γ).const_mul c).ennreal_ofReal
    (hf.comp measurable_snd)

/-- The region of `ℝ × α` up to the graph of the height `c * t ^ γ` is measurable. -/
theorem measurableSet_le_ofReal_mul_rpow {f : α → ℝ≥0∞} (hf : Measurable f) (c γ : ℝ) :
    MeasurableSet {z : ℝ × α | f z.2 ≤ ENNReal.ofReal (c * z.1 ^ γ)} :=
  measurableSet_le (hf.comp measurable_snd)
    ((measurable_fst.pow_const γ).const_mul c).ennreal_ofReal

/-- A power weight `t ^ s` times a power of the truncated integrals `∫⁻ x in {x | R t x}, f x ^ pᵢ`
is measurable in `t` when the truncating relation is jointly measurable. -/
theorem measurable_ofReal_rpow_mul_setLIntegral_rpow [SFinite μ] {f : α → ℝ≥0∞}
    {R : ℝ → α → Prop} (hR : MeasurableSet {z : ℝ × α | R z.1 z.2}) (hf : AEMeasurable f μ)
    (s pᵢ r : ℝ) :
    Measurable fun t : ℝ => ENNReal.ofReal (t ^ s) * (∫⁻ x in {x | R t x}, f x ^ pᵢ ∂μ) ^ r :=
  (measurable_id.pow_const s).ennreal_ofReal.mul
    ((measurable_setLIntegral_of_measurableSet hR (hf.pow_const pᵢ)).pow_const r)

end TauCeti
