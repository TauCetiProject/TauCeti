/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
-- Non-public: Lebesgue measure on `ℝ` is invariant under negation, in the reflection proofs only.
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Interval integrals for Lebesgue measure restricted to an interval

Functions of time on an interval `(a, b)` are often only given as elements of `Lᵖ` for Lebesgue
measure restricted to `(a, b)`. This file relates such data to interval integrals over subintervals
`[s, t]` of `[a, b]`:

* `TauCeti.setIntegral_Ioo_eq_intervalIntegral`: on a subinterval `(s, t)`, integrals for the
  restricted measure are interval integrals;
* `TauCeti.intervalIntegrable_of_integrable_restrict_Ioo`: integrability on `(a, b)` gives
  interval integrability on every `[s, t]` with `s, t ∈ [a, b]`, and in particular
  (`ContinuousLinearMap.intervalIntegrable_of_bilin`) for a pairing `B (f r) (g r)` of `f ∈ Lᵖ`
  and `g ∈ L^q` with `1 / p + 1 / q = 1`;
* `TauCeti.tendsto_intervalIntegral_of_tendsto_eLpNorm`: convergence in `L¹(a, b)` gives
  convergence of the primitives `∫ₐᵗ` at every `t ∈ [a, b]`;
* `TauCeti.intervalIntegral_congr_of_ae_eq`: interval integrals over `[s, t]`, with
  `a ≤ s ≤ t ≤ b`, of an expression in a function of time only see that function almost
  everywhere on `(a, b)`;
* `TauCeti.ae_restrict_uIoc_of_ae_restrict_Ioo`: a property that holds almost everywhere on
  `(a, b)` holds almost everywhere on `Ι s t` for `s, t ∈ [a, b]`;
* `TauCeti.intervalIntegrable_of_continuousOn_Ioo_diff` and
  `TauCeti.norm_intervalIntegral_le_of_Ioo_diff`: a function continuous and bounded on `(a, b)`
  off a countable set, such as the finitely many cuts of a piecewise smooth function, is interval
  integrable on every `[s, t]` with `s, t ∈ [a, b]`, with the bound from its sup off that set;
* `TauCeti.ae_restrict_Ioo_of_forall_lt`: a property that holds almost everywhere on `(a, b')`
  for every `b' ∈ (a, b)` holds almost everywhere on `(a, b)`, and
  `TauCeti.ae_restrict_Ioo_forall_of_forall_lt` for properties depending antitonely on `b'`;
* `TauCeti.measurePreserving_add_right_restrict_Ioo` and
  `TauCeti.tendsto_add_right_nhdsGT_inf_ae`: translation in time maps Lebesgue measure on
  `(a - c, b - c)` to Lebesgue measure on `(a, b)`, and right neighbourhoods of `a - c` to right
  neighbourhoods of `a`, outside null sets;
* `TauCeti.measurePreserving_sub_left_restrict_Ioo` and
  `MeasureTheory.IntegrableOn.comp_sub_left_Ioo`: the reflection `y ↦ c - y` maps Lebesgue measure
  on `(c - b, c - a)` to Lebesgue measure on `(a, b)`, and so preserves integrability;
  `TauCeti.measurePreserving_add_sub_restrict_Ioo` and `MeasureTheory.IntegrableOn.comp_add_sub_Ioo`
  are the case of the reflection `y ↦ a + b - y` of `(a, b)` onto itself;
* `MeasureTheory.Measure.restrict_Ioo_restrict_Ioi`,
  `MeasureTheory.Measure.restrict_Ioo_restrict_Iio`: restricting the restriction to `(a, b)`
  further to a ray that cuts it gives the restriction to a subinterval.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Interval

namespace TauCeti

variable {a b : ℝ}

/-- On a subinterval `(s, t)` of `(a, b)`, integrals for Lebesgue measure restricted to `(a, b)`
are interval integrals. -/
theorem setIntegral_Ioo_eq_intervalIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (g : ℝ → F) :
    ∫ r in Ioo s t, g r ∂volume.restrict (Ioo a b) = ∫ r in s..t, g r := by
  rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 (Ioo_subset_Ioo has htb),
    intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]

/-- A function integrable on `(a, b)` is interval integrable on `[s, t]` for all
`s, t ∈ [a, b]`. -/
theorem intervalIntegrable_of_integrable_restrict_Ioo {F : Type*} [NormedAddCommGroup F]
    {g : ℝ → F} (hg : Integrable g (volume.restrict (Ioo a b))) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : IntervalIntegrable g volume s t :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le (hs.1.trans hs.2)).2 hg).mono_set
    (uIcc_subset_uIcc (Icc_subset_uIcc hs) (Icc_subset_uIcc ht))

/-- If `gₙ → g₀` in `L¹(a, b)`, then `∫ₐᵗ gₙ → ∫ₐᵗ g₀` for every `t ∈ [a, b]`. -/
theorem tendsto_intervalIntegral_of_tendsto_eLpNorm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ι : Type*} {l : Filter ι} {g : ι → ℝ → F} {g₀ : ℝ → F}
    (hg : ∀ n, Integrable (g n) (volume.restrict (Ioo a b)))
    (hlim : Tendsto (fun n ↦ eLpNorm (fun r ↦ g n r - g₀ r) 1 (volume.restrict (Ioo a b))) l
      (𝓝 0)) {t : ℝ} (ht : t ∈ Icc a b) :
    Tendsto (fun n ↦ ∫ r in a..t, g n r) l (𝓝 (∫ r in a..t, g₀ r)) := by
  simp only [← setIntegral_Ioo_eq_intervalIntegral le_rfl ht.1 ht.2]
  refine tendsto_integral_of_L1' _ (.of_forall fun n ↦ (hg n).restrict) ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun n ↦ eLpNorm_mono_measure _ Measure.restrict_le_self

/-- Interval integrals over `[s, t]` with `a ≤ s ≤ t ≤ b` of an expression in a function of time
only see that function almost everywhere on `(a, b)`. -/
theorem intervalIntegral_congr_of_ae_eq {X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : ℝ → X} (huv : u =ᵐ[volume.restrict (Ioo a b)] v) (G : ℝ → X → F) {s t : ℝ}
    (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    ∫ r in s..t, G r (u r) = ∫ r in s..t, G r (v r) := by
  -- The endpoint `b` is a null set, so `u = v` almost everywhere on `(a, b]`.
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at huv
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 huv] with r hr hr'
  rw [uIoc_of_le hst] at hr'
  rw [hr ⟨hs.trans_lt hr'.1, hr'.2.trans ht⟩]

/-- An almost everywhere property on `(a, b)` holds almost everywhere on `Ι s t` for
`s, t ∈ [a, b]`. -/
theorem ae_restrict_uIoc_of_ae_restrict_Ioo {s t : ℝ} {P : ℝ → Prop} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (h : ∀ᵐ r ∂volume.restrict (Ioo a b), P r) :
    ∀ᵐ r ∂volume.restrict (Ι s t), P r := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h
  exact ae_restrict_of_ae_restrict_of_subset (show Ι s t ⊆ Ioc a b from
    fun r hr ↦ ⟨(le_inf hs.1 ht.1).trans_lt hr.1, hr.2.trans (sup_le hs.2 ht.2)⟩) h

/-- Almost every point between two points of `[a, b]` lies in `(a, b)` off a countable set. -/
theorem ae_restrict_uIoc_mem_Ioo_diff {N : Set ℝ} (hN : N.Countable) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : ∀ᵐ r ∂volume.restrict (Ι s t), r ∈ Ioo a b \ N :=
  ae_restrict_uIoc_of_ae_restrict_Ioo hs ht <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (hN.ae_notMem volume)]
      with r h1 h2 using ⟨h1, h2⟩

/-- A function continuous on `(a, b)` off a countable set is a.e. strongly measurable on every
interval `Ι s t` with `s, t ∈ [a, b]`. -/
theorem aestronglyMeasurable_of_continuousOn_Ioo_diff {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] {φ : ℝ → X} {N : Set ℝ} (hN : N.Countable)
    (hφ : ContinuousOn φ (Ioo a b \ N)) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    AEStronglyMeasurable φ (volume.restrict (Ι s t)) := by
  have hS : MeasurableSet (Ioo a b \ N) := measurableSet_Ioo.diff hN.measurableSet
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_restrict_uIoc_mem_Ioo_diff hN hs ht),
    Measure.restrict_restrict hS]
  exact (hφ.mono inter_subset_left).aestronglyMeasurable (hS.inter measurableSet_uIoc)

/-- A function continuous and bounded on `(a, b)` off a countable set is interval integrable on
every interval `[s, t]` with `s, t ∈ [a, b]`. -/
theorem intervalIntegrable_of_continuousOn_Ioo_diff {F : Type*} [NormedAddCommGroup F]
    {φ : ℝ → F} {N : Set ℝ} (hN : N.Countable) (hφ : ContinuousOn φ (Ioo a b \ N)) {M : ℝ}
    (hM : ∀ r ∈ Ioo a b \ N, ‖φ r‖ ≤ M) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    IntervalIntegrable φ volume s t := by
  rw [intervalIntegrable_iff]
  exact IntegrableOn.of_bound measure_uIoc_lt_top
    (aestronglyMeasurable_of_continuousOn_Ioo_diff hN hφ hs ht) M
    ((ae_restrict_uIoc_mem_Ioo_diff hN hs ht).mono fun r hr ↦ hM r hr)

/-- The interval integral over `[s, t]`, with `s, t ∈ [a, b]`, of a function bounded by `M` on
`(a, b)` off a countable set is at most `M * |t - s|`. -/
theorem norm_intervalIntegral_le_of_Ioo_diff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : ℝ → F} {N : Set ℝ} (hN : N.Countable) {M : ℝ}
    (hM : ∀ r ∈ Ioo a b \ N, ‖φ r‖ ≤ M) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖∫ r in s..t, φ r‖ ≤ M * |t - s| :=
  intervalIntegral.norm_integral_le_of_norm_le_const_ae <| (ae_restrict_iff' measurableSet_uIoc).1
    ((ae_restrict_uIoc_mem_Ioo_diff hN hs ht).mono fun r hr ↦ hM r hr)

/-- **Exhausting an interval from the right, with a property depending on the endpoint.** Let
`P t b'` be antitone in `b'`. If, for every `b' ∈ (a, b)`, `P t b'` holds for almost every
`t ∈ (a, b')`, then for almost every `t ∈ (a, b)`, `P t b'` holds for every `b' ∈ (t, b)`. -/
theorem ae_restrict_Ioo_forall_of_forall_lt {P : ℝ → ℝ → Prop}
    (hP : ∀ t b₁ b₂, b₁ ≤ b₂ → P t b₂ → P t b₁)
    (h : ∀ b' ∈ Ioo a b, ∀ᵐ t ∂volume.restrict (Ioo a b'), P t b') :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ b' ∈ Ioo t b, P t b' := by
  have h' (n : ℕ) : ∀ᵐ t ∂volume,
      t ∈ Ioo a (b - 1 / ((n : ℝ) + 1)) → P t (b - 1 / ((n : ℝ) + 1)) := by
    by_cases hn : a < b - 1 / ((n : ℝ) + 1)
    · have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact (ae_restrict_iff' measurableSet_Ioo).1 (h _ ⟨hn, by linarith⟩)
    · exact .of_forall fun t ht ↦ absurd (ht.1.trans ht.2) hn
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_all_iff.2 h'] with t ht htI b' hb'
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hb'.2)
  exact hP t _ _ (by linarith) (ht n ⟨htI.1, by linarith [hb'.1]⟩)

/-- **Exhausting an interval from the right.** A property that holds almost everywhere on
`(a, b')` for every `b' ∈ (a, b)` holds almost everywhere on `(a, b)`. -/
theorem ae_restrict_Ioo_of_forall_lt {P : ℝ → Prop}
    (h : ∀ b' ∈ Ioo a b, ∀ᵐ t ∂volume.restrict (Ioo a b'), P t) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), P t := by
  filter_upwards [ae_restrict_Ioo_forall_of_forall_lt (P := fun t _ ↦ P t) (fun _ _ _ _ ↦ id) h,
    ae_restrict_mem measurableSet_Ioo] with t ht htI
  exact ht ((t + b) / 2) ⟨by linarith [htI.2], by linarith [htI.2]⟩

/-- **Translation in time.** Translation by `c` maps Lebesgue measure on `(a - c, b - c)` to
Lebesgue measure on `(a, b)`. -/
theorem measurePreserving_add_right_restrict_Ioo (a b c : ℝ) :
    MeasurePreserving (· + c) (volume.restrict (Ioo (a - c) (b - c)))
      (volume.restrict (Ioo a b)) := by
  have h := (measurePreserving_add_right volume c).restrict_preimage (s := Ioo a b)
    measurableSet_Ioo
  rwa [preimage_add_const_Ioo] at h

/-- **Reflection.** The map `y ↦ c - y` sends Lebesgue measure on `(c - b, c - a)` to Lebesgue
measure on `(a, b)`. -/
theorem measurePreserving_sub_left_restrict_Ioo (a b c : ℝ) :
    MeasurePreserving (c - ·) (volume.restrict (Ioo (c - b) (c - a)))
      (volume.restrict (Ioo a b)) := by
  have h := (volume.measurePreserving_sub_left c).restrict_preimage (s := Ioo a b)
    measurableSet_Ioo
  rwa [preimage_const_sub_Ioo] at h

/-- **Reflection about the midpoint.** The map `y ↦ a + b - y` preserves Lebesgue measure on
`(a, b)`. -/
theorem measurePreserving_add_sub_restrict_Ioo (a b : ℝ) :
    MeasurePreserving (a + b - ·) (volume.restrict (Ioo a b)) (volume.restrict (Ioo a b)) := by
  simpa only [add_sub_cancel_left, add_sub_cancel_right] using
    measurePreserving_sub_left_restrict_Ioo a b (a + b)

/-- Translation by `c` maps right neighbourhoods of `a - c` to right neighbourhoods of `a`, outside
null sets. -/
theorem tendsto_add_right_nhdsGT_inf_ae (a c : ℝ) :
    Tendsto (· + c) (𝓝[>] (a - c) ⊓ ae volume) (𝓝[>] a ⊓ ae volume) := by
  refine Tendsto.inf (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    (measurePreserving_add_right volume c).quasiMeasurePreserving.tendsto_ae
  · simpa only [sub_add_cancel] using
      ((continuous_add_const c).tendsto (a - c)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Set.mem_Ioi.2 (by linarith [Set.mem_Ioi.1 ht])

end TauCeti

namespace MeasureTheory

/-- The reflection `y ↦ f (c - y)` of a function integrable on `(a, b)` is integrable on
`(c - b, c - a)`. -/
theorem IntegrableOn.comp_sub_left_Ioo {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a b : ℝ}
    (hf : IntegrableOn f (Ioo a b)) (c : ℝ) :
    IntegrableOn (fun y ↦ f (c - y)) (Ioo (c - b) (c - a)) :=
  (TauCeti.measurePreserving_sub_left_restrict_Ioo a b c).integrable_comp_of_integrable hf

/-- The reflection `y ↦ f (a + b - y)` of a function integrable on `(a, b)` is integrable on
`(a, b)`. -/
theorem IntegrableOn.comp_add_sub_Ioo {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a b : ℝ}
    (hf : IntegrableOn f (Ioo a b)) : IntegrableOn (fun y ↦ f (a + b - y)) (Ioo a b) :=
  (TauCeti.measurePreserving_add_sub_restrict_Ioo a b).integrable_comp_of_integrable hf

namespace Measure

variable {X : Type*} [LinearOrder X] [TopologicalSpace X] [OrderClosedTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {a b u : X}

/-- For `a ≤ u`, restricting the restriction of `μ` to `(a, b)` further to `(u, ∞)` gives the
restriction to `(u, b)`. -/
theorem restrict_Ioo_restrict_Ioi (hu : a ≤ u) :
    (μ.restrict (Ioo a b)).restrict (Ioi u) = μ.restrict (Ioo u b) := by
  rw [restrict_restrict measurableSet_Ioi, inter_comm, Ioo_inter_Ioi, max_eq_right hu]

/-- For `u ≤ b`, restricting the restriction of `μ` to `(a, b)` further to `(-∞, u)` gives the
restriction to `(a, u)`. -/
theorem restrict_Ioo_restrict_Iio (hu : u ≤ b) :
    (μ.restrict (Ioo a b)).restrict (Iio u) = μ.restrict (Ioo a u) := by
  rw [restrict_restrict measurableSet_Iio, Iio_inter_Ioo, min_eq_left hu]

end Measure

end MeasureTheory

namespace ContinuousLinearMap

variable {𝕜 X Y G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {p q : ℝ≥0∞} [p.HolderTriple q 1]

/-- **Interval integrability of a pairing.** If `f ∈ Lᵖ(a, b)`, `g ∈ L^q(a, b)` with
`1 / p + 1 / q = 1`, and `B` is a continuous bilinear map, then `r ↦ B (f r) (g r)` is interval
integrable on `[s, t]` for all `s, t ∈ [a, b]`. -/
theorem intervalIntegrable_of_bilin (B : X →L[𝕜] Y →L[𝕜] G) {a b : ℝ} {f : ℝ → X} {g : ℝ → Y}
    (hf : MemLp f p (volume.restrict (Ioo a b))) (hg : MemLp g q (volume.restrict (Ioo a b)))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun r ↦ B (f r) (g r)) volume s t :=
  TauCeti.intervalIntegrable_of_integrable_restrict_Ioo
    (memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hf hg)) hs ht

end ContinuousLinearMap
