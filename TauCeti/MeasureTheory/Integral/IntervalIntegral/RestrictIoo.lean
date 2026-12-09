/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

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
  everywhere on `(a, b)`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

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

end TauCeti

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
