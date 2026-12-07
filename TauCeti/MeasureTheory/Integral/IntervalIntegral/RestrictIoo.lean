/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Interval integrals for Lebesgue measure restricted to an interval

Functions of time on an interval `(a, b)` are often only given as elements of `Lᵖ` for Lebesgue
measure restricted to `(a, b)`. This file relates such data to interval integrals over subintervals
`[s, t]` of `[a, b]`:

* `TauCeti.setIntegral_Ioo_eq_intervalIntegral`: on a subinterval `(s, t)`, integrals for the
  restricted measure are interval integrals;
* `TauCeti.tendsto_intervalIntegral_of_tendsto_eLpNorm`: convergence in `L¹(a, b)` gives
  convergence of the primitives `∫ₐᵗ` at every `t ∈ [a, b]`;
* `TauCeti.intervalIntegral_congr_of_ae_eq`: interval integrals over `[s, t]`, with
  `a ≤ s ≤ t ≤ b`, of an expression in a function of time only see that function almost
  everywhere on `(a, b)`;
* `TauCeti.setIntegral_Ioo_add_setIntegral_Ioo`: an open-interval integral splits at an
  intermediate point;
* `TauCeti.setIntegral_Ioo_lt_mul_of_monotoneOn`: a nonconstant monotone function on `(p, q)`
  has a strictly smaller average on `(p, β)` for `p < β < q`.

The open-interval splitting and monotone-average lemmas are adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Inference/IntervalTestConstruction.lean`.
-/

public section

open MeasureTheory Set Filter Topology

namespace TauCeti

variable {a b : ℝ}

/-- On a subinterval `(s, t)` of `(a, b)`, integrals for Lebesgue measure restricted to `(a, b)`
are interval integrals. -/
theorem setIntegral_Ioo_eq_intervalIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (g : ℝ → F) :
    ∫ r in Ioo s t, g r ∂volume.restrict (Ioo a b) = ∫ r in s..t, g r := by
  rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 (Ioo_subset_Ioo has htb),
    intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integral over `(p, q)` of a function integrable there splits at any `β ∈ [p, q]`. -/
theorem setIntegral_Ioo_add_setIntegral_Ioo {h : ℝ → E} {p q : ℝ}
    (hh : IntegrableOn h (Ioo p q)) {β : ℝ} (hpβ : p ≤ β) (hβq : β ≤ q) :
    (∫ v in Ioo p β, h v) + ∫ v in Ioo β q, h v = ∫ v in Ioo p q, h v := by
  have hi₁ : IntervalIntegrable h volume p β :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hpβ).2
      (hh.mono_set (Ioo_subset_Ioo le_rfl hβq))
  have hi₂ : IntervalIntegrable h volume β q :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hβq).2
      (hh.mono_set (Ioo_subset_Ioo hpβ le_rfl))
  simpa only [intervalIntegral.integral_of_le hpβ, intervalIntegral.integral_of_le hβq,
    intervalIntegral.integral_of_le (hpβ.trans hβq), integral_Ioc_eq_integral_Ioo] using
    intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂

/-- For `h` monotone on `(p, q)` and not almost everywhere constant there, its average over
`(p, β)` is strictly below its average over `(p, q)` whenever `p < β < q`, stated without
division. -/
theorem setIntegral_Ioo_lt_mul_of_monotoneOn {h : ℝ → ℝ} {p q : ℝ}
    (hh : IntegrableOn h (Ioo p q))
    (hmono : MonotoneOn h (Ioo p q))
    (hnc : ¬ ∃ c, ∀ᵐ v ∂volume.restrict (Ioo p q), h v = c) {β : ℝ} (hβ : β ∈ Ioo p q) :
    (q - p) * ∫ v in Ioo p β, h v < (β - p) * ∫ v in Ioo p q, h v := by
  set c := h β
  have h1 : IntegrableOn h (Ioo p β) := hh.mono_set (Ioo_subset_Ioo le_rfl hβ.2.le)
  have h2 : IntegrableOn h (Ioo β q) := hh.mono_set (Ioo_subset_Ioo hβ.1.le le_rfl)
  have hle₁ : ∀ v ∈ Ioo p β, 0 ≤ c - h v := fun v hv ↦
    sub_nonneg.2 (hmono ⟨hv.1, hv.2.trans hβ.2⟩ hβ hv.2.le)
  have hle₂ : ∀ v ∈ Ioo β q, 0 ≤ h v - c := fun v hv ↦
    sub_nonneg.2 (hmono hβ ⟨hβ.1.trans hv.1, hv.2⟩ hv.1.le)
  set A := ∫ v in Ioo p β, (c - h v) with hAdef
  set B := ∫ v in Ioo β q, (h v - c) with hBdef
  have hA0 : 0 ≤ A := setIntegral_nonneg measurableSet_Ioo hle₁
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo hle₂
  have hA : A = (β - p) * c - ∫ v in Ioo p β, h v := by
    rw [hAdef, integral_sub (integrableOn_const (by simp)) h1, setIntegral_const]
    simp [Real.volume_real_Ioo_of_le hβ.1.le]
  have hB : B = (∫ v in Ioo β q, h v) - (q - β) * c := by
    rw [hBdef, integral_sub h2 (integrableOn_const (by simp)), setIntegral_const]
    simp [Real.volume_real_Ioo_of_le hβ.2.le]
  rw [← setIntegral_Ioo_add_setIntegral_Ioo hh hβ.1.le hβ.2.le]
  by_contra hle
  replace hle := not_lt.1 hle
  have hsum : (q - β) * A + (β - p) * B ≤ 0 := by rw [hA, hB]; nlinarith
  have hA' : A = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 hβ.1.le) hB0, hβ.2]
  have hB' : B = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 hβ.2.le) hA0, hβ.1]
  have hae1 : ∀ᵐ v ∂volume.restrict (Ioo p β), h v = c := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hle₁))
      ((integrableOn_const (by simp)).sub h1)).1 hA'] with v hv
    simpa [sub_eq_zero, eq_comm] using hv
  have hae2 : ∀ᵐ v ∂volume.restrict (Ioo β q), h v = c := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hle₂))
      (h2.sub (integrableOn_const (by simp)))).1 hB'] with v hv
    simpa [sub_eq_zero] using hv
  refine hnc ⟨c, ?_⟩
  have hsub : Ioo p q ⊆ Ioo p β ∪ Ioo β q ∪ {β} := fun v hv ↦ by
    rcases lt_trichotomy v β with h | h | h
    · exact Or.inl (Or.inl ⟨hv.1, h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨h, hv.2⟩)
  refine ae_restrict_of_ae_restrict_of_subset hsub ?_
  rw [ae_restrict_union_iff, ae_restrict_union_iff]
  exact ⟨⟨hae1, hae2⟩, by simp [c]⟩

end TauCeti
