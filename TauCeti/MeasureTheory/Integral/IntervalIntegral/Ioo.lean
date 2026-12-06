/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrals over open intervals

Lebesgue integrals over open intervals `(p, q)` of the real line: the interval integral over
`[x, y] ⊆ [p, q]` of the extension by zero off `(p, q)` is the integral over `(x, y)`, the integral
over `(p, q)` splits at an intermediate point, and a monotone function on `(0, 1)` that is not
almost everywhere constant has average over `(0, β)` strictly below its average over `(0, 1)`.

## Main results

* `TauCeti.intervalIntegral_indicator_Ioo_eq_setIntegral`: for `p ≤ x ≤ y ≤ q`,
  `∫ v in x..y, (Ioo p q).indicator h v = ∫ v in Ioo x y, h v`.
* `TauCeti.setIntegral_Ioo_add_setIntegral_Ioo`: for `h` integrable on `(p, q)` and
  `β ∈ [p, q]`, `∫_{(p, β)} h + ∫_{(β, q)} h = ∫_{(p, q)} h`.
* `TauCeti.setIntegral_Ioo_lt_mul_of_monotoneOn`: for `h` monotone and not almost everywhere
  constant on `(0, 1)` and `β ∈ (0, 1)`, `∫_{(0, β)} h < β ∫_{(0, 1)} h`.

The lemmas are adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Inference/IntervalTestConstruction.lean`.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `p ≤ x ≤ y ≤ q`, the interval integral over `[x, y]` of the extension of `h` by zero off
`(p, q)` is the integral of `h` over `(x, y)`. -/
theorem intervalIntegral_indicator_Ioo_eq_setIntegral {h : ℝ → E} {p q x y : ℝ} (hpx : p ≤ x)
    (hxy : x ≤ y) (hyq : y ≤ q) :
    ∫ v in x..y, (Ioo p q).indicator h v = ∫ v in Ioo x y, h v := by
  rw [intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo,
    setIntegral_indicator measurableSet_Ioo, inter_eq_left.2 (Ioo_subset_Ioo hpx hyq)]

/-- The integral over `(p, q)` of a function integrable there splits at any `β ∈ [p, q]`. -/
theorem setIntegral_Ioo_add_setIntegral_Ioo {h : ℝ → E} {p q : ℝ}
    (hh : IntegrableOn h (Ioo p q)) {β : ℝ} (hpβ : p ≤ β) (hβq : β ≤ q) :
    (∫ v in Ioo p β, h v) + ∫ v in Ioo β q, h v = ∫ v in Ioo p q, h v := by
  have hi (x y : ℝ) : IntervalIntegrable ((Ioo p q).indicator h) volume x y :=
    ((integrable_indicator_iff measurableSet_Ioo).2 hh).intervalIntegrable
  rw [← intervalIntegral_indicator_Ioo_eq_setIntegral le_rfl (hpβ.trans hβq) le_rfl,
    ← intervalIntegral_indicator_Ioo_eq_setIntegral le_rfl hpβ hβq,
    ← intervalIntegral_indicator_Ioo_eq_setIntegral hpβ hβq le_rfl,
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

/-- For `h` monotone on `(0, 1)` and not almost everywhere constant there, the integral of `h`
over `(0, β)` is strictly below `β` times its integral over `(0, 1)`. -/
theorem setIntegral_Ioo_lt_mul_of_monotoneOn {h : ℝ → ℝ} (hh : IntegrableOn h (Ioo 0 1))
    (hmono : MonotoneOn h (Ioo 0 1))
    (hnc : ¬ ∃ c, ∀ᵐ v ∂volume.restrict (Ioo (0 : ℝ) 1), h v = c) {β : ℝ} (hβ : β ∈ Ioo 0 1) :
    ∫ v in Ioo 0 β, h v < β * ∫ v in Ioo 0 1, h v := by
  set c := h β
  have h1 : IntegrableOn h (Ioo 0 β) := hh.mono_set (Ioo_subset_Ioo le_rfl hβ.2.le)
  have h2 : IntegrableOn h (Ioo β 1) := hh.mono_set (Ioo_subset_Ioo hβ.1.le le_rfl)
  have hle₁ : ∀ v ∈ Ioo 0 β, 0 ≤ c - h v := fun v hv ↦
    sub_nonneg.2 (hmono ⟨hv.1, hv.2.trans hβ.2⟩ hβ hv.2.le)
  have hle₂ : ∀ v ∈ Ioo β 1, 0 ≤ h v - c := fun v hv ↦
    sub_nonneg.2 (hmono hβ ⟨hβ.1.trans hv.1, hv.2⟩ hv.1.le)
  set A := ∫ v in Ioo 0 β, (c - h v) with hAdef
  set B := ∫ v in Ioo β 1, (h v - c) with hBdef
  have hA0 : 0 ≤ A := setIntegral_nonneg measurableSet_Ioo hle₁
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo hle₂
  have hA : A = β * c - ∫ v in Ioo 0 β, h v := by
    rw [hAdef, integral_sub (integrableOn_const (by simp)) h1, setIntegral_const]
    simp [Real.volume_real_Ioo_of_le hβ.1.le]
  have hB : B = (∫ v in Ioo β 1, h v) - (1 - β) * c := by
    rw [hBdef, integral_sub h2 (integrableOn_const (by simp)), setIntegral_const]
    simp [Real.volume_real_Ioo_of_le hβ.2.le]
  rw [← setIntegral_Ioo_add_setIntegral_Ioo hh hβ.1.le hβ.2.le]
  by_contra hle
  replace hle := not_lt.1 hle
  have hA' : A = 0 := by nlinarith [hβ.1, hβ.2, mul_nonneg hβ.1.le hB0]
  have hB' : B = 0 := by nlinarith [hβ.1, hβ.2, mul_nonneg (sub_nonneg.2 hβ.2.le) hA0]
  have hae1 : ∀ᵐ v ∂volume.restrict (Ioo (0 : ℝ) β), h v = c := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hle₁))
      ((integrableOn_const (by simp)).sub h1)).1 hA'] with v hv
    simpa [sub_eq_zero, eq_comm] using hv
  have hae2 : ∀ᵐ v ∂volume.restrict (Ioo β (1 : ℝ)), h v = c := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hle₂))
      (h2.sub (integrableOn_const (by simp)))).1 hB'] with v hv
    simpa [sub_eq_zero] using hv
  refine hnc ⟨c, ?_⟩
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo 0 β ∪ Ioo β 1 ∪ {β} := fun v hv ↦ by
    rcases lt_trichotomy v β with h | h | h
    · exact Or.inl (Or.inl ⟨hv.1, h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨h, hv.2⟩)
  refine ae_restrict_of_ae_restrict_of_subset hsub ?_
  rw [ae_restrict_union_iff, ae_restrict_union_iff]
  exact ⟨⟨hae1, hae2⟩, by simp [c]⟩

end TauCeti
