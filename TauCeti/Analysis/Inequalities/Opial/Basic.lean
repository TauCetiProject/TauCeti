/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Inequalities.Opial.Beesack
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-!
# Opial's inequality

If `g` is absolutely continuous on `[0, a]` with `g 0 = 0`, then

`∫₀^a |g g'| ≤ (a / 2) ∫₀^a g'²`,

and if `f` is absolutely continuous on `[0, h]` with `f 0 = f h = 0`, then

`∫₀^h |f f'| ≤ (h / 4) ∫₀^h f'²`.

The integrals are lower Lebesgue integrals over `(0, a]` and `(0, h]`, so no integrability
hypothesis on `g'²` is needed; for `a ≤ 0` or `h ≤ 0` both sides vanish. Equality holds in the
first inequality exactly when `g x = c x` on `[0, a]` for some real `c`, and in the second exactly
when `f x = c min(x, h - x)` on `[0, h]`. Equality forces `∫₀^a g'²` to be finite, since the left
sides are always finite; for `a ≤ 0` or `h ≤ 0` both sides of each equivalence hold.

## Main results

* `AbsolutelyContinuousOnInterval.opial_half`: Opial's inequality for a function vanishing at `0`.
* `AbsolutelyContinuousOnInterval.opial_half_eq_iff`: its equality case, the linear functions.
* `AbsolutelyContinuousOnInterval.opial`: Opial's inequality for a function vanishing at both
  endpoints.
* `AbsolutelyContinuousOnInterval.opial_eq_iff`: its equality case, the multiples of the tent
  function `min x (h - x)`.

## Proof route

The one-endpoint form and its equality case are Beesack's weighted inequality for the constant
weight `1` (`AbsolutelyContinuousOnInterval.opial_beesack` and
`AbsolutelyContinuousOnInterval.opial_beesack_eq_iff`).
Opial's inequality applies the one-endpoint form on `[0, h / 2]` to `f` and to `y ↦ f (h - y)`,
which is absolutely continuous (`AbsolutelyContinuousOnInterval.comp_affine`); the reflection
`y ↦ h - y`, which preserves Lebesgue measure
(`MeasureTheory.Measure.measurePreserving_sub_left`), moves the second half of `(0, h]` onto
`(0, h / 2]`
(`MeasureTheory.MeasurePreserving.setLIntegral_comp_preimage_emb`). Equality in Opial's inequality
forces equality on both halves, and the two linear pieces agree at `h / 2`.

## References

* D. S. Mitrinović, *Analytic Inequalities*, Grundlehren 165, Springer, Berlin, 1970, §2.23.2,
  Theorems 1, 2 and 2′, p. 154; Mallows' proof, p. 155.
-/

public section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace AbsolutelyContinuousOnInterval

variable {g : ℝ → ℝ} {a : ℝ}

/- For the weight `p = 1`, the right side of Beesack's inequality is `(a / 2) ∫₀^a g'²`. -/
private theorem lintegral_mul_lintegral_div_two_of_weight_one :
    (∫⁻ _ in Ioc 0 a, ENNReal.ofReal (1 : ℝ)⁻¹) *
        (∫⁻ x in Ioc 0 a, ENNReal.ofReal 1 * ‖deriv g x‖ₑ ^ 2) / 2 =
      ENNReal.ofReal (a / 2) * ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2 := by
  simp only [inv_one, ENNReal.ofReal_one, one_mul, setLIntegral_const, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.mul_div_right_comm]

/-- **Opial's inequality with one endpoint.** If `g` is absolutely continuous on `[0, a]` and
`g 0 = 0`, then `∫₀^a |g g'| ≤ (a / 2) ∫₀^a g'²`, the integrals being lower integrals over
`(0, a]`. -/
theorem opial_half (hg : AbsolutelyContinuousOnInterval g 0 a) (hg0 : g 0 = 0) :
    ∫⁻ x in Ioc 0 a, ‖g x * deriv g x‖ₑ ≤
      ENNReal.ofReal (a / 2) * ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2 :=
  (hg.opial_beesack hg0 (p := fun _ ↦ 1) (ae_of_all _ fun _ ↦ one_pos) aemeasurable_const).trans_eq
    lintegral_mul_lintegral_div_two_of_weight_one

/-- **The equality case of Opial's inequality with one endpoint.** If `g` is absolutely
continuous on `[0, a]` and `g 0 = 0`, then `∫₀^a |g g'| = (a / 2) ∫₀^a g'²` if and only if
`g x = c x` on `[0, a]` for some real `c`. For `a ≤ 0` both sides hold. -/
theorem opial_half_eq_iff (hg : AbsolutelyContinuousOnInterval g 0 a) (hg0 : g 0 = 0) :
    ∫⁻ x in Ioc 0 a, ‖g x * deriv g x‖ₑ =
      ENNReal.ofReal (a / 2) * ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2 ↔
      ∃ c : ℝ, ∀ x ∈ Icc 0 a, g x = c * x := by
  have h := hg.opial_beesack_eq_iff hg0 (p := fun _ ↦ 1) (ae_of_all _ fun _ ↦ one_pos)
    aemeasurable_const
  rw [lintegral_mul_lintegral_div_two_of_weight_one] at h
  simpa only [inv_one, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] using h

variable {f : ℝ → ℝ} {h : ℝ}

/- The reflection `y ↦ f (h - y)` of a function absolutely continuous on `[0, h]` is absolutely
continuous on `[0, h / 2]`. -/
private theorem absolutelyContinuousOnInterval_sub_half
    (hf : AbsolutelyContinuousOnInterval f 0 h) :
    AbsolutelyContinuousOnInterval (fun y ↦ f (h - y)) 0 (h / 2) := by
  have := hf.comp_affine (-1) h (a := 0) (b := h / 2) fun y hy ↦ by
    rcases mem_uIcc.1 hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · exact mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩)
    · exact mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩)
  simpa [Function.comp_def, neg_one_mul, neg_add_eq_sub] using this

/- A function absolutely continuous on `[0, h]` is absolutely continuous on `[0, h / 2]`. -/
private theorem absolutelyContinuousOnInterval_half (hf : AbsolutelyContinuousOnInterval f 0 h) :
    AbsolutelyContinuousOnInterval f 0 (h / 2) :=
  hf.mono (uIcc_subset_uIcc left_mem_uIcc <| by
    rcases le_total 0 h with hh | hh
    · exact mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩)
    · exact mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩))

/- Both sides of Opial's inequality on `(0, h]` are the sums of the two sides of `opial_half` on
`(0, h / 2]` for `f` and for its reflection `y ↦ f (h - y)`. -/
private theorem opial_split :
    ∫⁻ x in Ioc 0 h, ‖f x * deriv f x‖ₑ = (∫⁻ x in Ioc 0 (h / 2), ‖f x * deriv f x‖ₑ) +
      ∫⁻ y in Ioc 0 (h / 2), ‖f (h - y) * deriv (fun y ↦ f (h - y)) y‖ₑ ∧
    ENNReal.ofReal (h / 4) * ∫⁻ x in Ioc 0 h, ‖deriv f x‖ₑ ^ 2 =
      ENNReal.ofReal (h / 2 / 2) * (∫⁻ x in Ioc 0 (h / 2), ‖deriv f x‖ₑ ^ 2) +
      ENNReal.ofReal (h / 2 / 2) * ∫⁻ y in Ioc 0 (h / 2), ‖deriv (fun y ↦ f (h - y)) y‖ₑ ^ 2 := by
  rcases lt_or_ge h 0 with hh | hh
  · simp [Ioc_eq_empty (not_lt.2 hh.le), Ioc_eq_empty (not_lt.2 (by linarith : h / 2 ≤ 0))]
  have hh2 : 0 ≤ h / 2 := by positivity
  have hsplit : Ioc 0 h = Ioc 0 (h / 2) ∪ Ioc (h / 2) h :=
    (Ioc_union_Ioc_eq_Ioc hh2 (by linarith)).symm
  have hdisj : Disjoint (Ioc 0 (h / 2)) (Ioc (h / 2) h) := Ioc_disjoint_Ioc_of_le le_rfl
  -- Reflect `(0, h / 2]` onto `[h / 2, h)`, which differs from `(h / 2, h]` by a null set.
  have hST : (fun y ↦ h - y) ⁻¹' Ico (h / 2) h = Ioc 0 (h / 2) := by
    ext y
    simp only [mem_preimage, mem_Ico, mem_Ioc]
    constructor <;> intro hy <;> constructor <;> linarith [hy.1, hy.2]
  have hpres := Measure.measurePreserving_sub_left (volume : Measure ℝ) h
  have hemb := (MeasurableEquiv.subLeft h).measurableEmbedding
  have hrefl := hpres.setLIntegral_comp_preimage_emb hemb (fun x ↦ ‖f x * deriv f x‖ₑ)
    (Ico (h / 2) h)
  have hrefl' := hpres.setLIntegral_comp_preimage_emb hemb (fun x ↦ ‖deriv f x‖ₑ ^ 2)
    (Ico (h / 2) h)
  rw [hST, setLIntegral_congr Ico_ae_eq_Ioc] at hrefl hrefl'
  simp only [deriv_comp_const_sub, mul_neg, eNorm_neg]
  have hquarter : h / 2 / 2 = h / 4 := by ring
  rw [hsplit, lintegral_union measurableSet_Ioc hdisj, lintegral_union measurableSet_Ioc hdisj,
    hrefl, hrefl', hquarter, mul_add]
  exact ⟨rfl, rfl⟩

/-- **Opial's inequality.** If `f` is absolutely continuous on `[0, h]` and `f 0 = f h = 0`, then
`∫₀^h |f f'| ≤ (h / 4) ∫₀^h f'²`, the integrals being lower integrals over `(0, h]`. -/
theorem opial (hf : AbsolutelyContinuousOnInterval f 0 h) (hf0 : f 0 = 0) (hfh : f h = 0) :
    ∫⁻ x in Ioc 0 h, ‖f x * deriv f x‖ₑ ≤
      ENNReal.ofReal (h / 4) * ∫⁻ x in Ioc 0 h, ‖deriv f x‖ₑ ^ 2 := by
  obtain ⟨hL, hR⟩ := opial_split (f := f)
  rw [hL, hR]
  exact add_le_add (opial_half (absolutelyContinuousOnInterval_half hf) hf0)
    (opial_half (absolutelyContinuousOnInterval_sub_half hf) (by simpa using hfh))

/-- **The equality case of Opial's inequality.** If `f` is absolutely continuous on `[0, h]` and
`f 0 = f h = 0`, then `∫₀^h |f f'| = (h / 4) ∫₀^h f'²` if and only if `f x = c min(x, h - x)` on
`[0, h]` for some real `c`. For `h ≤ 0` both sides hold. -/
theorem opial_eq_iff (hf : AbsolutelyContinuousOnInterval f 0 h) (hf0 : f 0 = 0)
    (hfh : f h = 0) :
    ∫⁻ x in Ioc 0 h, ‖f x * deriv f x‖ₑ =
      ENNReal.ofReal (h / 4) * ∫⁻ x in Ioc 0 h, ‖deriv f x‖ₑ ^ 2 ↔
      ∃ c : ℝ, ∀ x ∈ Icc 0 h, f x = c * min x (h - x) := by
  rcases le_or_gt h 0 with hh | hh
  · refine iff_of_true (by simp [Ioc_eq_empty (not_lt.2 hh)]) ⟨0, fun x hx ↦ ?_⟩
    rw [le_antisymm (hx.2.trans hh) hx.1, hf0, zero_mul]
  have hh2 : 0 < h / 2 := by positivity
  have hl := absolutelyContinuousOnInterval_half hf
  have hr := absolutelyContinuousOnInterval_sub_half hf
  have hr0 : f (h - 0) = 0 := by simpa using hfh
  obtain ⟨hL, hR⟩ := opial_split (f := f)
  rw [hL, hR]
  constructor
  · intro heq
    -- Equality holds on both halves, since both left sides are finite.
    have h1 := opial_half hl hf0
    have h2 := opial_half hr hr0
    have hfin {g : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g 0 (h / 2)) (hg0 : g 0 = 0) :
        ∫⁻ x in Ioc 0 (h / 2), ‖g x * deriv g x‖ₑ ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.div_ne_top (ENNReal.pow_ne_top
        hg.intervalIntegrable_deriv.1.2.ne) two_ne_zero) (lintegral_eNorm_mul_deriv_le hg hg0)
    have e1 := le_antisymm h1 (not_lt.1 fun hlt ↦
      (ENNReal.add_lt_add_of_lt_of_le (hfin hr hr0) hlt h2).ne heq)
    have e2 := le_antisymm h2 (not_lt.1 fun hlt ↦
      (ENNReal.add_lt_add_of_le_of_lt (hfin hl hf0) h1 hlt).ne heq)
    obtain ⟨c₁, hc₁⟩ := (opial_half_eq_iff hl hf0).1 e1
    obtain ⟨c₂, hc₂⟩ := (opial_half_eq_iff hr hr0).1 e2
    -- The two linear pieces agree at `h / 2`.
    have hmid : c₂ = c₁ := by
      have := hc₂ (h / 2) (right_mem_Icc.2 hh2.le)
      rw [sub_half, hc₁ (h / 2) (right_mem_Icc.2 hh2.le)] at this
      exact (mul_right_cancel₀ hh2.ne' this).symm
    refine ⟨c₁, fun x hx ↦ ?_⟩
    rcases le_total x (h / 2) with hx2 | hx2
    · rw [min_eq_left (by linarith), hc₁ x ⟨hx.1, hx2⟩]
    · have := hc₂ (h - x) ⟨by linarith [hx.2], by linarith⟩
      rw [sub_sub_cancel] at this
      rw [min_eq_right (by linarith), this, hmid]
  · rintro ⟨c, hc⟩
    rw [(opial_half_eq_iff hl hf0).2 ⟨c, fun x hx ↦ by
        rw [hc x ⟨hx.1, by linarith [hx.2]⟩, min_eq_left (by linarith [hx.2])]⟩,
      (opial_half_eq_iff hr hr0).2 ⟨c, fun y hy ↦ by
        rw [hc (h - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩, sub_sub_cancel,
          min_eq_right (by linarith [hy.2])]⟩]

end AbsolutelyContinuousOnInterval
