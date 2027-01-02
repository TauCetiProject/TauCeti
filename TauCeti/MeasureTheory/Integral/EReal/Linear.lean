/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.EReal.Basic
import TauCeti.Data.EReal.PosNegPart

/-!
# Linearity of the integral of extended-real functions

The integral `MeasureTheory.erealIntegral μ f` of `f : α → EReal` is `∫⁻ f⁺ - ∫⁻ f⁻`, computed in
`EReal`, where `⊤ - ⊤ = ⊥`. This file proves that if `f = u - v` for two almost everywhere
measurable functions `u` and `v` with values in `ℝ≥0∞`, one of which has finite integral, then the
integral of `f` is `∫⁻ u - ∫⁻ v`. It deduces that the integral is linear as long as no indeterminate
form appears in the integrals.

In the theorems on the integral of a sum or of a difference, the two functions are almost everywhere
measurable. The other conditions bear on the integrals: for a sum they must not be opposite
infinities, for a difference they must not be the same infinity, and one of the two summands, or the
function that is subtracted, must be `EIntegrable`. The last condition cannot be dropped: if `f` is
real-valued and `∫⁻ f⁺ = ∫⁻ f⁻ = ∞`, then `f` and `-f` both have integral `⊥`, but the integral of
`f + -f = 0` is `0`.

These conditions allow the pointwise forms `⊤ + ⊥` and `⊤ - ⊤` on a set of positive measure, in
which case one of the two functions is not `EIntegrable`. The form `⊥ - ⊥` can occur only on a null
set: otherwise both integrals would be `⊥`.

## Main statements

* `MeasureTheory.erealIntegral_coe_sub_coe`: the integral of `u - v`, for almost everywhere
  measurable `u v : α → ℝ≥0∞`, is `∫⁻ u - ∫⁻ v` if one of these two integrals is finite;
* `MeasureTheory.erealIntegral_add`, `MeasureTheory.erealIntegral_sub`: the integral of a sum or of
  a difference of almost everywhere measurable functions, under the conditions above;
* `MeasureTheory.erealIntegral_add_of_ne_bot`: the integral of a sum of almost everywhere measurable
  functions when neither integral is `⊥`;
* `MeasureTheory.le_erealIntegral_add`: the sum of the integrals is at most the integral of the sum,
  without conditions on the integrals;
* `MeasureTheory.erealIntegral_add_coe_const`: for a finite measure, the integral of the sum of a
  function and a real constant;
* `MeasureTheory.EIntegrable.add`, `MeasureTheory.EIntegrable.sub`: sums and differences of
  `EIntegrable` functions are `EIntegrable` if no indeterminate form appears in the integrals;
* `MeasureTheory.erealIntegral_coe_mul`: the integral of a real multiple of a function with a
  positive or a negative part of finite integral.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2025 Gaëtan Serré:
files `Statlib/ForMathlib/MeasureTheory/Integral/EReal/EIntegrable.lean` and
`Statlib/ForMathlib/MeasureTheory/Integral/EReal/EIntegral.lean` by Gaëtan Serré and Rémy Degenne,
declarations `EIntegrable.real_const_mul`, `eintegral_coe_ennreal_sub`, `eintegral_add`,
`eintegral_add'`, `eintegral_sub`, `eintegral_sub'`, `eintegral_real_const_mul_of_nonneg`,
`eintegral_real_const_mul`.
There `EIntegrable` does not include measurability, and `eintegral_add` assumes that the second
function is `EIntegrable`; here either of the two may be.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → EReal}

/-! ### Differences of functions with values in `ℝ≥0∞` -/

/-- **Independence of the decomposition.** The integral of a difference `u - v` of two almost
everywhere measurable functions with values in `ℝ≥0∞` is `∫⁻ u - ∫⁻ v`, provided that one of these
integrals is finite; `u` and `v` need not be the positive and negative parts of `u - v`. -/
theorem erealIntegral_coe_sub_coe {u v : α → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (h : ∫⁻ x, u x ∂μ ≠ ∞ ∨ ∫⁻ x, v x ∂μ ≠ ∞) :
    erealIntegral μ (fun x ↦ (u x : EReal) - v x) =
      ((∫⁻ x, u x ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ x, v x ∂μ : ℝ≥0∞) : EReal) := by
  -- Integrate the identity `(u - v)⁺ + v = (u - v)⁻ + u` and rearrange it.
  have h_eq : ∫⁻ x, ((u x : EReal) - v x).toENNReal ∂μ + ∫⁻ x, v x ∂μ =
      ∫⁻ x, (-((u x : EReal) - v x)).toENNReal ∂μ + ∫⁻ x, u x ∂μ := by
    rw [← lintegral_add_right' _ hv, ← lintegral_add_right' _ hu]
    simp_rw [EReal.toENNReal_coe_sub_coe_add]
  rw [erealIntegral_def]
  refine EReal.coe_ennreal_sub_eq_coe_ennreal_sub_of_add_eq_add h_eq (h.imp (fun h ↦ ⟨?_, h⟩)
    fun h ↦ ⟨?_, h⟩)
  · exact ne_top_of_le_ne_top h (lintegral_mono fun x ↦ EReal.toENNReal_coe_sub_coe_le _ _)
  · exact ne_top_of_le_ne_top h (lintegral_mono fun x ↦ EReal.toENNReal_neg_coe_sub_coe_le _ _)

/-! ### Sums and differences -/

/-- The integral of a sum of almost everywhere measurable functions is the sum of the integrals if
both positive parts, or both negative parts, have finite integral. -/
private theorem erealIntegral_add_of_lintegral_ne_top (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ)
    (h : (∫⁻ x, (f x).toENNReal ∂μ ≠ ∞ ∧ ∫⁻ x, (g x).toENNReal ∂μ ≠ ∞) ∨
      (∫⁻ x, (-f x).toENNReal ∂μ ≠ ∞ ∧ ∫⁻ x, (-g x).toENNReal ∂μ ≠ ∞)) :
    erealIntegral μ (fun x ↦ f x + g x) = erealIntegral μ f + erealIntegral μ g := by
  have hf' : AEMeasurable (fun x ↦ (f x).toENNReal) μ := hf.ereal_toENNReal
  have hfn : AEMeasurable (fun x ↦ (-f x).toENNReal) μ := hf.neg.ereal_toENNReal
  have h_split (a b c d : ℝ≥0∞) : (((a + b : ℝ≥0∞) : EReal) - ((c + d : ℝ≥0∞) : EReal)) =
      ((a : EReal) - c) + ((b : EReal) - d) := by
    rw [EReal.coe_ennreal_add, EReal.coe_ennreal_add,
      EReal.add_sub_add_comm (.inl (by simp)) (.inr (by simp))]
  -- Write `f + g` as the difference of `f⁺ + g⁺` and `f⁻ + g⁻`.
  have h_eq (x : α) : f x + g x = (((f x).toENNReal + (g x).toENNReal : ℝ≥0∞) : EReal) -
      (((-f x).toENNReal + (-g x).toENNReal : ℝ≥0∞) : EReal) := by
    rw [h_split, EReal.coe_toENNReal_sub_coe_toENNReal_neg,
      EReal.coe_toENNReal_sub_coe_toENNReal_neg]
  simp_rw [h_eq]
  rw [erealIntegral_coe_sub_coe (by fun_prop) (by fun_prop), lintegral_add_left' hf',
    lintegral_add_left' hfn, h_split, erealIntegral_def, erealIntegral_def]
  rw [lintegral_add_left' hf', lintegral_add_left' hfn]
  simpa [ENNReal.add_eq_top] using h

/-- If the negative part of `f` has infinite integral and the positive part of `g` finite integral,
and `g` is almost everywhere measurable, then the integral of `f + g` is `⊥`. -/
private theorem erealIntegral_add_eq_bot (hg : AEMeasurable g μ) (hf : erealIntegral μ f = ⊥)
    (hg' : ∫⁻ x, (g x).toENNReal ∂μ ≠ ∞) : erealIntegral μ (fun x ↦ f x + g x) = ⊥ := by
  rw [erealIntegral_eq_bot_iff] at hf ⊢
  have h : ∫⁻ x, (-f x).toENNReal ∂μ ≤
      ∫⁻ x, (-(f x + g x)).toENNReal ∂μ + ∫⁻ x, (g x).toENNReal ∂μ := by
    rw [← lintegral_add_right' _ hg.ereal_toENNReal]
    exact lintegral_mono fun x ↦ EReal.toENNReal_neg_le_toENNReal_neg_add_add _ _
  rw [hf, top_le_iff, ENNReal.add_eq_top] at h
  exact h.resolve_right hg'

/-- **Additivity of the integral.** For almost everywhere measurable `f` and `g`, the integral of
`f + g` is the sum of the integrals if `f` or `g` is `EIntegrable` and the two integrals are not
opposite infinities. If neither integral is `⊥`, see `MeasureTheory.erealIntegral_add_of_ne_bot`;
if the integral of `g` is finite, see `MeasureTheory.erealIntegral_add_of_ne_bot_of_ne_top`. -/
theorem erealIntegral_add (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (h : EIntegrable f μ ∨ EIntegrable g μ)
    (h_bot_top : erealIntegral μ f ≠ ⊥ ∨ erealIntegral μ g ≠ ⊤)
    (h_top_bot : erealIntegral μ f ≠ ⊤ ∨ erealIntegral μ g ≠ ⊥) :
    erealIntegral μ (fun x ↦ f x + g x) = erealIntegral μ f + erealIntegral μ g := by
  have h' := h.imp (·.lintegral_ne_top_or) (·.lintegral_ne_top_or)
  by_cases hfg : erealIntegral μ f = ⊥ ∧ ∫⁻ x, (g x).toENNReal ∂μ ≠ ∞
  · rw [erealIntegral_add_eq_bot hg hfg.1 hfg.2, hfg.1, EReal.bot_add]
  by_cases hgf : erealIntegral μ g = ⊥ ∧ ∫⁻ x, (f x).toENNReal ∂μ ≠ ∞
  · simp_rw [add_comm (f _)]
    rw [erealIntegral_add_eq_bot hf hgf.1 hgf.2, hgf.1, EReal.add_bot]
  -- In the remaining cases both positive parts or both negative parts have finite integral.
  refine erealIntegral_add_of_lintegral_ne_top hf hg ?_
  simp only [ne_eq, erealIntegral_eq_bot_iff, erealIntegral_eq_top_iff] at *
  tauto

/-- For almost everywhere measurable `f` and `g`, the integral of `f + g` is the sum of the
integrals if neither of them is `⊥`. -/
theorem erealIntegral_add_of_ne_bot (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hf_bot : erealIntegral μ f ≠ ⊥) (hg_bot : erealIntegral μ g ≠ ⊥) :
    erealIntegral μ (fun x ↦ f x + g x) = erealIntegral μ f + erealIntegral μ g :=
  erealIntegral_add hf hg (.inl (eintegrable_of_erealIntegral_ne_bot hf hf_bot)) (.inl hf_bot)
    (.inr hg_bot)

/-- **Superadditivity of the integral.** For almost everywhere measurable `f` and `g`, the sum of
the integrals is at most the integral of `f + g`, whatever the two integrals are: if one of them is
`⊥`, then so is their sum. The inequality may be strict: if both parts of a real function `f` have
infinite integral, then the integrals of `f` and `-f` are `⊥`, and that of `f + -f` is `0`. -/
theorem le_erealIntegral_add (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    erealIntegral μ f + erealIntegral μ g ≤ erealIntegral μ (fun x ↦ f x + g x) := by
  by_cases hf_bot : erealIntegral μ f = ⊥
  · simp [hf_bot]
  by_cases hg_bot : erealIntegral μ g = ⊥
  · simp [hg_bot]
  exact (erealIntegral_add_of_ne_bot hf hg hf_bot hg_bot).ge

/-- For almost everywhere measurable `f` and `g`, the integral of `f + g` is the sum of the
integrals if the integral of `g` is finite, whatever the integral of `f` is. -/
theorem erealIntegral_add_of_ne_bot_of_ne_top (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hg_bot : erealIntegral μ g ≠ ⊥) (hg_top : erealIntegral μ g ≠ ⊤) :
    erealIntegral μ (fun x ↦ f x + g x) = erealIntegral μ f + erealIntegral μ g :=
  erealIntegral_add hf hg (.inr (eintegrable_of_erealIntegral_ne_bot hg hg_bot)) (.inr hg_top)
    (.inr hg_bot)

/-- For a finite measure, adding a real constant `c` to an almost everywhere measurable function
adds `μ(α) c` to its integral. Nothing is assumed about the integral of the function. -/
theorem erealIntegral_add_coe_const [IsFiniteMeasure μ] (hf : AEMeasurable f μ) (c : ℝ) :
    erealIntegral μ (fun x ↦ f x + c) =
      erealIntegral μ f + ((μ.real Set.univ * c : ℝ) : EReal) := by
  have h : erealIntegral μ (fun _ ↦ (c : EReal)) = ((μ.real Set.univ * c : ℝ) : EReal) := by
    rw [erealIntegral_const, EReal.coe_mul]
  rw [erealIntegral_add_of_ne_bot_of_ne_top hf aemeasurable_const (h ▸ EReal.coe_ne_bot _)
    (h ▸ EReal.coe_ne_top _), h]

/-- For an almost everywhere measurable `f` and an `EIntegrable` function `g`, the integral of
`f - g` is the difference of the integrals if these are not the same infinity. If the integral of
`g` is finite, see `MeasureTheory.erealIntegral_sub_of_ne_bot_of_ne_top`. -/
theorem erealIntegral_sub (hf : AEMeasurable f μ) (hg : EIntegrable g μ)
    (h_top : erealIntegral μ f ≠ ⊤ ∨ erealIntegral μ g ≠ ⊤)
    (h_bot : erealIntegral μ f ≠ ⊥ ∨ erealIntegral μ g ≠ ⊥) :
    erealIntegral μ (fun x ↦ f x - g x) = erealIntegral μ f - erealIntegral μ g := by
  have hneg : erealIntegral μ (fun x ↦ -g x) = -erealIntegral μ g :=
    erealIntegral_neg hg.lintegral_ne_top_or
  simp_rw [sub_eq_add_neg, ← hneg]
  refine erealIntegral_add hf hg.neg.aemeasurable (.inr hg.neg) ?_ ?_
  · rwa [hneg, ne_eq (-_), EReal.neg_eq_top_iff]
  · rwa [hneg, ne_eq (-_), EReal.neg_eq_bot_iff]

/-- For almost everywhere measurable `f` and `g`, the integral of `f - g` is the difference of the
integrals if the integral of `g` is finite, whatever the integral of `f` is. -/
theorem erealIntegral_sub_of_ne_bot_of_ne_top (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hg_bot : erealIntegral μ g ≠ ⊥) (hg_top : erealIntegral μ g ≠ ⊤) :
    erealIntegral μ (fun x ↦ f x - g x) = erealIntegral μ f - erealIntegral μ g :=
  erealIntegral_sub hf (eintegrable_of_erealIntegral_ne_bot hg hg_bot) (.inr hg_top) (.inr hg_bot)

/-- The sum of two `EIntegrable` functions is `EIntegrable` if their integrals are not opposite
infinities. -/
theorem EIntegrable.add (hf : EIntegrable f μ) (hg : EIntegrable g μ)
    (h_bot_top : erealIntegral μ f ≠ ⊥ ∨ erealIntegral μ g ≠ ⊤)
    (h_top_bot : erealIntegral μ f ≠ ⊤ ∨ erealIntegral μ g ≠ ⊥) :
    EIntegrable (fun x ↦ f x + g x) μ := by
  have hf' := hf.lintegral_ne_top_or
  have hg' := hg.lintegral_ne_top_or
  have hf_meas := hf.aemeasurable
  have hg_meas := hg.aemeasurable
  -- Both positive parts or both negative parts have finite integral.
  have h : (∫⁻ x, (f x).toENNReal ∂μ ≠ ∞ ∧ ∫⁻ x, (g x).toENNReal ∂μ ≠ ∞) ∨
      (∫⁻ x, (-f x).toENNReal ∂μ ≠ ∞ ∧ ∫⁻ x, (-g x).toENNReal ∂μ ≠ ∞) := by
    simp only [ne_eq, erealIntegral_eq_bot_iff, erealIntegral_eq_top_iff] at *
    tauto
  refine ⟨by fun_prop, h.imp (fun h ↦ ?_) fun h ↦ ?_⟩
  · refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 h) ?_
    rw [← lintegral_add_left' hf_meas.ereal_toENNReal]
    exact lintegral_mono fun x ↦ EReal.toENNReal_add_le
  · refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 h) ?_
    have hfn : AEMeasurable (fun x ↦ (-f x).toENNReal) μ := hf_meas.neg.ereal_toENNReal
    rw [← lintegral_add_left' hfn]
    exact lintegral_mono fun x ↦ EReal.toENNReal_neg_add_le _ _

/-- The difference of two `EIntegrable` functions is `EIntegrable` if their integrals are not the
same infinity. -/
theorem EIntegrable.sub (hf : EIntegrable f μ) (hg : EIntegrable g μ)
    (h_top : erealIntegral μ f ≠ ⊤ ∨ erealIntegral μ g ≠ ⊤)
    (h_bot : erealIntegral μ f ≠ ⊥ ∨ erealIntegral μ g ≠ ⊥) :
    EIntegrable (fun x ↦ f x - g x) μ := by
  have hneg : erealIntegral μ (fun x ↦ -g x) = -erealIntegral μ g :=
    erealIntegral_neg hg.lintegral_ne_top_or
  simp_rw [sub_eq_add_neg]
  refine hf.add hg.neg ?_ ?_
  · rwa [hneg, ne_eq (-_), EReal.neg_eq_top_iff]
  · rwa [hneg, ne_eq (-_), EReal.neg_eq_bot_iff]

/-! ### Real multiples -/

/-- The integral of a nonnegative real multiple of `f` is that multiple of the integral, without any
measurability or integrability assumption. -/
theorem erealIntegral_coe_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (f : α → EReal) :
    erealIntegral μ (fun x ↦ (c : EReal) * f x) = (c : EReal) * erealIntegral μ f := by
  have hc' : (0 : EReal) ≤ c := EReal.coe_nonneg.2 hc
  rw [erealIntegral_def, erealIntegral_def,
    EReal.mul_sub_of_nonneg_of_ne_top hc' (EReal.coe_ne_top c)]
  simp [← mul_neg, EReal.toENNReal_mul hc', lintegral_const_mul', hc]

/-- The integral of a real multiple of `f` is that multiple of the integral, provided that the
positive or the negative part of `f` has finite integral; `f` need not be measurable. For a
nonnegative multiple the hypothesis is not needed, see
`MeasureTheory.erealIntegral_coe_mul_of_nonneg`. -/
theorem erealIntegral_coe_mul (c : ℝ)
    (h : ∫⁻ x, (f x).toENNReal ∂μ ≠ ∞ ∨ ∫⁻ x, (-f x).toENNReal ∂μ ≠ ∞) :
    erealIntegral μ (fun x ↦ (c : EReal) * f x) = (c : EReal) * erealIntegral μ f := by
  rcases le_total 0 c with hc | hc
  · exact erealIntegral_coe_mul_of_nonneg hc f
  · simpa [erealIntegral_neg h] using
      erealIntegral_coe_mul_of_nonneg (μ := μ) (neg_nonneg.2 hc) (-f)

/-- A real multiple of an `EIntegrable` function is `EIntegrable`. -/
theorem EIntegrable.coe_mul (hf : EIntegrable f μ) (c : ℝ) :
    EIntegrable (fun x ↦ (c : EReal) * f x) μ := by
  have key {c : ℝ} (hc : 0 ≤ c) {f : α → EReal} (hf : EIntegrable f μ) :
      EIntegrable (fun x ↦ (c : EReal) * f x) μ := by
    have hc' : (0 : EReal) ≤ c := EReal.coe_nonneg.2 hc
    refine ⟨hf.aemeasurable.const_mul _,
      hf.lintegral_ne_top_or.imp (fun h ↦ ?_) fun h ↦ ?_⟩ <;>
      simp [← mul_neg, EReal.toENNReal_mul hc', lintegral_const_mul', ENNReal.mul_eq_top, h]
  rcases le_total 0 c with hc | hc
  · exact key hc hf
  · simpa using key (neg_nonneg.2 hc) hf.neg

end MeasureTheory
