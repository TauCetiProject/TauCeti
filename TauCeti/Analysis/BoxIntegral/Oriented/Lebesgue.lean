/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Oriented.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# The Henstock–Kurzweil integral and the Lebesgue integral

A real function that is Henstock–Kurzweil integrable on an interval and bounded below almost
everywhere by a Lebesgue integrable function is Lebesgue integrable there. Consequently a function
is Lebesgue integrable on an interval exactly when both it and its modulus are
Henstock–Kurzweil integrable, and exactly when its restriction to every measurable set is
Henstock–Kurzweil integrable.

The intervals are the unoriented intervals `uIcc a b`, so that the statements hold for both
orientations of the endpoints.

## Main results

* `TauCeti.BoxIntegral.HenstockIntervalIntegrable.integrableOn_Icc_of_ae_nonneg`: for `a ≤ b`, an
  almost everywhere nonnegative Henstock–Kurzweil integrable function on `[a, b]` is Lebesgue
  integrable there;
* `TauCeti.BoxIntegral.HenstockIntervalIntegrable.integrableOn_of_ae_le`: a Henstock–Kurzweil
  integrable function bounded below almost everywhere by a Lebesgue integrable function is
  Lebesgue integrable;
* `TauCeti.BoxIntegral.integrableOn_iff_henstockIntervalIntegrable_abs`: Lebesgue integrability
  is Henstock–Kurzweil integrability of the function and of its modulus;
* `TauCeti.BoxIntegral.integrableOn_iff_forall_henstockIntervalIntegrable_indicator`: Lebesgue
  integrability is Henstock–Kurzweil integrability of the restriction to every measurable set.

## Implementation notes

For an almost everywhere nonnegative integrable `f` on `[a, b]`, its primitive `F` is monotone by
the monotonicity of the integral, so its derivative is Lebesgue integrable
(`MonotoneOn.intervalIntegrable_deriv`), and the derivative is `f` almost everywhere
(`TauCeti.BoxIntegral.ae_hasDerivAt_henstockPrimitive`). The lower bound `g` is reduced to this
case through `f - g`, which is Henstock–Kurzweil integrable since `g` is. For the restrictions,
`f` agrees almost everywhere with a measurable function `f'`, and the restrictions of `f` to the
measurable sets `{f' ≥ 0}` and `{f' < 0}` are bounded below by `0` and above by `0`
respectively.

## References

* V. I. Bogachev, *Measure Theory*, Vol. 1, Springer, 2007, Corollary 5.7.11, p. 358, and
  Corollary 5.7.12, p. 359.
-/

public section

open MeasureTheory Set

namespace TauCeti.BoxIntegral

variable {f g : ℝ → ℝ} {a b : ℝ}

/-- An almost everywhere nonnegative Henstock–Kurzweil integrable function on `[a, b]`,
`a ≤ b`, is Lebesgue integrable there: its primitive is monotone, and its derivative is the
function almost everywhere. -/
theorem HenstockIntervalIntegrable.integrableOn_Icc_of_ae_nonneg (hab : a ≤ b)
    (hf : HenstockIntervalIntegrable f a b) (h0 : ∀ᵐ x, x ∈ Icc a b → 0 ≤ f x) :
    IntegrableOn f (Icc a b) := by
  obtain ⟨F, hF⟩ := hf.exists_primitive
  have hmono : MonotoneOn F (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro u hu v hv huv
    refine sub_nonneg.1 ((hasHenstockIntervalIntegral_sub_of_primitive hF hu hv).nonneg_of_ae huv
      (h0.mono fun x hx hxI ↦ hx ⟨hu.1.trans hxI.1.le, hxI.2.trans hv.2⟩))
  have hd : IntegrableOn (deriv F) (Icc a b) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hmono.intervalIntegrable_deriv
  refine hd.congr_fun_ae ?_
  rw [Filter.EventuallyEq, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (ae_hasDerivAt_henstockPrimitive hF)] with x hx hdx
  exact (hdx hx).deriv

/-- **Lower bounds.** A Henstock–Kurzweil integrable function between `a` and `b` that is almost
everywhere at least a Lebesgue integrable function on `uIcc a b` is Lebesgue integrable on
`uIcc a b`. -/
theorem HenstockIntervalIntegrable.integrableOn_of_ae_le (hf : HenstockIntervalIntegrable f a b)
    (hg : IntegrableOn g (uIcc a b)) (hgf : ∀ᵐ x, x ∈ uIcc a b → g x ≤ f x) :
    IntegrableOn f (uIcc a b) := by
  wlog hab : a ≤ b generalizing a b
  · rw [uIcc_comm] at hg hgf ⊢
    exact this hf.symm hg hgf (le_of_not_ge hab)
  have hgH := hg.intervalIntegrable.hasHenstockIntervalIntegral.henstockIntervalIntegrable
  rw [uIcc_of_le hab] at hg hgf ⊢
  have h := (hf.sub hgH).integrableOn_Icc_of_ae_nonneg hab
    (hgf.mono fun x h hx ↦ sub_nonneg.2 (h hx))
  exact (h.add hg).congr_fun (fun x _ ↦ sub_add_cancel (f x) (g x)) measurableSet_Icc

/-- **Absolute integrability.** A function is Lebesgue integrable on `uIcc a b` if and only if it
and its modulus are Henstock–Kurzweil integrable between `a` and `b`. -/
theorem integrableOn_iff_henstockIntervalIntegrable_abs :
    IntegrableOn f (uIcc a b) ↔
      HenstockIntervalIntegrable f a b ∧ HenstockIntervalIntegrable (fun x ↦ |f x|) a b := by
  refine ⟨fun h ↦ ⟨h.intervalIntegrable.hasHenstockIntervalIntegral.henstockIntervalIntegrable,
    (IntegrableOn.intervalIntegrable h.abs).hasHenstockIntervalIntegral
      |>.henstockIntervalIntegrable⟩,
    fun ⟨hf, habs⟩ ↦ ?_⟩
  have h : IntegrableOn (fun x ↦ |f x|) (uIcc a b) := habs.integrableOn_of_ae_le
    (g := 0) integrableOn_zero (ae_of_all _ fun x _ ↦ abs_nonneg (f x))
  exact hf.integrableOn_of_ae_le h.neg (ae_of_all _ fun x _ ↦ neg_abs_le (f x))

/-- **Measurable restrictions.** A function is Lebesgue integrable on `uIcc a b` if and only if
its restriction to every measurable set is Henstock–Kurzweil integrable between `a` and `b`. -/
theorem integrableOn_iff_forall_henstockIntervalIntegrable_indicator :
    IntegrableOn f (uIcc a b) ↔
      ∀ s : Set ℝ, MeasurableSet s → HenstockIntervalIntegrable (s.indicator f) a b := by
  refine ⟨fun h s hs ↦ (h.indicator hs).intervalIntegrable.hasHenstockIntervalIntegral
    |>.henstockIntervalIntegrable, fun h ↦ ?_⟩
  have hm := (by simpa only [indicator_univ] using h univ MeasurableSet.univ :
    HenstockIntervalIntegrable f a b).aemeasurable
  have hmk : ∀ᵐ x, x ∈ uIcc a b → f x = hm.mk f x :=
    (ae_restrict_iff' measurableSet_uIcc).1 hm.ae_eq_mk
  -- the set where a measurable representative of `f` is nonnegative
  have hs : MeasurableSet {x | 0 ≤ hm.mk f x} := measurableSet_le measurable_const hm.measurable_mk
  have h₁ : IntegrableOn ({x | 0 ≤ hm.mk f x}.indicator f) (uIcc a b) :=
    (h _ hs).integrableOn_of_ae_le (g := 0) integrableOn_zero (hmk.mono fun x hx hxI ↦ by
      by_cases hxs : x ∈ {x | 0 ≤ hm.mk f x}
      · rw [indicator_of_mem hxs, hx hxI]
        exact hxs
      · rw [indicator_of_notMem hxs, Pi.zero_apply])
  have h₂ : IntegrableOn (fun x ↦ -{x | 0 ≤ hm.mk f x}ᶜ.indicator f x) (uIcc a b) :=
    (h _ hs.compl).neg.integrableOn_of_ae_le (g := 0) integrableOn_zero (hmk.mono fun x hx hxI ↦ by
      by_cases hxs : x ∈ {x | 0 ≤ hm.mk f x}ᶜ
      · rw [Pi.zero_apply, indicator_of_mem hxs, hx hxI, neg_nonneg]
        exact (not_le.1 hxs).le
      · rw [Pi.zero_apply, indicator_of_notMem hxs, neg_zero])
  refine (h₁.add h₂.neg).congr_fun (fun x _ ↦ ?_) measurableSet_uIcc
  rw [Pi.add_apply, Pi.neg_apply, neg_neg, ← Pi.add_apply, indicator_self_add_compl]

end TauCeti.BoxIntegral
