/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Oriented.SaksHenstock
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Covering.OneDim

/-!
# The derivative of the indefinite Henstock integral, and measurability

If `F x` is the Henstock–Kurzweil integral of `f : ℝ → ℝ` on `[a, x]` for every `x ∈ [a, b]`, then
`F` has derivative `f x` at almost every point of `(a, b)`. Consequently every Henstock–Kurzweil
integrable function on `[a, b]` is Lebesgue measurable there: it agrees almost everywhere with the
derivative of its primitive, and derivatives are measurable.

This is the first comparison of the gauge integral with Lebesgue integration. Together with the
monotonicity of the integral it is what makes a nonnegative Henstock–Kurzweil integrable function
Lebesgue integrable.

## Main results

* `TauCeti.BoxIntegral.ae_hasDerivAt_henstockPrimitive`: the indefinite Henstock integral has
  derivative equal to the integrand almost everywhere;
* `TauCeti.BoxIntegral.HenstockIntervalIntegrable.aemeasurable`: a Henstock–Kurzweil integrable
  function is almost everywhere measurable on its interval;
* `TauCeti.BoxIntegral.hasHenstockIntervalIntegral_of_ae_hasDerivAt_henstockPrimitive`: an almost
  everywhere derivative of the indefinite Henstock integral has the same indefinite integral.

## Implementation notes

Following Bogachev, fix `c > 0` and consider the points `x ∈ (a, b)` at which arbitrarily close
`y` satisfy `c |y - x| < |F y - F x - f x (y - x)|`. The intervals between such `x` and `y` that
are short for the gauge of the Saks–Henstock lemma
(`TauCeti.BoxIntegral.exists_pos_sum_abs_sub_le_of_hasHenstockIntervalIntegral`) with error `c η`
form a Vitali cover of this set, and every disjoint finite subfamily has total length at most `η`;
`TauCeti.Real.volume_le_of_vitali_uIcc_cover` then bounds its measure by `η`.

## References

* V. I. Bogachev, *Measure Theory*, Vol. 1, Springer, 2007, Theorem 5.7.10, p. 358.
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace TauCeti.BoxIntegral

variable {f F : ℝ → ℝ} {a b : ℝ}

/-- For `c > 0`, the points of `(a, b)` at which the increments of a primitive `F` of `f` exceed
`f x (y - x)` by more than `c |y - x|` for `y` arbitrarily close to `x` form a null set. -/
private theorem volume_setOf_frequently_lt_abs_sub_eq_zero
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) {c : ℝ} (hc : 0 < c) :
    volume {x | x ∈ Ioo a b ∧
      ∃ᶠ y in 𝓝 x, c * |y - x| < |F y - F x - f x * (y - x)|} = 0 := by
  set S := {x | x ∈ Ioo a b ∧ ∃ᶠ y in 𝓝 x, c * |y - x| < |F y - F x - f x * (y - x)|}
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_)
  rw [zero_add]
  obtain ⟨δ, hδ, hsum⟩ := exists_pos_sum_abs_sub_le_of_hasHenstockIntervalIntegral hF
    (mul_pos hc (NNReal.coe_pos.2 hη))
  -- the intervals from `x ∈ S` to the points `y` witnessing the defect, short for `δ x`
  let t : Set (ℝ × ℝ) := {p | p.1 ∈ S ∧ p.2 ∈ Icc a b ∧ |p.2 - p.1| ≤ δ p.1 ∧
    c * |p.2 - p.1| < |F p.2 - F p.1 - f p.1 * (p.2 - p.1)|}
  have hlen (u : Finset (ℝ × ℝ)) (hut : ↑u ⊆ t)
      (hu : (u : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ uIcc p.1 p.2) :
      ∑ p ∈ u, |p.2 - p.1| ≤ η := by
    have hS := hsum u Prod.fst Prod.snd
      (fun p hp ↦ ⟨Ioo_subset_Icc_self (hut hp).1.1, (hut hp).2.1, (hut hp).2.2.1⟩)
      (hu.mono fun p ↦ Ioo_subset_Icc_self)
    have hlt : c * ∑ p ∈ u, |p.2 - p.1| ≤
        ∑ p ∈ u, |F p.2 - F p.1 - f p.1 * (p.2 - p.1)| := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp ↦ (hut hp).2.2.2.le
    exact le_of_mul_le_mul_left (hlt.trans hS) hc
  refine Real.volume_le_of_vitali_uIcc_cover (t := t) (c := Prod.fst) (d := Prod.snd)
    (fun p hp hpp ↦ ?_) (fun x hx ε hε ↦ ?_) (fun u hut hu ↦ ?_)
  · have := hp.2.2.2
    simp [hpp] at this
  · obtain ⟨y, hy, hyI, hyε⟩ := (hx.2.and_eventually (Eventually.and (Icc_mem_nhds hx.1.1 hx.1.2)
      (closedBall_mem_nhds x (lt_min hε (hδ x))))).exists
    rw [Real.dist_eq] at hyε
    exact ⟨(x, y), ⟨hx, hyI, hyε.trans (min_le_right _ _), hy⟩, rfl,
      hyε.trans (min_le_left _ _)⟩
  · rw [← ENNReal.ofReal_sum_of_nonneg fun p _ ↦ abs_nonneg _]
    exact ENNReal.ofReal_le_ofReal (hlen u hut hu) |>.trans_eq (ENNReal.ofReal_coe_nnreal)

/-- **The derivative of the indefinite Henstock integral.** If `F x` is the Henstock–Kurzweil
integral of `f` on `[a, x]` for every `x ∈ [a, b]`, then `F` has derivative `f x` at almost every
point `x` of `(a, b)`. -/
theorem ae_hasDerivAt_henstockPrimitive
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) :
    ∀ᵐ x, x ∈ Ioo a b → HasDerivAt F (f x) x := by
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null fun n : ℕ ↦
    volume_setOf_frequently_lt_abs_sub_eq_zero hF (c := 1 / (n + 1)) Nat.one_div_pos_of_nat)
  simp only [mem_ofPred_eq, Classical.not_imp] at hx
  obtain ⟨hxI, hx⟩ := hx
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hx
  push Not at hx
  obtain ⟨c, hc, hfreq⟩ := hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
  refine mem_iUnion.2 ⟨n, hxI, hfreq.mono fun y hy ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, mul_comm (y - x)] at hy
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hn.le (abs_nonneg _)) hy

/-- **Henstock–Kurzweil integrable functions are measurable.** A function with a
Henstock–Kurzweil integral from `a` to `b` is almost everywhere measurable for Lebesgue measure on
the interval `uIcc a b` between them, in either orientation. -/
theorem HenstockIntervalIntegrable.aemeasurable (hf : HenstockIntervalIntegrable f a b) :
    AEMeasurable f (volume.restrict (uIcc a b)) := by
  wlog hab : a ≤ b generalizing a b
  · rw [uIcc_comm]
    exact this hf.symm (le_of_not_ge hab)
  rw [uIcc_of_le hab]
  obtain ⟨F, hF⟩ := hf.exists_primitive
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  refine (measurable_deriv F).aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (ae_hasDerivAt_henstockPrimitive hF)] with x hx hd
  exact (hd hx).deriv

/-- If `F x` is the Henstock–Kurzweil integral of `f` on `[a, x]` for every `x ∈ [a, b]` and `F`
has derivative `g x` at almost every point `x` of `(a, b)`, then `F x` is also the integral of `g`
on `[a, x]` for every `x ∈ [a, b]`. -/
theorem hasHenstockIntervalIntegral_of_ae_hasDerivAt_henstockPrimitive {g : ℝ → ℝ}
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x))
    (hg : ∀ᵐ x, x ∈ Ioo a b → HasDerivAt F (g x) x) {x : ℝ} (hx : x ∈ Icc a b) :
    HasHenstockIntervalIntegral g a x (F x) := by
  refine (hF x hx).congr_ae ?_
  rw [uIoc_of_le hx.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (ae_hasDerivAt_henstockPrimitive hF), ae_restrict_of_ae hg] with y hy hf hg
  have hyab : y ∈ Ioo a b := ⟨hy.1, hy.2.trans_le hx.2⟩
  exact (hf hyab).unique (hg hyab)

end TauCeti.BoxIntegral
