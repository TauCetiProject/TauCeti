/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Fourier.NonstationaryPhase.FirstDerivative
import TauCeti.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Topology.Order.IntermediateValue

/-!
# Van der Corput's lemma

Van der Corput's lemma bounds the oscillatory integral `∫_a^b e^{itφ(x)} dx` of a real phase `φ`
whose `k`-th derivative is bounded below, `μ ≤ |φ^{(k)}|` on `[a, b]` with `0 < μ`, by
`c_k (|t| μ)^{-1/k}`, uniformly in the interval `[a, b]` and in `φ`. For `k = 1` the derivative
`φ'` must also be monotone; for `k ≥ 2` no further hypothesis is needed.

The constants obtained here are `c_1 = 2` and `c_k = 2^{k+1} - 2`, so `c_2 = 6`; Stein's proof gives
`c_k = 5 · 2^{k-1} - 2`, and Kenig, Ponce and Vega use `c_2 = 10`, both larger than ours. The case
`k = 1` is the sharp first derivative test
`TauCeti.norm_intervalIntegral_smul_fourierChar_le` applied to the phase `t φ / (2π)`. The case
`k + 1` follows from the case `k`: the derivative `φ^{(k)}` is strictly monotone with slope at least
`μ`, so it is at least `μ δ` in absolute value outside an interval of length `2 δ`; the case `k`
bounds the two remaining pieces, the trivial bound the short interval, and `δ = (|t| μ)^{-1/(k+1)}`
balances the two.

Integrating by parts against the primitive of `e^{itφ}`
(`TauCeti.intervalIntegral.norm_integral_smul_le_of_forall_norm_integral_le`) adds a `C¹`
amplitude `ψ`, at the cost of the factor `|ψ(b)| + ∫_a^b |ψ'|`.

These bounds are the input of the dispersive estimates for one-dimensional phases.

## Main results

* `TauCeti.norm_integral_cexp_le_of_le_abs_deriv`: the case `k = 1`, with `φ'` monotone.
* `TauCeti.norm_integral_cexp_le_of_le_abs_iteratedDerivWithin`: the case `k ≥ 2`, for `φ` of class
  `C^k` on `[a, b]`.
* `TauCeti.norm_integral_mul_cexp_le_of_le_abs_deriv` and
  `TauCeti.norm_integral_mul_cexp_le_of_le_abs_iteratedDerivWithin`: the same with an amplitude.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter VIII, §1.2, Proposition 2 and its
  Corollary.
* C. E. Kenig, G. Ponce, L. Vega, *Oscillatory integrals and regularity of dispersive equations*,
  Indiana Univ. Math. J. 40 (1991), Lemma 2.8.
-/

public section

open Set MeasureTheory Complex

namespace TauCeti

variable {a b t μ : ℝ} {φ : ℝ → ℝ}

/-! ### Preliminaries -/

private theorem norm_cexp_mul_mul_I (t y : ℝ) : ‖cexp (t * y * I)‖ = 1 := by
  rw [← ofReal_mul]
  exact norm_exp_ofReal_mul_I _

private theorem continuousOn_cexp_mul_mul_I {s : Set ℝ} (hφ : ContinuousOn φ s) :
    ContinuousOn (fun x ↦ cexp (t * φ x * I)) s := by
  fun_prop

/-- A continuous function on a preconnected set whose absolute value is at least `μ > 0` stays
below `-μ` or above `μ`. -/
private theorem forall_le_neg_or_forall_le {v : ℝ → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (hv : ContinuousOn v s) (hμ : 0 < μ) (h : ∀ x ∈ s, μ ≤ |v x|) :
    (∀ x ∈ s, v x ≤ -μ) ∨ ∀ x ∈ s, μ ≤ v x :=
  hs.forall_le_or_forall_ge hv (by linarith) fun x hx hx' ↦ (h x hx).not_gt (abs_lt.2 hx')

/-- A continuous function on `[a, b]` with slope at least `μ ≥ 0` has a point `c` with
`μ |x - c| ≤ |u x|` throughout `[a, b]`: its zero if it has one, else an endpoint. -/
private theorem exists_mul_abs_sub_le_abs {u : ℝ → ℝ} (hab : a ≤ b) (hu : ContinuousOn u (Icc a b))
    (hinc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → μ * (y - x) ≤ u y - u x) :
    ∃ c ∈ Icc a b, ∀ x ∈ Icc a b, μ * |x - c| ≤ |u x| := by
  by_cases ha : 0 ≤ u a
  · refine ⟨a, left_mem_Icc.2 hab, fun x hx ↦ ?_⟩
    rw [abs_of_nonneg (sub_nonneg.2 hx.1)]
    linarith [hinc a (left_mem_Icc.2 hab) x hx hx.1, le_abs_self (u x)]
  by_cases hb : u b ≤ 0
  · refine ⟨b, right_mem_Icc.2 hab, fun x hx ↦ ?_⟩
    rw [abs_of_nonpos (sub_nonpos.2 hx.2)]
    linarith [hinc x hx b (right_mem_Icc.2 hab) hx.2, neg_abs_le (u x)]
  rw [not_le] at ha hb
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hab hu ⟨ha.le, hb.le⟩
  refine ⟨c, hc, fun x hx ↦ ?_⟩
  rcases le_total c x with hcx | hxc
  · rw [abs_of_nonneg (sub_nonneg.2 hcx)]
    linarith [hinc c hc x hx hcx, le_abs_self (u x)]
  · rw [abs_of_nonpos (sub_nonpos.2 hxc)]
    linarith [hinc x hx c hc hxc, neg_abs_le (u x)]

/-- The splitting step of van der Corput's lemma. Let `u` be continuous on `[a, b]` with slope at
least `μ ≥ 0` in absolute value, and let `f` be bounded by `1`. If the integral of `f` over every
subinterval on which `μ δ ≤ |u|` is at most `B`, then the integral over `[a, b]` is at most
`2 B + 2 δ`: outside an interval of length `2 δ`, `|u|` is at least `μ δ`. -/
private theorem norm_integral_le_of_split {f : ℝ → ℂ} {u : ℝ → ℝ} {B δ : ℝ} (hab : a ≤ b)
    (hμ : 0 ≤ μ) (hf : IntervalIntegrable f volume a b) (hf1 : ∀ x ∈ Icc a b, ‖f x‖ ≤ 1)
    (hu : ContinuousOn u (Icc a b))
    (hinc : (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → μ * (y - x) ≤ u y - u x) ∨
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → μ * (y - x) ≤ u x - u y)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hpiece : ∀ c d, a ≤ c → c ≤ d → d ≤ b → (∀ x ∈ Icc c d, μ * δ ≤ |u x|) →
      ‖∫ x in c..d, f x‖ ≤ B) :
    ‖∫ x in a..b, f x‖ ≤ 2 * B + 2 * δ := by
  obtain ⟨c, hc, hcu⟩ : ∃ c ∈ Icc a b, ∀ x ∈ Icc a b, μ * |x - c| ≤ |u x| := by
    rcases hinc with hinc | hinc
    · exact exists_mul_abs_sub_le_abs hab hu hinc
    · simpa using exists_mul_abs_sub_le_abs (u := fun x ↦ -u x) hab hu.neg
        fun x hx y hy hxy ↦ by linarith [hinc x hx y hy hxy]
  have hsub : ∀ c d, a ≤ c → c ≤ d → d ≤ b → IntervalIntegrable f volume c d :=
    fun c d hac hcd hdb ↦ hf.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le hcd]; exact Icc_subset_Icc hac hdb)
  set p := max a (c - δ)
  set q := min b (c + δ)
  have hap : a ≤ p := le_max_left _ _
  have hpq : p ≤ q := max_le (le_min hab (by linarith [hc.1])) (le_min (by linarith [hc.2])
    (by linarith))
  have hqb : q ≤ b := min_le_left _ _
  rw [← _root_.intervalIntegral.integral_add_adjacent_intervals
      (hsub a q le_rfl (hap.trans hpq) hqb) (hsub q b (hap.trans hpq) hqb le_rfl),
    ← _root_.intervalIntegral.integral_add_adjacent_intervals
      (hsub a p le_rfl hap (hpq.trans hqb)) (hsub p q hap hpq hqb)]
  have hleft : ‖∫ x in a..p, f x‖ ≤ B := by
    rcases le_total a (c - δ) with h | h
    · refine hpiece a p le_rfl hap (hpq.trans hqb) fun x hx ↦ ?_
      have hxp : x ≤ c - δ := hx.2.trans (max_le h le_rfl)
      refine le_trans ?_ (hcu x ⟨hx.1, hx.2.trans (hpq.trans hqb)⟩)
      exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos (by linarith)]; linarith) hμ
    · rw [show p = a from max_eq_left h, _root_.intervalIntegral.integral_same, norm_zero]
      exact hB
  have hright : ‖∫ x in q..b, f x‖ ≤ B := by
    rcases le_total (c + δ) b with h | h
    · refine hpiece q b (hap.trans hpq) hqb le_rfl fun x hx ↦ ?_
      have hxq : c + δ ≤ x := (le_min h le_rfl).trans hx.1
      refine le_trans ?_ (hcu x ⟨(hap.trans hpq).trans hx.1, hx.2⟩)
      exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith)]; linarith) hμ
    · rw [show q = b from min_eq_left h, _root_.intervalIntegral.integral_same, norm_zero]
      exact hB
  have hmid : ‖∫ x in p..q, f x‖ ≤ 2 * δ := by
    have := _root_.intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q) (C := 1)
      (f := f) fun x hx ↦ by
        rw [uIoc_of_le hpq] at hx
        exact hf1 x ⟨hap.trans hx.1.le, hx.2.trans hqb⟩
    rw [one_mul, abs_of_nonneg (sub_nonneg.2 hpq)] at this
    linarith [min_le_right b (c + δ), le_max_right a (c - δ)]
  calc
    _ ≤ ‖∫ x in a..p, f x‖ + ‖∫ x in p..q, f x‖ + ‖∫ x in q..b, f x‖ :=
      (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ B + 2 * δ + B := by gcongr
    _ = 2 * B + 2 * δ := by ring

/-- If `φ` is of class `C^{j+1}` on `[a, b]` and `μ ≤ |φ^{(j+1)}|` on `[c, d] ⊆ [a, b]`, then
`φ^{(j)}` (derivatives taken within `[a, b]`) has slope at least `μ`, increasing or decreasing,
on `[c, d]`. -/
private theorem iteratedDerivWithin_increment {j : ℕ} {c d : ℝ} (hab : a < b) (hμ : 0 < μ)
    (hφ : ContDiffOn ℝ (j + 1) φ (Icc a b)) (hac : a ≤ c) (hdb : d ≤ b)
    (hlow : ∀ x ∈ Icc c d, μ ≤ |iteratedDerivWithin (j + 1) φ (Icc a b) x|) :
    (∀ x ∈ Icc c d, ∀ y ∈ Icc c d, x ≤ y →
      μ * (y - x) ≤ iteratedDerivWithin j φ (Icc a b) y - iteratedDerivWithin j φ (Icc a b) x) ∨
    ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, x ≤ y →
      μ * (y - x) ≤ iteratedDerivWithin j φ (Icc a b) x - iteratedDerivWithin j φ (Icc a b) y := by
  have hs : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  have hu : DifferentiableOn ℝ (iteratedDerivWithin j φ (Icc a b)) (Icc a b) :=
    hφ.differentiableOn_iteratedDerivWithin (by exact_mod_cast j.lt_succ_self) hs
  have hv : ContinuousOn (iteratedDerivWithin (j + 1) φ (Icc a b)) (Icc a b) :=
    hφ.continuousOn_iteratedDerivWithin (by exact_mod_cast le_rfl) hs
  have hnhds : ∀ x ∈ interior (Icc c d), Icc a b ∈ nhds x := fun x hx ↦ by
    rw [interior_Icc] at hx
    exact Icc_mem_nhds (hac.trans_lt hx.1) (hx.2.trans_le hdb)
  have hderiv : ∀ x ∈ interior (Icc c d),
      deriv (iteratedDerivWithin j φ (Icc a b)) x = iteratedDerivWithin (j + 1) φ (Icc a b) x :=
    fun x hx ↦ by rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds (hnhds x hx)]
  have hdi : DifferentiableOn ℝ (iteratedDerivWithin j φ (Icc a b)) (interior (Icc c d)) :=
    fun x hx ↦ ((hu x (hsub (interior_subset hx))).differentiableAt
      (hnhds x hx)).differentiableWithinAt
  rcases forall_le_neg_or_forall_le isPreconnected_Icc (hv.mono hsub) hμ hlow with hneg | hpos
  · refine .inr fun x hx y hy hxy ↦ ?_
    have := (convex_Icc c d).image_sub_le_mul_sub_of_deriv_le (hu.continuousOn.mono hsub) hdi
      (fun z hz ↦ (hderiv z hz).trans_le (hneg z (interior_subset hz))) x hx y hy hxy
    linarith
  · exact .inl ((convex_Icc c d).mul_sub_le_image_sub_of_le_deriv (hu.continuousOn.mono hsub) hdi
      fun z hz ↦ (hpos z (interior_subset hz)).trans_eq (hderiv z hz).symm)

/-! ### Van der Corput's lemma -/

/-- **Van der Corput's lemma** for the first derivative. If `φ` has a continuous derivative `φ'`
on `[a, b]` which is monotone or antitone there, and `μ ≤ |φ'|` on `[a, b]` with `0 < μ`, then
`‖∫_a^b e^{itφ}‖ ≤ 2 / (|t| μ)` for every real `t ≠ 0`. -/
theorem norm_integral_cexp_le_of_le_abs_deriv {φ' : ℝ → ℝ} (hab : a ≤ b) (ht : t ≠ 0)
    (hμ : 0 < μ) (hφ : ∀ x ∈ Icc a b, HasDerivWithinAt φ (φ' x) (Icc a b) x)
    (hφ' : ContinuousOn φ' (Icc a b))
    (hmono : MonotoneOn φ' (Icc a b) ∨ AntitoneOn φ' (Icc a b))
    (hlow : ∀ x ∈ Icc a b, μ ≤ |φ' x|) :
    ‖∫ x in a..b, cexp (t * φ x * I)‖ ≤ 2 / (|t| * μ) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpos : ∀ x ∈ Icc a b, 0 < |t| * |φ' x| := fun x hx ↦
    mul_pos (abs_pos.2 ht) (hμ.trans_le (hlow x hx))
  have hratio : ∀ x, |(1 : ℝ) / (t * φ' x / (2 * Real.pi))| = 2 * Real.pi / (|t| * |φ' x|) :=
    fun x ↦ by rw [one_div_div, abs_div, abs_of_pos hpi, abs_mul]
  -- `|φ'|` is monotone or antitone, since `φ'` has constant sign.
  have habs : MonotoneOn (fun x ↦ |φ' x|) (Icc a b) ∨ AntitoneOn (fun x ↦ |φ' x|) (Icc a b) := by
    rcases forall_le_neg_or_forall_le isPreconnected_Icc hφ' hμ hlow with hneg | hpos'
    · have heq : EqOn (fun x ↦ -φ' x) (fun x ↦ |φ' x|) (Icc a b) := fun x hx ↦
        (abs_of_neg (by linarith [hneg x hx])).symm
      exact hmono.symm.imp (fun h ↦ h.neg.congr heq) fun h ↦ h.neg.congr heq
    · have heq : EqOn φ' (fun x ↦ |φ' x|) (Icc a b) := fun x hx ↦
        (abs_of_pos (by linarith [hpos' x hx])).symm
      exact hmono.imp (fun h ↦ h.congr heq) fun h ↦ h.congr heq
  have hm : MonotoneOn (fun x ↦ |(1 : ℝ) / (t * φ' x / (2 * Real.pi))|) (Icc a b) ∨
      AntitoneOn (fun x ↦ |(1 : ℝ) / (t * φ' x / (2 * Real.pi))|) (Icc a b) := by
    simp only [hratio]
    refine habs.symm.imp (fun h x hx y hy hxy ↦ ?_) fun h x hx y hy hxy ↦ ?_
    · exact div_le_div_of_nonneg_left hpi.le (hpos y hy)
        (mul_le_mul_of_nonneg_left (h hx hy hxy) (abs_nonneg t))
    · exact div_le_div_of_nonneg_left hpi.le (hpos x hx)
        (mul_le_mul_of_nonneg_left (h hx hy hxy) (abs_nonneg t))
  have key := norm_intervalIntegral_smul_fourierChar_le (h := fun _ ↦ 1) hab
    (fun x hx ↦ ((hφ x hx).const_mul t).div_const (2 * Real.pi))
    ((continuousOn_const.mul hφ').div_const _)
    (fun x hx ↦ div_ne_zero (mul_ne_zero ht (abs_pos.1 (hμ.trans_le (hlow x hx)))) hpi.ne')
    (continuousOn_const.div ((continuousOn_const.mul hφ').div_const _)
      fun x hx ↦ div_ne_zero (mul_ne_zero ht (abs_pos.1 (hμ.trans_le (hlow x hx)))) hpi.ne')
    hm
  have hint : ∫ x in a..b, (1 : ℝ) • (Real.fourierChar (t * φ x / (2 * Real.pi)) : ℂ) =
      ∫ x in a..b, cexp (t * φ x * I) := by
    refine _root_.intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [one_smul, Real.fourierChar_apply]
    congr 1
    push_cast
    field_simp
  rw [hint, hratio, hratio] at key
  have hbd : ∀ x ∈ Icc a b, 2 * Real.pi / (|t| * |φ' x|) ≤ 2 * Real.pi / (|t| * μ) :=
    fun x hx ↦ div_le_div_of_nonneg_left hpi.le (mul_pos (abs_pos.2 ht) hμ)
      (mul_le_mul_of_nonneg_left (hlow x hx) (abs_nonneg t))
  calc
    _ ≤ _ := key
    _ ≤ 2 * Real.pi / (|t| * μ) / Real.pi :=
      div_le_div_of_nonneg_right (max_le (hbd a (left_mem_Icc.2 hab))
        (hbd b (right_mem_Icc.2 hab))) Real.pi_pos.le
    _ = 2 / (|t| * μ) := by field_simp

/-- The induction step of van der Corput's lemma: a bound of order `j` for `φ^{(j)}` on
subintervals gives a bound of order `j + 1`, with constant `2 C + 2`. -/
private theorem norm_integral_cexp_le_succ {j : ℕ} {C : ℝ} (hj : 1 ≤ j) (hab : a < b)
    (ht : t ≠ 0) (hC : 0 ≤ C) (hφ : ContDiffOn ℝ (j + 1) φ (Icc a b))
    (hpiece : ∀ ν > 0, ∀ c d, a ≤ c → c ≤ d → d ≤ b →
      (MonotoneOn (iteratedDerivWithin j φ (Icc a b)) (Icc c d) ∨
        AntitoneOn (iteratedDerivWithin j φ (Icc a b)) (Icc c d)) →
      (∀ x ∈ Icc c d, ν ≤ |iteratedDerivWithin j φ (Icc a b) x|) →
      ‖∫ x in c..d, cexp (t * φ x * I)‖ ≤ C * (|t| * ν) ^ (-(1 / j : ℝ)))
    (hμ : 0 < μ) {c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hlow : ∀ x ∈ Icc c d, μ ≤ |iteratedDerivWithin (j + 1) φ (Icc a b) x|) :
    ‖∫ x in c..d, cexp (t * φ x * I)‖ ≤
      (2 * C + 2) * (|t| * μ) ^ (-(1 / ((j + 1 : ℕ) : ℝ))) := by
  have hx : 0 < |t| * μ := mul_pos (abs_pos.2 ht) hμ
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = (|t| * μ) ^ (-(1 / ((j + 1 : ℕ) : ℝ))) := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ Real.rpow_pos_of_pos hx _
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  have hinc := iteratedDerivWithin_increment hab hμ hφ hac hdb hlow
  -- With `δ = (|t| μ)^{-1/(j+1)}`, the bound of order `j` at the level `μ δ` is `C δ`.
  have hkey : (|t| * (μ * δ)) ^ (-(1 / j : ℝ)) = δ := by
    have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hj).ne'
    have h1 : |t| * μ * (|t| * μ) ^ (-(1 / ((j + 1 : ℕ) : ℝ))) =
        (|t| * μ) ^ (1 + -(1 / ((j + 1 : ℕ) : ℝ))) := by
      rw [Real.rpow_add hx, Real.rpow_one]
    rw [← mul_assoc, hδdef, h1, ← Real.rpow_mul hx.le]
    congr 1
    push_cast
    field_simp
    ring
  have hsplit := norm_integral_le_of_split (f := fun x ↦ cexp (t * φ x * I))
    (B := C * (|t| * (μ * δ)) ^ (-(1 / j : ℝ))) (δ := δ) hcd hμ.le
    ((continuousOn_cexp_mul_mul_I (hφ.continuousOn.mono hsub)).intervalIntegrable_of_Icc hcd)
    (fun x _ ↦ (norm_cexp_mul_mul_I t (φ x)).le)
    ((hφ.continuousOn_iteratedDerivWithin (by exact_mod_cast j.le_succ)
      (uniqueDiffOn_Icc hab)).mono hsub) hinc (by positivity) hδ.le
    fun c' d' hcc' hc'd' hd'd hlow' ↦ hpiece (μ * δ) (mul_pos hμ hδ) c' d' (hac.trans hcc') hc'd'
      (hd'd.trans hdb) (hinc.imp
        (fun h x hx y hy hxy ↦ by
          linarith [h x ⟨hcc'.trans hx.1, hx.2.trans hd'd⟩ y ⟨hcc'.trans hy.1, hy.2.trans hd'd⟩
            hxy, mul_nonneg hμ.le (sub_nonneg.2 hxy)])
        fun h x hx y hy hxy ↦ by
          linarith [h x ⟨hcc'.trans hx.1, hx.2.trans hd'd⟩ y ⟨hcc'.trans hy.1, hy.2.trans hd'd⟩
            hxy, mul_nonneg hμ.le (sub_nonneg.2 hxy)]) hlow'
  rw [hkey] at hsplit
  rw [← hδdef]
  linarith

/-- Van der Corput's lemma of order `j ≥ 2` on every subinterval `[c, d]` of `[a, b]`, with the
lower bound assumed on `[c, d]` only and the derivatives of `φ` taken within `[a, b]`. -/
private theorem norm_integral_cexp_le_aux {k : ℕ} (hab : a < b) (ht : t ≠ 0)
    (hφ : ContDiffOn ℝ k φ (Icc a b)) (j : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k) :
    ∀ ν > 0, ∀ c d, a ≤ c → c ≤ d → d ≤ b →
      (∀ x ∈ Icc c d, ν ≤ |iteratedDerivWithin j φ (Icc a b) x|) →
      ‖∫ x in c..d, cexp (t * φ x * I)‖ ≤ (2 ^ (j + 1) - 2) * (|t| * ν) ^ (-(1 / j : ℝ)) := by
  induction j, hj using Nat.le_induction with
  | base =>
    intro ν hν c d hac hcd hdb hlow
    have hφ2 : ContDiffOn ℝ (1 + 1) φ (Icc a b) := hφ.of_le (by exact_mod_cast hjk)
    have hdiff : DifferentiableOn ℝ φ (Icc a b) := hφ2.differentiableOn (by norm_num)
    have hcont : ContinuousOn (derivWithin φ (Icc a b)) (Icc a b) :=
      hφ2.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
    have := norm_integral_cexp_le_succ (j := 1) (C := 2) le_rfl hab ht (by norm_num) hφ2
      (fun ν hν c d hac hcd hdb hmono hlow ↦ by
        have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
        rw [iteratedDerivWithin_one] at hmono hlow
        have h1 := norm_integral_cexp_le_of_le_abs_deriv hcd ht hν
          (fun x hx ↦ (hdiff x (hsub hx)).hasDerivWithinAt.mono hsub) (hcont.mono hsub) hmono hlow
        rwa [Nat.cast_one, div_one, Real.rpow_neg_one, ← div_eq_mul_inv])
      hν hac hcd hdb hlow
    norm_num at this ⊢
    exact this
  | succ j hj ih =>
    intro ν hν c d hac hcd hdb hlow
    have := norm_integral_cexp_le_succ (j := j) (C := 2 ^ (j + 1) - 2) (by omega) hab ht
      (by
        have : (2 : ℝ) ≤ 2 ^ (j + 1) := le_self_pow₀ (by norm_num) (by omega)
        linarith)
      (hφ.of_le (by exact_mod_cast hjk))
      (fun ν hν c d hac hcd hdb _ hlow ↦ ih (by omega) ν hν c d hac hcd hdb hlow)
      hν hac hcd hdb hlow
    convert this using 2
    ring

/-- **Van der Corput's lemma** of order `k ≥ 2`. If `φ` is of class `C^k` on `[a, b]` and
`μ ≤ |φ^{(k)}|` on `[a, b]` with `0 < μ`, then
`‖∫_a^b e^{itφ}‖ ≤ (2^{k+1} - 2) (|t| μ)^{-1/k}` for every real `t ≠ 0`. -/
theorem norm_integral_cexp_le_of_le_abs_iteratedDerivWithin {k : ℕ} (hk : 2 ≤ k) (hab : a ≤ b)
    (ht : t ≠ 0) (hμ : 0 < μ) (hφ : ContDiffOn ℝ k φ (Icc a b))
    (hlow : ∀ x ∈ Icc a b, μ ≤ |iteratedDerivWithin k φ (Icc a b) x|) :
    ‖∫ x in a..b, cexp (t * φ x * I)‖ ≤ (2 ^ (k + 1) - 2) * (|t| * μ) ^ (-(1 / k : ℝ)) := by
  rcases hab.eq_or_lt with rfl | hab
  · have : (2 : ℝ) ≤ 2 ^ (k + 1) := le_self_pow₀ (by norm_num) (by omega)
    rw [_root_.intervalIntegral.integral_same, norm_zero]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
  · exact norm_integral_cexp_le_aux hab ht hφ k hk le_rfl μ hμ a b le_rfl hab.le le_rfl hlow

/-- **Van der Corput's lemma** for the first derivative with an amplitude: under the hypotheses of
`TauCeti.norm_integral_cexp_le_of_le_abs_deriv`, for `ψ` continuous on `[a, b]` with an
integrable derivative `ψ'` on `(a, b)`,
`‖∫_a^b ψ e^{itφ}‖ ≤ 2 / (|t| μ) * (‖ψ b‖ + ∫_a^b ‖ψ'‖)`. -/
theorem norm_integral_mul_cexp_le_of_le_abs_deriv {φ' : ℝ → ℝ} {ψ ψ' : ℝ → ℂ} (hab : a ≤ b)
    (ht : t ≠ 0) (hμ : 0 < μ) (hφ : ∀ x ∈ Icc a b, HasDerivWithinAt φ (φ' x) (Icc a b) x)
    (hφ' : ContinuousOn φ' (Icc a b))
    (hmono : MonotoneOn φ' (Icc a b) ∨ AntitoneOn φ' (Icc a b))
    (hlow : ∀ x ∈ Icc a b, μ ≤ |φ' x|) (hψ : ContinuousOn ψ (Icc a b))
    (hψ' : ∀ x ∈ Ioo a b, HasDerivAt ψ (ψ' x) x) (hψ'i : IntervalIntegrable ψ' volume a b) :
    ‖∫ x in a..b, ψ x * cexp (t * φ x * I)‖ ≤
      2 / (|t| * μ) * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖) := by
  have hφc : ContinuousOn φ (Icc a b) := fun x hx ↦ (hφ x hx).continuousWithinAt
  simpa only [smul_eq_mul] using intervalIntegral.norm_integral_smul_le_of_forall_norm_integral_le
    hab (continuousOn_cexp_mul_mul_I hφc) hψ hψ' hψ'i fun x hx ↦ by
      have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
      exact norm_integral_cexp_le_of_le_abs_deriv hx.1 ht hμ
        (fun y hy ↦ (hφ y (hsub hy)).mono hsub) (hφ'.mono hsub)
        (hmono.imp (·.mono hsub) (·.mono hsub)) fun y hy ↦ hlow y (hsub hy)

/-- **Van der Corput's lemma** of order `k ≥ 2` with an amplitude: under the hypotheses of
`TauCeti.norm_integral_cexp_le_of_le_abs_iteratedDerivWithin`, for `ψ` continuous on `[a, b]` with
an integrable derivative `ψ'` on `(a, b)`,
`‖∫_a^b ψ e^{itφ}‖ ≤ (2^{k+1} - 2) (|t| μ)^{-1/k} (‖ψ b‖ + ∫_a^b ‖ψ'‖)`. -/
theorem norm_integral_mul_cexp_le_of_le_abs_iteratedDerivWithin {k : ℕ} {ψ ψ' : ℝ → ℂ}
    (hk : 2 ≤ k) (hab : a ≤ b) (ht : t ≠ 0) (hμ : 0 < μ) (hφ : ContDiffOn ℝ k φ (Icc a b))
    (hlow : ∀ x ∈ Icc a b, μ ≤ |iteratedDerivWithin k φ (Icc a b) x|)
    (hψ : ContinuousOn ψ (Icc a b)) (hψ' : ∀ x ∈ Ioo a b, HasDerivAt ψ (ψ' x) x)
    (hψ'i : IntervalIntegrable ψ' volume a b) :
    ‖∫ x in a..b, ψ x * cexp (t * φ x * I)‖ ≤
      (2 ^ (k + 1) - 2) * (|t| * μ) ^ (-(1 / k : ℝ)) * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖) := by
  rcases hab.eq_or_lt with rfl | hab'
  · have : (2 : ℝ) ≤ 2 ^ (k + 1) := le_self_pow₀ (by norm_num) (by omega)
    rw [_root_.intervalIntegral.integral_same, norm_zero, _root_.intervalIntegral.integral_same,
      add_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _))
      (norm_nonneg _)
  simpa only [smul_eq_mul] using intervalIntegral.norm_integral_smul_le_of_forall_norm_integral_le
    hab (continuousOn_cexp_mul_mul_I hφ.continuousOn) hψ hψ' hψ'i fun x hx ↦
      norm_integral_cexp_le_aux hab' ht hφ k hk le_rfl μ hμ a x le_rfl hx.1 hx.2
        fun y hy ↦ hlow y ⟨hy.1, hy.2.trans hx.2⟩

end TauCeti
