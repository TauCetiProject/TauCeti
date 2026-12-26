/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import TauCeti.Analysis.FractionalCalculus.RiemannLiouvilleDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.FractionalCalculus.Semigroup

/-!
# Inverse laws of the Riemann–Liouville derivative

Let `I^μ g(x) = Γ(μ)⁻¹ ∫₀^x (x - t)^(μ - 1) g(t) dt` be the Riemann–Liouville integral
(`TauCeti.fractionalIntegral`) and `D^α = D^m I^(m - α)`, `m = ⌊α⌋₊ + 1`, the Riemann–Liouville
derivative (`TauCeti.riemannLiouvilleDeriv`), both with base point `0`. For `f` integrable on
`(0, T]`:

* `D^α I^α f = f` almost everywhere on `(0, T]` for every `α > 0`: the derivative is a left
  inverse of the integral;
* for `0 < α < 1` and real `f`, if `I^(1 - α) f` agrees on `(0, T]` with a function `g` absolutely
  continuous on `[0, T]`, then `I^α D^α f = f - g(0) x^(α - 1) / Γ(α)` almost everywhere on
  `(0, T]`: the derivative is a right inverse of the integral up to a correction term.

On the way, for `μ ≥ 1`, `I^μ f` is shown to be continuous on `[0, T]` and `I^(μ + 1) f` to be
a primitive of `I^μ f` on `(0, T)`; and the fractional integral of an absolutely continuous
function is split into a term from its value at `0` and the fractional integral of its
derivative.

## Main results

* `TauCeti.continuousOn_fractionalIntegral_of_one_le`: for `μ ≥ 1`, `I^μ f` is continuous on
  `[0, T]`.
* `TauCeti.hasDerivAt_fractionalIntegral_add_one_of_one_le`: for `μ ≥ 1`,
  `(I^(μ + 1) f)' = I^μ f` at every point of `(0, T)`.
* `TauCeti.eqOn_iteratedDeriv_fractionalIntegral_natCast_add`: for `μ ≥ 1`,
  `D^n I^(n + μ) f = I^μ f` on `(0, T)`.
* `TauCeti.ae_hasDerivAt_fractionalIntegral_one`: `(I^1 f)' = f` almost everywhere on `(0, T]`.
* `TauCeti.fractionalIntegral_eq_of_absolutelyContinuousOnInterval`: for `g` absolutely
  continuous between `0` and `y`, `I^α g(y) = g(0) y^α / Γ(α + 1) + I^(α + 1) g'(y)`.
* `TauCeti.riemannLiouvilleDeriv_fractionalIntegral`: `D^α I^α f = f` almost everywhere.
* `TauCeti.fractionalIntegral_riemannLiouvilleDeriv`:
  `I^α D^α f = f - g(0) x^(α - 1) / Γ(α)` almost everywhere, for `0 < α < 1`.

## References

* K. Diethelm, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics
  2004, Springer, Berlin, 2010, Theorem 2.14, p. 30, and Theorem 2.23, p. 39.
* R. Gorenflo, A. A. Kilbas, F. Mainardi, S. V. Rogosin, *Mittag-Leffler Functions, Related
  Topics and Applications*, Springer, Berlin, 2014, (E.3.6), p. 335.
* The proof of the left inverse law follows the one for complex order and base point `a` in
  B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>),
  `SFIT/FractionalIntegral/RiemannLiouville.lean`
  (`riemannLiouvilleDeriv_riemannLiouvilleIntegral`,
  `hasDerivAt_riemannLiouvilleIntegral_natCast_add_one`,
  `iteratedDeriv_riemannLiouvilleIntegral_natCast_add_one`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `μ ≥ 1` and `f` integrable on `(0, T]`, the fractional integral `I^μ f` is continuous on
`[0, T]`. -/
theorem continuousOn_fractionalIntegral_of_one_le {μ T : ℝ} (hμ : 1 ≤ μ) {f : ℝ → E}
    (hf : IntegrableOn f (Ioc 0 T)) : ContinuousOn (fractionalIntegral μ f) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · rw [Icc_eq_empty_of_lt hT]
    exact continuousOn_empty _
  -- `I^μ f` is the integral from `0` of `f` if `μ = 1`, and of `I^(μ - 1) f` if `μ > 1`
  obtain ⟨g, hg, hfg⟩ : ∃ g : ℝ → E, IntegrableOn g (Ioc 0 T) ∧
      EqOn (fractionalIntegral μ f) (fun x ↦ ∫ t in (0 : ℝ)..x, g t) (Ioc 0 T) := by
    rcases hμ.eq_or_lt with rfl | hμ
    · exact ⟨f, hf, fun x _ ↦ fractionalIntegral_one f x⟩
    · refine ⟨fractionalIntegral (μ - 1) f, integrableOn_fractionalIntegral (by linarith) hf,
        fun x hx ↦ ?_⟩
      dsimp only
      rw [← fractionalIntegral_one, fractionalIntegral_fractionalIntegral one_pos (by linarith)
        hf (Or.inl (by linarith)) hx, add_sub_cancel]
  have hc := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hg) left_mem_uIcc
  rw [uIcc_of_le hT] at hc
  refine hc.congr fun x hx ↦ ?_
  rcases hx.1.eq_or_lt with rfl | hx0
  · simp [fractionalIntegral_def]
  · exact hfg ⟨hx0, hx.2⟩

/-- For `μ ≥ 1` and `f` integrable on `(0, T]`, raising the order of the fractional integral by `1`
gives a primitive: `(I^(μ + 1) f)'(x) = I^μ f(x)` at every `x ∈ (0, T)`. -/
theorem hasDerivAt_fractionalIntegral_add_one_of_one_le {μ T x : ℝ} (hμ : 1 ≤ μ) {f : ℝ → E}
    (hf : IntegrableOn f (Ioc 0 T)) (hx : x ∈ Ioo 0 T) :
    HasDerivAt (fractionalIntegral (μ + 1) f) (fractionalIntegral μ f x) x := by
  by_cases hE : CompleteSpace E
  swap
  · -- in an incomplete space every Bochner integral, hence every fractional integral, is `0`
    have h0 (ν : ℝ) : fractionalIntegral ν f = fun _ ↦ 0 := funext fun y ↦ by
      simp [fractionalIntegral_def, intervalIntegral, integral_of_not_completeSpace hE]
    rw [h0 (μ + 1), h0 μ]
    exact hasDerivAt_const x 0
  have hc := continuousOn_fractionalIntegral_of_one_le hμ hf
  have hcx : ContinuousAt (fractionalIntegral μ f) x := hc.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hI : IntervalIntegrable (fractionalIntegral μ f) volume 0 x := by
    refine (hc.mono ?_).intervalIntegrable
    rw [uIcc_of_le hx.1.le]
    exact Icc_subset_Icc_right hx.2.le
  refine (intervalIntegral.integral_hasDerivAt_right hI
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    hcx).congr_of_eventuallyEq ?_
  -- `I^(μ + 1) f = I^1 I^μ f` on `(0, T)`
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [add_comm μ 1, ← fractionalIntegral_one, fractionalIntegral_fractionalIntegral one_pos
    (by linarith) hf (Or.inl (by linarith)) (Ioo_subset_Ioc_self hy)]

/-- For `μ ≥ 1`, `f` integrable on `(0, T]` and `n : ℕ`, the `n`-th derivative of `I^(n + μ) f`
is `I^μ f` on `(0, T)`. -/
theorem eqOn_iteratedDeriv_fractionalIntegral_natCast_add (n : ℕ) {μ T : ℝ} (hμ : 1 ≤ μ)
    {f : ℝ → E} (hf : IntegrableOn f (Ioc 0 T)) :
    EqOn (iteratedDeriv n (fractionalIntegral (n + μ) f)) (fractionalIntegral μ f)
      (Ioo 0 T) := by
  induction n with
  | zero => exact fun x _ ↦ by simp
  | succ n ih =>
    intro x hx
    have hd : EqOn (deriv (fractionalIntegral ((n + 1 : ℕ) + μ) f))
        (fractionalIntegral (n + μ) f) (Ioo 0 T) := fun y hy ↦ by
      rw [Nat.cast_add_one, add_right_comm]
      exact (hasDerivAt_fractionalIntegral_add_one_of_one_le
        (by linarith [n.cast_nonneg (α := ℝ)]) hf hy).deriv
    rw [iteratedDeriv_succ', hd.iteratedDeriv_of_isOpen isOpen_Ioo n hx]
    exact ih hx

/-- **Lebesgue differentiation** for the fractional integral of order `1`: for `f` integrable on
`(0, T]`, `(I^1 f)'(x) = f(x)` for almost every `x ∈ (0, T]`. -/
theorem ae_hasDerivAt_fractionalIntegral_one [CompleteSpace E] {T : ℝ} {f : ℝ → E}
    (hf : IntegrableOn f (Ioc 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)), HasDerivAt (fractionalIntegral 1 f) (f x) x := by
  rcases le_or_gt T 0 with hT | hT
  · simp [Ioc_eq_empty_of_le hT]
  have hfI : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hf
  filter_upwards [ae_restrict_of_ae hfI.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioc] with x hx hxT
  rw [funext (fractionalIntegral_one f)]
  exact hx (uIcc_of_le hT.le ▸ Ioc_subset_Icc_self hxT) 0 left_mem_uIcc

/-- **Left inverse law**: for `α > 0` and `f` integrable on `(0, T]`, the Riemann–Liouville
derivative of order `α` of `I^α f` is `f` almost everywhere on `(0, T]`. -/
theorem riemannLiouvilleDeriv_fractionalIntegral [CompleteSpace E] {α T : ℝ} (hα : 0 < α)
    {f : ℝ → E} (hf : IntegrableOn f (Ioc 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)),
      riemannLiouvilleDeriv α (fractionalIntegral α f) x = f x := by
  set m : ℕ := ⌊α⌋₊ with hm
  have hμ : 0 < ((m + 1 : ℕ) : ℝ) - α := by
    rw [hm, Nat.cast_add_one]
    exact sub_pos.2 (Nat.lt_floor_add_one α)
  -- `I^(m + 1 - α) I^α f = I^(m + 1) f` on `(0, T)`, by the semigroup law at every point
  have hEq : EqOn (fractionalIntegral (((m + 1 : ℕ) : ℝ) - α) (fractionalIntegral α f))
      (fractionalIntegral ((m : ℝ) + 1) f) (Ioo 0 T) := fun y hy ↦ by
    rw [fractionalIntegral_fractionalIntegral hμ hα hf
      (Or.inl (by rw [sub_add_cancel, Nat.cast_add_one]; linarith [m.cast_nonneg (α := ℝ)]))
      (Ioo_subset_Ioc_self hy), sub_add_cancel, Nat.cast_add_one]
  have h1 := ae_hasDerivAt_fractionalIntegral_one hf
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h1 ⊢
  filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with x hx hxT
  have hn := isOpen_Ioo.mem_nhds hxT
  rw [riemannLiouvilleDeriv_def, (hEq.eventuallyEq_of_mem hn).iteratedDeriv_eq, iteratedDeriv_succ,
    ((eqOn_iteratedDeriv_fractionalIntegral_natCast_add m le_rfl hf).eventuallyEq_of_mem
      hn).deriv_eq]
  exact hx.deriv

/-- The fractional integral of an absolutely continuous function: for `α > 0` and `g` absolutely
continuous between `0` and `y`, `I^α g(y) = g(0) y^α / Γ(α + 1) + I^(α + 1) g'(y)`. -/
theorem fractionalIntegral_eq_of_absolutelyContinuousOnInterval {α y : ℝ} (hα : 0 < α)
    {g : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g 0 y) :
    fractionalIntegral α g y =
      g 0 * (Real.Gamma (α + 1))⁻¹ * y ^ α + fractionalIntegral (α + 1) (deriv g) y := by
  -- integrate by parts against `U t = -(y - t)^α / α`, whose derivative is `(y - t)^(α - 1)`
  set U : ℝ → ℝ := fun t ↦ -((y - t) ^ α / α) with hU
  have hUd (t : ℝ) (ht : t ≠ y) : HasDerivAt U ((y - t) ^ (α - 1)) t := by
    convert ((((hasDerivAt_id t).const_sub y).rpow_const (p := α)
      (Or.inl (sub_ne_zero.2 ht.symm))).div_const α).neg using 1
    · ext x
      simp [hU]
    · simp only [id_eq]
      field_simp
  have hK : IntervalIntegrable (fun t ↦ (y - t) ^ (α - 1)) volume 0 y := by
    simpa using ((intervalIntegral.intervalIntegrable_rpow' (r := α - 1) (a := 0) (b := y)
      (by linarith)).comp_sub_left y).symm
  have hUc : Continuous U :=
    (((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hα.le).div_const α).neg
  -- `U = U(0) + ∫₀^t (y - s)^(α - 1) ds` between `0` and `y`, so `U` is absolutely continuous
  have hUac : AbsolutelyContinuousOnInterval U 0 y := by
    refine ((contDiffOn_const (c := U 0)).absolutelyContinuousOnInterval.add
      (hK.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr fun t ht ↦ ?_
    have hsub : uIcc 0 t ⊆ uIcc 0 y := uIcc_subset_uIcc_left ht
    rw [Pi.add_apply, intervalIntegral.integral_eq_sub_of_hasDeriv_right hUc.continuousOn
      (fun s hs ↦ (hUd s ?_).hasDerivWithinAt) (hK.mono_set hsub), add_sub_cancel]
    rintro rfl
    exact (lt_irrefl s) (by grind [mem_uIcc])
  have hIBP := hg.integral_mul_deriv_eq_deriv_mul hUac
  have h1 : ∫ t in (0 : ℝ)..y, g t * deriv U t = ∫ t in (0 : ℝ)..y, (y - t) ^ (α - 1) • g t :=
    intervalIntegral.integral_congr_ae (((countable_singleton y).ae_notMem volume).mono
      fun t ht _ ↦ by rw [(hUd t ht).deriv, smul_eq_mul, mul_comm])
  have h2 : ∫ t in (0 : ℝ)..y, deriv g t * U t =
      -α⁻¹ * ∫ t in (0 : ℝ)..y, (y - t) ^ (α + 1 - 1) • deriv g t := by
    rw [← intervalIntegral.integral_const_mul, add_sub_cancel_right]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [hU, smul_eq_mul]
    ring
  rw [h1, h2] at hIBP
  simp only [hU, sub_self, sub_zero, Real.zero_rpow hα.ne', zero_div, neg_zero, mul_zero,
    zero_sub] at hIBP
  rw [fractionalIntegral_def, fractionalIntegral_def, hIBP, Real.Gamma_add_one hα.ne']
  simp only [smul_eq_mul]
  ring

/-- **Inverse law with correction term**: for `0 < α < 1` and a real function `f` integrable on
`(0, T]` such that `I^(1 - α) f` agrees on `(0, T]` with a function `g` absolutely continuous on
`[0, T]`, `I^α D^α f = f - g(0) x^(α - 1) / Γ(α)` almost everywhere on `(0, T]`. -/
theorem fractionalIntegral_riemannLiouvilleDeriv {α T : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 T)) (hg : AbsolutelyContinuousOnInterval g 0 T)
    (hgf : EqOn g (fractionalIntegral (1 - α) f) (Ioc 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)),
      fractionalIntegral α (riemannLiouvilleDeriv α f) x =
        f x - g 0 / Real.Gamma α * x ^ (α - 1) := by
  rcases le_or_gt T 0 with hT | hT
  · simp [Ioc_eq_empty_of_le hT]
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hhI : IntegrableOn (deriv g) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 hg.intervalIntegrable_deriv
  -- `D^α f = g'` on `(0, T)`
  have hD : EqOn (riemannLiouvilleDeriv α f) (deriv g) (Ioo 0 T) := fun x hx ↦ by
    rw [riemannLiouvilleDeriv_def, Nat.floor_eq_zero.2 hα1, zero_add, Nat.cast_one,
      iteratedDeriv_one]
    exact ((hgf.mono Ioo_subset_Ioc_self).symm.eventuallyEq_of_mem
      (isOpen_Ioo.mem_nhds hx)).deriv_eq
  -- `I^1 f = I^α g = g(0) x^α / Γ(α + 1) + I^1 I^α g'` on `(0, T]`
  have hprim : ∀ y ∈ Ioc 0 T, fractionalIntegral 1 f y = g 0 * (Real.Gamma (α + 1))⁻¹ * y ^ α +
      fractionalIntegral 1 (fractionalIntegral α (deriv g)) y := fun y hy ↦ by
    have e1 := fractionalIntegral_fractionalIntegral hα h1α hf (Or.inl (by linarith)) hy
    rw [add_sub_cancel, fractionalIntegral_congr hy.1.le
      (hgf.symm.mono (Ioc_subset_Ioc_right hy.2))] at e1
    have hgy : AbsolutelyContinuousOnInterval g 0 y := hg.mono (by
      rw [uIcc_of_le hy.1.le, uIcc_of_le hT.le]
      exact Icc_subset_Icc_right hy.2)
    rw [← e1, fractionalIntegral_eq_of_absolutelyContinuousOnInterval hα hgy, add_comm α,
      fractionalIntegral_fractionalIntegral one_pos hα hhI (Or.inl (by linarith)) hy]
  have hf1 := ae_hasDerivAt_fractionalIntegral_one hf
  have hh1 := ae_hasDerivAt_fractionalIntegral_one (integrableOn_fractionalIntegral hα.le hhI)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hf1 hh1 ⊢
  filter_upwards [hf1, hh1, ae_restrict_mem measurableSet_Ioo] with x hfx hhx hx
  have hpow : HasDerivAt (fun y ↦ g 0 * (Real.Gamma (α + 1))⁻¹ * y ^ α)
      (g 0 * (Real.Gamma (α + 1))⁻¹ * (α * x ^ (α - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).const_mul _
  have heq := hfx.unique ((hpow.add hhx).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ hprim y (Ioo_subset_Ioc_self hy)))
  -- the coefficient identity `α / Γ(α + 1) = 1 / Γ(α)`
  have hΓ : g 0 * (Real.Gamma (α + 1))⁻¹ * (α * x ^ (α - 1)) =
      g 0 / Real.Gamma α * x ^ (α - 1) := by
    rw [Real.Gamma_add_one hα.ne']
    field_simp
  rw [fractionalIntegral_congr hx.1.le (hD.mono (Ioc_subset_Ioo_right hx.2)), heq, hΓ,
    add_sub_cancel_left]

end TauCeti
