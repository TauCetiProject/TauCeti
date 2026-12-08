/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Distribution.DuBoisReymond

/-!
# Weak primitives on an interval

Let `g` and `k` be integrable on `(a, b)`, and suppose that for every smooth compactly supported
`χ` with `tsupport χ ⊆ (-∞, b)`

`∫_a^b (χ' g + χ k) + χ(a) c = 0`.

This is the weak form of `g' = k` with `g a = c`. Then `g t = c + ∫_a^t k` at almost every
`t ∈ (a, b)` (`TauCeti.ae_eq_const_add_primitive`), and at every `t ∈ [a, b]` if `g` is continuous
on `[a, b]` (`TauCeti.eq_const_add_primitive`).

The primitive `c + ∫_a^t k` solves the same identity, by integration by parts
(`TauCeti.integral_deriv_mul_const_add_primitive`). The du Bois-Reymond lemma
(`TauCeti.Analysis.Distribution.DuBoisReymond`) makes the difference almost everywhere a constant,
and testing with a bump centred at `a` shows that the constant is `0`.

## Main declarations

* `TauCeti.integral_deriv_mul_const_add_primitive`: integration by parts against a primitive.
* `TauCeti.ae_eq_const_add_primitive`: identification of a weak primitive almost everywhere.
* `TauCeti.eq_const_add_primitive`: identification at every time, for continuous `g`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace TauCeti

variable {a b : ℝ}

/-- **Integration by parts against a primitive.** If `χ` is `C¹` and `χ B = 0`, then
`∫_a^B χ' (c + ∫_a^t h) = -χ(a) c - ∫_a^B χ h`. -/
lemma integral_deriv_mul_const_add_primitive {χ h : ℝ → ℝ} {c B : ℝ} (hχ : ContDiff ℝ 1 χ)
    (hB : χ B = 0) (hh : IntervalIntegrable h volume a B) :
    ∫ t in a..B, deriv χ t * (c + ∫ s in a..t, h s) = -(χ a * c) - ∫ t in a..B, χ t * h t := by
  have hH := hh.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hχac : AbsolutelyContinuousOnInterval χ a B := hχ.contDiffOn.absolutelyContinuousOnInterval
  have hibp := hH.integral_mul_deriv_eq_deriv_mul hχac
  -- The primitive has derivative `h` almost everywhere.
  have hderiv : ∫ t in a..B, deriv (fun x ↦ ∫ s in a..x, h s) t * χ t = ∫ t in a..B, h t * χ t :=
    intervalIntegral.integral_congr_ae (by
      filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hh] with t ht htI
      rw [(ht (uIoc_subset_uIcc htI) a left_mem_uIcc).deriv])
  have hDχ : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  have hHc : ContinuousOn (fun t ↦ ∫ s in a..t, h s) (uIcc a B) := hH.continuousOn
  rw [show (fun t ↦ deriv χ t * (c + ∫ s in a..t, h s)) =
      fun t ↦ c * deriv χ t + (∫ s in a..t, h s) * deriv χ t by ext; ring,
    intervalIntegral.integral_add (f := fun t ↦ c * deriv χ t)
      (g := fun t ↦ (∫ s in a..t, h s) * deriv χ t) ((hDχ.const_mul c).intervalIntegrable _ _)
      (hHc.mul hDχ.continuousOn).intervalIntegrable, intervalIntegral.integral_const_mul,
    hχac.integral_deriv_eq_sub, hibp, hderiv, hB]
  simp only [intervalIntegral.integral_same, mul_zero, zero_mul, sub_zero, zero_sub]
  rw [show (fun t ↦ χ t * h t) = fun t ↦ h t * χ t by ext; ring]
  ring

/-- A compactly supported function with support in `(-∞, b)` vanishes from some time `B ∈ (a, b)`
on. -/
lemma exists_forall_le_eq_zero {χ : ℝ → ℝ} (hab : a < b) (hχc : HasCompactSupport χ)
    (hχb : tsupport χ ⊆ Iio b) : ∃ B, a < B ∧ B < b ∧ ∀ t, B ≤ t → χ t = 0 := by
  rcases (tsupport χ).eq_empty_or_nonempty with he | hne
  · refine ⟨(a + b) / 2, by linarith, by linarith, fun t _ ↦ ?_⟩
    exact image_eq_zero_of_notMem_tsupport (he ▸ notMem_empty t)
  have hm := hχc.isCompact.sSup_mem hne
  have hmb : sSup (tsupport χ) < b := hχb hm
  refine ⟨max ((sSup (tsupport χ) + b) / 2) ((a + b) / 2), lt_max_of_lt_right (by linarith),
    max_lt (by linarith) (by linarith), fun t ht ↦ image_eq_zero_of_notMem_tsupport fun hts ↦ ?_⟩
  have := le_csSup hχc.isCompact.bddAbove hts
  linarith [le_max_left ((sSup (tsupport χ) + b) / 2) ((a + b) / 2)]


/-- A `C¹` function that vanishes from time `B` on has derivative zero after `B`. -/
lemma deriv_eq_zero_of_forall_le {χ : ℝ → ℝ} {B t : ℝ} (hB : ∀ s, B ≤ s → χ s = 0) (ht : B < t) :
    deriv χ t = 0 := by
  have h : χ =ᶠ[𝓝 t] fun _ ↦ 0 :=
    eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hB s (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

/-- The primitive `G t = c + ∫_a^t k` solves the time identity with initial value `c`: for `χ`
smooth with compact support in `(-∞, b)`, `∫_a^b (χ' G + χ k) = -χ(a) c`. -/
lemma setIntegral_deriv_mul_const_add_primitive {χ k : ℝ → ℝ} {c : ℝ} (hab : a < b)
    (hk : IntegrableOn k (Ioo a b)) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχb : tsupport χ ⊆ Iio b) :
    ∫ t in Ioo a b, (deriv χ t * (c + ∫ s in a..t, k s) + χ t * k t) = -(χ a * c) := by
  obtain ⟨B, haB, hBb, hB⟩ := exists_forall_le_eq_zero hab hχc hχb
  have hkB : IntegrableOn k (uIcc a B) := by
    rw [uIcc_of_le haB.le, integrableOn_Icc_iff_integrableOn_Ioo]
    exact hk.mono_set (Ioo_subset_Ioo_right hBb.le)
  have hGc : ContinuousOn (fun t ↦ c + ∫ s in a..t, k s) (uIcc a B) :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval hkB)
  -- Only `(a, B]` contributes.
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (Ioc_subset_Ioo_right hBb) fun t ht ↦ ?_, ← intervalIntegral.integral_of_le haB.le,
    intervalIntegral.integral_add (f := fun t ↦ deriv χ t * (c + ∫ s in a..t, k s))
      (g := fun t ↦ χ t * k t) ((hχ.continuous_deriv le_rfl).continuousOn.mul hGc
      |>.intervalIntegrable) ((hkB.intervalIntegrable).continuousOn_mul hχ.continuous.continuousOn),
    integral_deriv_mul_const_add_primitive hχ (hB B le_rfl) hkB.intervalIntegrable]
  · ring
  · have htB : B < t := lt_of_not_ge fun h ↦ ht.2 ⟨ht.1.1, h⟩
    simp [hB t htB.le, deriv_eq_zero_of_forall_le hB htB]

/-- A constant `k₀` with `∫_{(a, b)} χ' k₀ = 0` for every smooth compactly supported `χ` vanishing
near `b` is zero: test with a bump equal to `1` at `a`. -/
lemma eq_zero_of_forall_integral_deriv_mul_const_eq_zero {k₀ : ℝ} (hab : a < b)
    (h : ∀ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Iio b →
      ∫ t in Ioo a b, deriv χ t * k₀ = 0) : k₀ = 0 := by
  let β : ContDiffBump a := ⟨(b - a) / 4, (b - a) / 2, by linarith, by linarith⟩
  have hβb : tsupport β ⊆ Iio b := by
    rw [β.tsupport_eq, Real.closedBall_eq_Icc]
    exact fun t ht ↦ by simp only [mem_Iio]; linarith [ht.2, show β.rOut = (b - a) / 2 from rfl]
  have h0' := h β β.contDiff β.hasCompactSupport hβb
  rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    ((β.contDiff (n := 1)).contDiffOn).absolutelyContinuousOnInterval.integral_deriv_eq_sub,
    β.zero_of_le_dist (by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; change (b - a) / 2 ≤ b - a; linarith),
    β.one_of_mem_closedBall (mem_closedBall_self (by positivity))] at h0'
  linarith

/-- **Identification of a weak primitive.** Let `g` and `k` be integrable on `(a, b)` and satisfy
the time identity `∫_a^b (χ' g + χ k) + χ(a) c = 0` for every smooth `χ` with compact support in
`(-∞, b)`. Then `g t = c + ∫_a^t k` for almost every `t ∈ (a, b)`. -/
lemma ae_eq_const_add_primitive {g k : ℝ → ℝ} {c : ℝ} (hab : a < b)
    (hg : IntegrableOn g (Ioo a b)) (hk : IntegrableOn k (Ioo a b))
    (h : ∀ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Iio b →
      (∫ t in Ioo a b, (deriv χ t * g t + χ t * k t)) + χ a * c = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), g t = c + ∫ s in a..t, k s := by
  set G : ℝ → ℝ := fun t ↦ c + ∫ s in a..t, k s
  have hGi : IntegrableOn G (Ioo a b) := by
    have hkI : IntegrableOn k (uIcc a b) := by
      rwa [uIcc_of_le hab.le, integrableOn_Icc_iff_integrableOn_Ioo]
    have hGc : ContinuousOn G (uIcc a b) :=
      continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval hkI)
    rw [uIcc_of_le hab.le] at hGc
    exact (hGc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  -- Every admissible `χ` annihilates `g - G` against its derivative.
  have hkey (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
      (hχb : tsupport χ ⊆ Iio b) : ∫ t in Ioo a b, deriv χ t * (g t - G t) = 0 := by
    have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
    have hDχ := hχ1.continuous_deriv le_rfl
    obtain ⟨C, hC⟩ := hDχ.bounded_above_of_compact_support (hχc.deriv)
    obtain ⟨C', hC'⟩ := hχ1.continuous.bounded_above_of_compact_support hχc
    have hb (f : ℝ → ℝ) (hf : IntegrableOn f (Ioo a b) volume) (φ : ℝ → ℝ) (hφ : Continuous φ)
        (hφC : ∀ t, ‖φ t‖ ≤ C ∨ ‖φ t‖ ≤ C') : IntegrableOn (fun t ↦ φ t * f t) (Ioo a b) :=
      Integrable.bdd_mul (μ := volume.restrict (Ioo a b)) hf hφ.aestronglyMeasurable
        (c := max C C') (ae_of_all _ fun t ↦
        (hφC t).elim (fun h ↦ h.trans (le_max_left _ _)) fun h ↦ h.trans (le_max_right _ _))
    have h₁ := h χ hχ hχc hχb
    have h₂ := setIntegral_deriv_mul_const_add_primitive (c := c) hab hk hχ1 hχc hχb
    rw [integral_add (hb g hg _ hDχ fun t ↦ .inl (hC t)) (hb k hk _ hχ1.continuous
      fun t ↦ .inr (hC' t))] at h₁
    rw [integral_add (hb G hGi _ hDχ fun t ↦ .inl (hC t)) (hb k hk _ hχ1.continuous
      fun t ↦ .inr (hC' t))] at h₂
    simp_rw [mul_sub]
    rw [integral_sub (hb g hg _ hDχ fun t ↦ .inl (hC t)) (hb G hGi _ hDχ fun t ↦ .inl (hC t))]
    linarith
  -- By the du Bois-Reymond lemma `g - G` is almost everywhere a constant `k₀` on `(a, b)`.
  obtain ⟨k₀, hk₀⟩ :=
    (hg.sub hGi).locallyIntegrableOn.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero
    fun ψ hψ hψs ↦ by
      have hψc : HasCompactSupport ψ :=
        isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b) fun t ht ↦ by
        rw [notMem_support.1 fun h ↦ ht (hψs (support_deriv_subset h)), zero_smul]]
      simpa only [smul_eq_mul, Pi.sub_apply] using
        hkey ψ hψ hψc (hψs.trans fun t ht ↦ ht.2)
  have hk0 : k₀ = 0 := eq_zero_of_forall_integral_deriv_mul_const_eq_zero hab
    fun χ hχ hχc hχb ↦ by
      rw [← hkey χ hχ hχc hχb]
      exact integral_congr_ae (hk₀.mono fun t ht ↦ by
        change deriv χ t * k₀ = deriv χ t * (g t - G t)
        rw [← show (g - G) t = k₀ from ht]; rfl)
  filter_upwards [hk₀] with t ht
  exact sub_eq_zero.1 (ht.trans hk0)

/-- **Identification of a weak primitive, continuous version.** If moreover `g` is continuous on
`[a, b]`, then `g t = c + ∫_a^t k` for every `t ∈ [a, b]`. -/
lemma eq_const_add_primitive {g k : ℝ → ℝ} {c : ℝ} (hab : a < b) (hgc : ContinuousOn g (Icc a b))
    (hk : IntegrableOn k (Ioo a b))
    (h : ∀ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Iio b →
      (∫ t in Ioo a b, (deriv χ t * g t + χ t * k t)) + χ a * c = 0) :
    ∀ t ∈ Icc a b, g t = c + ∫ s in a..t, k s := by
  have hkI : IntegrableOn k (uIcc a b) := by
    rwa [uIcc_of_le hab.le, integrableOn_Icc_iff_integrableOn_Ioo]
  have hGc : ContinuousOn (fun t ↦ c + ∫ s in a..t, k s) (Icc a b) := by
    rw [← uIcc_of_le hab.le]
    exact continuousOn_const.fun_add (intervalIntegral.continuousOn_primitive_interval hkI)
  have hae := ae_eq_const_add_primitive hab
    ((hgc.integrableOn_Icc).mono_set Ioo_subset_Icc_self) hk h
  have hEq : EqOn g (fun t ↦ c + ∫ s in a..t, k s) (Ioo a b) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hgc.mono Ioo_subset_Icc_self)
      (hGc.mono Ioo_subset_Icc_self)
  exact hEq.of_subset_closure hgc hGc Ioo_subset_Icc_self (closure_Ioo hab.ne).ge

end TauCeti
