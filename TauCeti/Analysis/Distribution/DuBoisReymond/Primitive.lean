/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Weak primitives on an interval

Let `g` and `k` be integrable on `(a, b)`, with values in a real Banach space, and suppose that
for every smooth compactly supported `χ` with `tsupport χ ⊆ (-∞, b)`

`∫_a^b (χ' g + χ k) + χ(a) c = 0`.

This is the weak form of `g' = k` with `g a = c`. Then `g t = c + ∫_a^t k` at almost every
`t ∈ (a, b)` (`TauCeti.ae_eq_const_add_primitive`), and at every `t ∈ [a, b]` if `g` is continuous
on `[a, b]` (`TauCeti.eq_const_add_primitive`).

Tests supported in `(a, b)` make `k` the weak derivative of `g` on `(a, b)`, so `g` is almost
everywhere a constant `c'` plus `∫_a^t k`
(`TauCeti.HasWeakLineDerivOn.exists_ae_eq_add_intervalIntegral_left`). Integrating by parts
against a bump equal to `1` at `a` and vanishing at `b`
(`TauCeti.HasWeakLineDerivOn.integral_deriv_smul_eq_sub`) shows that `c' = c`.

## Main declarations

* `TauCeti.ae_eq_const_add_primitive`: identification of a weak primitive almost everywhere.
* `TauCeti.eq_const_add_primitive`: identification at every time, for continuous `g`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {a b : ℝ}

/-- **Identification of a weak primitive.** Let `g` and `k` be integrable on `(a, b)` and satisfy
the time identity `∫_a^b (χ' g + χ k) + χ(a) c = 0` for every smooth `χ` with compact support in
`(-∞, b)`. Then `g t = c + ∫_a^t k` for almost every `t ∈ (a, b)`. -/
theorem ae_eq_const_add_primitive {g k : ℝ → F} {c : F} (hab : a < b)
    (hg : IntegrableOn g (Ioo a b)) (hk : IntegrableOn k (Ioo a b))
    (h : ∀ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Iio b →
      (∫ t in Ioo a b, (deriv χ t • g t + χ t • k t)) + χ a • c = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), g t = c + ∫ s in a..t, k s := by
  -- The tested identity, as a sum of two interval integrals.
  have hsplit (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
      ∫ t in Ioo a b, (deriv χ t • g t + χ t • k t) =
        (∫ t in a..b, deriv χ t • g t) + ∫ t in a..b, χ t • k t := by
    have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
    simp only [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    exact integral_add
      (hg.smul_of_top_right ((hχ1.continuous_deriv le_rfl).memLp_top_of_hasCompactSupport
        hχc.deriv _))
      (hk.smul_of_top_right (hχ1.continuous.memLp_top_of_hasCompactSupport hχc _))
  -- Tests supported in `(a, b)` vanish at `a`, so `k` is the weak derivative of `g` on `(a, b)`.
  have hW : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g k 1 :=
    hasWeakLineDerivOn_of_intervalIntegral_test hab.le g k
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hg)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hk) fun χ hχ hχs ↦ by
        have hχc : HasCompactSupport χ :=
          isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) (hχs.trans Ioo_subset_Icc_self)
        have hχa : χ a = 0 := image_eq_zero_of_notMem_tsupport fun ha ↦ lt_irrefl a (hχs ha).1
        have h₀ := h χ hχ hχc (hχs.trans fun t ht ↦ ht.2)
        rw [hsplit χ hχ hχc, hχa, zero_smul, add_zero] at h₀
        exact eq_neg_of_add_eq_zero_left h₀
  obtain ⟨c', hc'⟩ := hW.exists_ae_eq_add_intervalIntegral_left hk
  -- A bump equal to `1` at `a` and vanishing at `b` identifies `c'` with `c`.
  let β : ContDiffBump a := ⟨(b - a) / 4, (b - a) / 2, by linarith, by linarith⟩
  have hβ : β.rOut = (b - a) / 2 := rfl
  have hβb : tsupport β ⊆ Iio b := by
    rw [β.tsupport_eq, Real.closedBall_eq_Icc, hβ]
    exact fun t ht ↦ by simp only [mem_Iio]; linarith [ht.2]
  have hβa : β a = 1 := β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)
  have hβb0 : β b = 0 :=
    β.zero_of_le_dist (by rw [Real.dist_eq, abs_of_pos (by linarith), hβ]; linarith)
  have hvc : ContinuousOn (fun t ↦ c' + ∫ s in a..t, k s) (Icc a b) := by
    rw [← uIcc_of_le hab.le]
    exact continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval
      (by rwa [uIcc_of_le hab.le, integrableOn_Icc_iff_integrableOn_Ioo]))
  have hgv : ∫ t in a..b, deriv β t • g t =
      ∫ t in a..b, deriv β t • (c' + ∫ s in a..t, k s) := by
    simp only [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hc'.mono fun t ht ↦ by simp only [ht])
  have h₀ := h β β.contDiff β.hasCompactSupport hβb
  rw [hsplit β β.contDiff β.hasCompactSupport, hgv,
    hW.integral_deriv_smul_eq_sub hk hvc hc' hab.le (β.contDiff (n := 1)), hβa, hβb0,
    intervalIntegral.integral_same] at h₀
  simp only [zero_smul, one_smul, zero_sub, add_zero] at h₀
  rw [sub_add_cancel, neg_add_eq_zero] at h₀
  obtain rfl := h₀
  exact hc'

/-- **Identification of a weak primitive, continuous version.** If moreover `g` is continuous on
`[a, b]`, then `g t = c + ∫_a^t k` for every `t ∈ [a, b]`. -/
theorem eq_const_add_primitive {g k : ℝ → F} {c : F} (hab : a < b) (hgc : ContinuousOn g (Icc a b))
    (hk : IntegrableOn k (Ioo a b))
    (h : ∀ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Iio b →
      (∫ t in Ioo a b, (deriv χ t • g t + χ t • k t)) + χ a • c = 0) :
    ∀ t ∈ Icc a b, g t = c + ∫ s in a..t, k s := by
  have hkI : IntegrableOn k (uIcc a b) := by
    rwa [uIcc_of_le hab.le, integrableOn_Icc_iff_integrableOn_Ioo]
  have hGc : ContinuousOn (fun t ↦ c + ∫ s in a..t, k s) (Icc a b) := by
    rw [← uIcc_of_le hab.le]
    exact continuousOn_const.fun_add (intervalIntegral.continuousOn_primitive_interval hkI)
  have hae := ae_eq_const_add_primitive hab
    ((hgc.integrableOn_Icc).mono_set Ioo_subset_Icc_self) hk h
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae
  exact Measure.eqOn_Icc_of_ae_eq volume hab.ne hae hgc hGc

end TauCeti
