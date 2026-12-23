/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Operational
import TauCeti.Analysis.SpecialFunctions.Bessel.LargeArgument.Hankel
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic

/-!
# Decay of the Hankel transform of test functions

For data compactly supported inside the positive half-line, the two ends of the inversion
integral require different estimates. For data continuous on their support, the transform
is `O(k ^ ν.re)` near zero. At infinity each pair of continuous derivatives on the positive
half-line gains two powers of decay on top of the half power from the Bessel kernel.
Separating the ends allows arbitrary complex
orders, including real orders between `-1` and `-1/2` for which the global square-root
kernel bound fails.

We use the Bessel operator identity of Debnath and Bhatta, *Integral Transforms and
Their Applications*, 3rd ed., Theorem 7.3.4, and the kernel estimates from DLMF
10.2.2 and 10.7.8.
-/

public section

open Asymptotics TauCeti Filter MeasureTheory Set Topology

namespace Complex

variable {f : ℝ → ℂ}

/-- Transfer a power bound uniform over dilations by points of the support. -/
private theorem hankelTransform_power_bound (ν : ℂ) (hf : ContinuousOn f (tsupport f))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) {l : Filter ℝ} {a C : ℝ}
    (h : ∀ᶠ k : ℝ in l, 0 < k ∧ ∀ r ∈ tsupport f, ‖besselJ ν ((k : ℂ) * r)‖ ≤ C * (k * r) ^ a) :
    hankelTransform ν f =O[l] fun k ↦ k ^ a := by
  have hw : ContinuousOn (fun r : ℝ ↦ ‖f r‖ * (C * r ^ a) * ‖r‖) (tsupport f) :=
    (hf.norm.mul (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ hr ↦ Or.inl (ne_of_gt (hs hr))))).mul continuousOn_id.norm
  obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn hw
  refine IsBigO.of_bound (M * volume.real (tsupport f)) ?_
  filter_upwards [h] with k hk
  have hz (r : ℝ) (hr : r ∉ tsupport f) :
      f r * besselJ ν ((k : ℂ) * r) * r = 0 := by simp [image_eq_zero_of_notMem_tsupport hr]
  rw [hankelTransform_def, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    measurableSet_Ioi hs (fun r hr ↦ hz r hr.2),
    Real.norm_of_nonneg (Real.rpow_nonneg hk.1.le _), mul_right_comm]
  apply norm_setIntegral_le_of_norm_le_const hc.isCompact.measure_lt_top
  intro r hr
  have hr' : 0 < r := hs hr
  rw [norm_mul, norm_mul, norm_real]
  calc
    _ ≤ ‖f r‖ * (C * (k * r) ^ a) * ‖r‖ := by gcongr; exact hk.2 r hr
    _ = ‖f r‖ * (C * r ^ a) * ‖r‖ * k ^ a := by rw [Real.mul_rpow hk.1.le hr'.le]; ring
    _ ≤ M * k ^ a := mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hM r hr)) (Real.rpow_nonneg hk.1.le _)

/-- For data continuous on their compact support inside `(0, ∞)`, the Hankel transform
is `O(k ^ ν.re)` near zero. -/
theorem isBigO_hankelTransform_nhdsGT_zero (ν : ℂ) (hf : ContinuousOn f (tsupport f))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    hankelTransform ν f =O[𝓝[>] 0] fun k ↦ k ^ ν.re := by
  have hE : Continuous (fun p : ℝ × ℝ ↦ besselJEntire ν ((↑(p.1 * p.2) : ℂ) ^ 2)) :=
    (differentiable_besselJEntire ν).continuous.comp (by fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hc.isCompact :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ tsupport f)).exists_bound_of_continuousOn hE.continuousOn
  refine hankelTransform_power_bound ν hf hc hs (C := C) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds zero_lt_one)] with k (hk : 0 < k) (hk' : k < 1)
  refine ⟨hk, fun r hr ↦ ?_⟩
  have hp := mul_pos hk (hs hr)
  rw [← ofReal_mul, besselJ_eq_cpow_mul_besselJEntire, norm_mul,
    norm_cpow_eq_rpow_re_of_pos hp, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC (k, r) ⟨⟨hk.le, hk'.le⟩, hr⟩) (Real.rpow_nonneg hp.le _)

private theorem hankelTransform_decay_base (ν : ℂ) (hf : ContinuousOn f (tsupport f))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    hankelTransform ν f =O[atTop] fun k ↦ k ^ (-(1 / 2) : ℝ) := by
  obtain ⟨a, ha', ha⟩ :=
    hc.isCompact.exists_forall_le' (a := 0) continuousOn_id (fun _ hr ↦ hs hr)
  obtain ⟨C, hC⟩ := (isBigO_besselJ_ofReal ν).bound
  obtain ⟨X, hX⟩ := eventually_atTop.1 hC
  refine hankelTransform_power_bound ν hf hc hs (C := C) ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (X / a)] with k hk hk'
  refine ⟨hk, fun r hr ↦ ?_⟩
  have hkr := (div_le_iff₀ ha').1 hk' |>.trans
    (mul_le_mul_of_nonneg_left (ha r hr) hk.le)
  simpa only [ofReal_mul, Real.norm_of_nonneg (Real.rpow_nonneg (mul_pos hk (hs hr)).le _)]
    using hX (k * r) hkr

/-- Each pair of continuous derivatives on the positive half-line gives two additional
powers of decay at infinity. In particular smooth test functions have rapidly decreasing
Hankel transforms for every complex order. -/
theorem isBigO_hankelTransform_atTop (ν : ℂ) (j : ℕ)
    (hf : ContDiffOn ℝ (↑(2 * j : ℕ)) f (Ioi 0))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    hankelTransform ν f =O[atTop] fun k ↦ k ^ (-(1 / 2) - 2 * j : ℝ) := by
  induction j generalizing f with
  | zero => simpa using hankelTransform_decay_base ν (hf.continuousOn.mono hs) hc hs
  | succ j ih =>
    rw [Nat.mul_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hf
    -- The Bessel operator preserves support and costs two derivatives away from zero.
    let g (r : ℝ) := deriv (deriv f) r + deriv f r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r
    have hsub : tsupport g ⊆ tsupport f := by
      apply closure_minimal _ (isClosed_tsupport f)
      intro r hr
      by_contra hn
      have hn' : r ∉ tsupport (deriv f) := fun h ↦ hn (tsupport_deriv_subset h)
      exact hr (by simp [g, image_eq_zero_of_notMem_tsupport hn,
        deriv_of_notMem_tsupport hn, deriv_of_notMem_tsupport hn'])
    have hcg : HasCompactSupport g := hc.isCompact.of_isClosed_subset (isClosed_tsupport g) hsub
    have hsg := hsub.trans hs
    have hd : ContDiffOn ℝ (2 * j + 1) (deriv f) (Ioi 0) :=
      hf.deriv_of_isOpen isOpen_Ioi (by rw [add_assoc, one_add_one_eq_two])
    have hdd : ContDiffOn ℝ (2 * j) (deriv (deriv f)) (Ioi 0) :=
      hd.deriv_of_isOpen isOpen_Ioi le_rfl
    have hg : ContDiffOn ℝ (2 * j) g (Ioi 0) := by
      have hr : ∀ r ∈ Ioi (0 : ℝ), (r : ℂ) ≠ 0 := fun _ h ↦ ofReal_ne_zero.mpr (ne_of_gt h)
      have hcoe : ContDiffOn ℝ (2 * j) (fun r : ℝ ↦ (r : ℂ)) (Ioi 0) :=
        ofRealCLM.contDiff.contDiffOn
      simp only [g, div_eq_mul_inv]
      exact (hdd.add ((hd.of_le le_self_add).mul (hcoe.inv hr))).sub
        ((contDiffOn_const.mul ((hcoe.pow 2).inv (fun r h ↦ pow_ne_zero _ (hr r h)))).mul
          (hf.of_le le_self_add))
    -- Transfer the inductive bound back to f by cancelling the spectral factor.
    obtain ⟨C, hC⟩ := (ih (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hg) hcg hsg).bound
    refine IsBigO.of_bound C ?_
    filter_upwards [hC, eventually_gt_atTop 0] with k hk hk'
    have he : hankelTransform ν g k = -(k : ℂ) ^ 2 * hankelTransform ν f k :=
      hankelTransform_besselOperator_of_integrableOn ν hk'.le (hf.of_le le_add_self) hc hs
        (integrableOn_hankelIntegrand_of_hasCompactSupport ν k (hg.continuousOn.mono hsg) hcg hsg)
    rw [he, norm_mul, norm_neg, norm_pow, norm_real, Real.norm_of_nonneg hk'.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hk'.le _)] at hk
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hk'.le _), Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (pow_pos hk' 2)
    rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hk']
    rw [show (↑(2 : ℕ) : ℝ) + (-(1 / 2) - 2 * (↑j + 1)) = -(1 / 2) - 2 * j by
      push_cast; ring]
    simpa only [Real.rpow_natCast] using hk

end Complex
