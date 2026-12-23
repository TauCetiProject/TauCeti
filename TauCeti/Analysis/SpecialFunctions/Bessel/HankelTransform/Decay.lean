/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Operational
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Kernel
import TauCeti.Analysis.SpecialFunctions.Bessel.LargeArgument.Hankel
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic

/-!
# Decay of the Hankel transform of test functions

For data compactly supported inside the positive half-line, the two ends of the inversion
integral require different estimates. Near zero the transform is of order at most
`k ^ ν.re`. At infinity each pair of derivatives gains two powers of decay on top of
the half power from the Bessel kernel. Separating the ends allows arbitrary complex
orders, including real orders between `-1` and `-1/2` for which the global square-root
kernel bound fails.

We use the Bessel operator identity of Debnath and Bhatta, *Integral Transforms and
Their Applications*, 3rd ed., Theorem 7.3.4, and the kernel estimates from DLMF
10.2.2 and 10.7.8.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set Topology

namespace TauCeti

variable {f : ℝ → ℂ}

/-- Transfer a power bound uniform over dilations by points of the support. -/
private theorem hankelTransform_power_bound (ν : ℂ) (hf : ContinuousOn f (Ioi 0))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) {l : Filter ℝ} {a C : ℝ}
    (h : ∀ᶠ k : ℝ in l, 0 < k ∧ ∀ r ∈ tsupport f, ‖besselJ ν ((k : ℂ) * r)‖ ≤ C * (k * r) ^ a) :
    hankelTransform ν f =O[l] fun k ↦ k ^ a := by
  have hw : ContinuousOn (fun r : ℝ ↦ ‖f r‖ * (C * r ^ a) * ‖r‖) (tsupport f) :=
    ((hf.mono hs).norm.mul (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ hr ↦ Or.inl (ne_of_gt (hs hr))))).mul continuousOn_id.norm
  obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn hw
  refine IsBigO.of_bound (M * volume.real (tsupport f)) ?_
  filter_upwards [h] with k hk
  have hz (r : ℝ) (hr : r ∉ tsupport f) :
      f r * besselJ ν ((k : ℂ) * r) * r = 0 := by simp [image_eq_zero_of_notMem_tsupport hr]
  rw [hankelTransform_def, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun r hr ↦ hz r (mt (@hs r) hr)), ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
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

/-- Near zero the Hankel transform of continuous data compactly supported in `(0, ∞)`
is `O(k ^ ν.re)`. -/
theorem isBigO_hankelTransform_nhdsGT_zero (ν : ℂ) (hf : ContinuousOn f (Ioi 0))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    hankelTransform ν f =O[𝓝[>] 0] fun k ↦ k ^ ν.re := by
  obtain ⟨R, hR⟩ := hc.isCompact.bddAbove
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (R ^ 2)).exists_bound_of_continuousOn
    (differentiable_besselJEntire ν).continuous.continuousOn
  refine hankelTransform_power_bound ν hf hc hs (C := C) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds zero_lt_one)] with k (hk : 0 < k) (hk' : k < 1)
  refine ⟨hk, fun r hr ↦ ?_⟩
  have hr' : 0 < r := hs hr
  have hp := mul_pos hk hr'
  have hkr : k * r ≤ R := (mul_le_of_le_one_left hr'.le hk'.le).trans (hR hr)
  rw [← ofReal_mul, besselJ_eq_cpow_mul_besselJEntire, norm_mul,
    norm_cpow_eq_rpow_re_of_pos hp, mul_comm C]
  refine mul_le_mul_of_nonneg_left (hC _ (mem_closedBall_zero_iff.2 ?_))
    (Real.rpow_nonneg hp.le _)
  rw [norm_pow, norm_real, Real.norm_of_nonneg hp.le]
  exact pow_le_pow_left₀ hp.le hkr 2

private theorem hankelTransform_decay_base (ν : ℂ) (hf : ContinuousOn f (Ioi 0))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    hankelTransform ν f =O[atTop] fun k ↦ k ^ (-(1 / 2) : ℝ) := by
  -- Adjoin a positive point so the minimum also exists for the zero function.
  obtain ⟨a, ha⟩ := (hc.isCompact.insert 1).exists_isLeast (insert_nonempty _ _)
  have ha' : 0 < a := insert_subset one_pos hs ha.1
  obtain ⟨C, hC⟩ := (isBigO_besselJ_ofReal ν).bound
  obtain ⟨X, hX⟩ := eventually_atTop.1 hC
  refine hankelTransform_power_bound ν hf hc hs (C := C) ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (X / a)] with k hk hk'
  refine ⟨hk, fun r hr ↦ ?_⟩
  have hkr := (div_le_iff₀ ha').1 hk' |>.trans
    (mul_le_mul_of_nonneg_left (ha.2 (mem_insert_of_mem _ hr)) hk.le)
  simpa only [ofReal_mul, Real.norm_of_nonneg (Real.rpow_nonneg (mul_pos hk (hs hr)).le _)]
    using hX (k * r) hkr

/-- The integrability needed to apply the operational rule at arbitrary order. -/
theorem integrableOn_hankelIntegrand_of_hasCompactSupport (ν : ℂ) (k : ℝ)
    (hf : ContinuousOn f (Ioi 0)) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    IntegrableOn (fun r : ℝ ↦ f r * besselJ ν (k * r) * r) (Ioi 0) := by
  have hsub : Function.support (fun r : ℝ ↦ f r * besselJ ν (k * r) * r) ⊆ tsupport f := by
    intro r hr
    by_contra hn
    exact hr (by simp [image_eq_zero_of_notMem_tsupport hn])
  apply Integrable.integrableOn
  rw [← integrableOn_iff_integrable_of_support_subset hsub]
  apply ContinuousOn.integrableOn_compact hc.isCompact
  intro r hr
  have hd := hasDerivAt_ofReal_mul_besselJ_mul ν k (ne_of_gt (hs hr))
  simpa only [Pi.mul_def, mul_assoc, mul_comm (besselJ ν _)] using
    ((hf.mono hs r hr).mul hd.continuousAt.continuousWithinAt)

private theorem hankelTransform_besselOperator_of_integrableOn (ν : ℂ) {k : ℝ} (hk : 0 ≤ k)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0)
    (hint : IntegrableOn (fun r : ℝ ↦
      (deriv (deriv f) r + deriv f r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) *
        besselJ ν (k * r) * r) (Ioi 0)) :
    hankelTransform ν (fun r ↦
      deriv (deriv f) r + deriv f r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) k =
      -(k : ℂ) ^ 2 * hankelTransform ν f k := by
  have hd : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hlim (l : Filter ℝ) (hl : ∀ᶠ r in l, r ∉ tsupport f) :
      Tendsto (fun r : ℝ ↦ (r : ℂ) * (deriv f r * besselJ ν (k * r) -
        k * f r * deriv (besselJ ν) (k * r))) l (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl] with r hr
    have hr' : r ∉ tsupport (deriv f) := fun h ↦ hr (tsupport_deriv_subset h)
    simp [image_eq_zero_of_notMem_tsupport hr, image_eq_zero_of_notMem_tsupport hr']
  obtain ⟨R, hR⟩ := hc.isCompact.bddAbove
  exact hankelTransform_besselOperator hk
    (fun r hr ↦ (hf.differentiableOn (by norm_num) r hr).differentiableAt
      (isOpen_Ioi.mem_nhds hr) |>.hasDerivAt)
    (fun r hr ↦ (hd.differentiableOn one_ne_zero r hr).differentiableAt
      (isOpen_Ioi.mem_nhds hr) |>.hasDerivAt)
    (integrableOn_hankelIntegrand_of_hasCompactSupport ν k hf.continuousOn hc hs)
    hint
    (hlim _ (mem_nhdsWithin_of_mem_nhds ((isClosed_tsupport f).isOpen_compl.mem_nhds
      (fun h ↦ lt_irrefl 0 (hs h)))))
    (hlim _ ((eventually_gt_atTop R).mono fun _ hr h ↦ hr.not_ge (hR h)))

/-- Each pair of continuous derivatives on the positive half-line gives two additional
powers of decay at infinity. In particular smooth test functions have rapidly decreasing
Hankel transforms for every complex order. -/
theorem isBigO_hankelTransform_atTop (ν : ℂ) (j : ℕ)
    (hf : ContDiffOn ℝ (↑(2 * j : ℕ)) f (Ioi 0))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    hankelTransform ν f =O[atTop] fun k ↦ k ^ (-(1 / 2) - 2 * j : ℝ) := by
  induction j generalizing f with
  | zero => simpa using hankelTransform_decay_base ν hf.continuousOn hc hs
  | succ j ih =>
    rw [Nat.mul_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hf
    -- The Bessel operator preserves support and costs two derivatives away from zero.
    let g (r : ℝ) := deriv (deriv f) r + deriv f r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r
    have hsub : tsupport g ⊆ tsupport f := by
      apply closure_minimal _ (isClosed_tsupport f)
      intro r hr
      by_contra hn
      have hn' : r ∉ tsupport (deriv f) := fun h ↦ hn (tsupport_deriv_subset h)
      have hn'' : r ∉ tsupport (deriv (deriv f)) := fun h ↦ hn' (tsupport_deriv_subset h)
      exact hr (by simp [g, image_eq_zero_of_notMem_tsupport hn,
        image_eq_zero_of_notMem_tsupport hn', image_eq_zero_of_notMem_tsupport hn''])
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
        (integrableOn_hankelIntegrand_of_hasCompactSupport ν k hg.continuousOn hcg hsg)
    rw [he, norm_mul, norm_neg, norm_pow, norm_real, Real.norm_of_nonneg hk'.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hk'.le _)] at hk
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hk'.le _), Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (pow_pos hk' 2)
    rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hk']
    rw [show (↑(2 : ℕ) : ℝ) + (-(1 / 2) - 2 * (↑j + 1)) = -(1 / 2) - 2 * j by
      push_cast; ring]
    simpa only [Real.rpow_natCast] using hk

end TauCeti
