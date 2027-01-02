/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Bound
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Operational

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
  obtain ⟨X, hX⟩ := hc.isCompact.bddAbove
  obtain ⟨C, -, hC⟩ := exists_norm_besselJ_le_norm_cpow_mul ν X
  refine hankelTransform_power_bound ν hf hc hs (C := C) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds zero_lt_one)] with k (hk : 0 < k) (hk' : k < 1)
  refine ⟨hk, fun r hr ↦ ?_⟩
  have hp := mul_pos hk (hs hr)
  have h := hC (k * r : ℝ) (by
    rw [norm_real, Real.norm_of_nonneg hp.le]
    exact (mul_le_of_le_one_left (hs hr).le hk'.le).trans (hX hr))
  rw [← ofReal_mul, mul_comm C]
  rwa [norm_cpow_eq_rpow_re_of_pos hp] at h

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

/-- For functions compactly supported in `(0, ∞)`, each pair of continuous derivatives there
gives two additional powers of decay at infinity. In particular, smooth functions compactly
supported in `(0, ∞)` have rapidly decreasing Hankel transforms for every complex order. -/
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
    have hsub := tsupport_besselOperator_subset ν f
    have hcg : HasCompactSupport g := hc.isCompact.of_isClosed_subset (isClosed_tsupport g) hsub
    have hsg := hsub.trans hs
    have hg : ContDiffOn ℝ (2 * j) g (Ioi 0) :=
      contDiffOn_besselOperator ν isOpen_Ioi (lt_irrefl 0) hf
    have hdecay := ih (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hg) hcg hsg
    have hfactor : (fun k : ℝ ↦ (-(k : ℂ) ^ 2)⁻¹) =O[atTop] fun k ↦ k ^ (-2 : ℝ) := by
      apply IsBigO.of_norm_left
      refine (isBigO_refl _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop 0] with k hk
      simp [Real.rpow_neg hk.le, Real.norm_of_nonneg hk.le]
    refine (hfactor.mul hdecay).congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with k hk
      have he : hankelTransform ν g k = -(k : ℂ) ^ 2 * hankelTransform ν f k :=
        hankelTransform_besselOperator_of_hasCompactSupport ν hk.le (hf.of_le le_add_self) hc hs
      have hk' : -(k : ℂ) ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (ofReal_ne_zero.mpr hk.ne'))
      rw [he, inv_mul_cancel_left₀ hk']
    · filter_upwards [eventually_gt_atTop 0] with k hk
      rw [← Real.rpow_add hk, Nat.cast_succ]
      congr 1
      ring

end Complex

open Complex
open scoped ContDiff

namespace TauCeti

/-- For `Re ν > -1`, compact support in `(0, ∞)` and enough derivatives for decay of
order `1/2 + 2j > max (Re ν + 2) 2` give integrability with weight `(k ^ ν.re + 1) k`. -/
theorem integrableOn_weight_mul_hankelTransform_of_contDiff {ν : ℂ} (hν : -1 < ν.re)
    {φ : ℝ → ℂ} {j : ℕ} (hj : max (ν.re + 2) 2 < 1 / 2 + 2 * (j : ℝ))
    (hφ : ContDiffOn ℝ (↑(2 * j : ℕ)) φ (Ioi 0))
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    IntegrableOn (fun k ↦ (((k ^ ν.re + 1) * k : ℝ) : ℂ) * hankelTransform ν φ k) (Ioi 0) := by
  have hm := hφ.continuousOn.aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have hH := stronglyMeasurable_hankelTransform ν hm
  obtain ⟨D, hD⟩ := exists_norm_hankelTransform_le (ν := ν)
    (integrableOn_weight_mul_of_hasCompactSupport ν.re (hφ.continuousOn.mono hs) hc hs)
  have hcD : ContinuousOn (fun k : ℝ ↦ D * (|k| ^ ν.re + 1)) (Ioi 0) :=
    continuousOn_const.mul ((continuous_abs.continuousOn.rpow_const
      fun _ hk ↦ Or.inl (abs_pos.mpr (mem_Ioi.mp hk).ne').ne').add continuousOn_const)
  have hl : LocallyIntegrableOn (hankelTransform ν φ) (Ioi 0) :=
    (hcD.locallyIntegrableOn measurableSet_Ioi).mono hH.aestronglyMeasurable
      (.of_forall fun k ↦ (hD k).trans (le_abs_self _))
  have hO := isBigO_hankelTransform_atTop ν j hφ hc hs
  rw [show -(1 / 2 : ℝ) - 2 * j = -(1 / 2 + 2 * j) by ring] at hO
  have hZ := isBigO_hankelTransform_nhdsGT_zero ν (hφ.continuousOn.mono hs) hc hs
  have hi (s : ℝ) (ht : s < 1 / 2 + 2 * (j : ℝ)) (hz : -ν.re < s) :
      IntegrableOn (fun k ↦ k ^ (s - 1) * ‖hankelTransform ν φ k‖) (Ioi 0) := by
    simpa only [ofReal_re] using
      (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hl.aestronglyMeasurable
        (s := (s : ℂ))).mp (mellinConvergent_of_isBigO_rpow hl hO ht
          (b := -ν.re) (by simpa only [neg_neg] using hZ) hz)
  refine (integrable_norm_iff (((by fun_prop :
    Measurable fun k : ℝ ↦ (((k ^ ν.re + 1) * k : ℝ) : ℂ)).aestronglyMeasurable.mul
      hH.aestronglyMeasurable))).mp ?_
  refine IntegrableOn.congr_fun ((hi _ (max_lt_iff.mp hj).1 (by linarith)).add
    (hi _ (max_lt_iff.mp hj).2 (by linarith))) (fun k hk ↦ ?_) measurableSet_Ioi
  have hk0 := mem_Ioi.mp hk
  simp only [Pi.add_apply, Pi.mul_apply, norm_mul, norm_real, Real.norm_of_nonneg (by positivity :
    0 ≤ (k ^ ν.re + 1) * k), show ν.re + 2 - 1 = ν.re + 1 by ring,
    Real.rpow_add_one hk0.ne', show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  ring

/-- For `Re ν > -1`, the Hankel transform of smooth data compactly supported in `(0, ∞)`
is integrable with weight `(k ^ ν.re + 1) k`. -/
theorem integrableOn_weight_mul_hankelTransform {ν : ℂ} (hν : -1 < ν.re) {φ : ℝ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (Ioi 0))
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    IntegrableOn (fun k ↦ (((k ^ ν.re + 1) * k : ℝ) : ℂ) * hankelTransform ν φ k) (Ioi 0) := by
  obtain ⟨j, hj⟩ := exists_nat_ge (max (ν.re + 2) 2)
  exact integrableOn_weight_mul_hankelTransform_of_contDiff hν
    (by linarith [Nat.cast_nonneg (α := ℝ) j]) (contDiffOn_infty.1 hφ (2 * j)) hc hs

end TauCeti
