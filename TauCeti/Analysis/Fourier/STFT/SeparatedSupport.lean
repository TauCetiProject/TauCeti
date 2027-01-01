/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Basic

/-!
# Phase ambiguity for windows with bounded essential support

No translate of a bounded window support can meet two intervals separated by more
than its diameter. Changing the sign of one indicator then preserves the STFT
magnitude everywhere. Compare Bartusel, *Injectivity conditions for STFT phase
retrieval on ℤ, ℤ_d and ℝᵈ*, Example 5.4.5, pp. 56–57, for interval windows.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace TauCeti.TimeFrequencyAnalysis

local notation "H" => Lp ℂ 2 (volume : Measure ℝ)

private theorem exists_mem_Icc_of_stft_indicatorConstLp_ne_zero {g : H} {s : Set ℝ}
    (hg : ∀ᵐ t ∂volume, t ∉ s → g t = 0) {a b : ℝ} {z : ℝ × ℝ}
    (h : stft g (indicatorConstLp (s := Icc a b) 2 measurableSet_Icc
      measure_Icc_lt_top.ne 1) z ≠ 0) :
    ∃ t ∈ Icc a b, t - z.1 ∈ s := by
  by_contra! hdis
  apply h
  rw [stft_apply, inner_eq_zero_symm, L2.inner_indicatorConstLp_one]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (coeFn_shift z g),
    ae_restrict_of_ae ((measurePreserving_sub_right volume z.1).quasiMeasurePreserving.ae hg)]
    with t ht hz hgt
  simp [hz, hgt (hdis t ht)]

/-- For a window vanishing almost everywhere outside a bounded set, the sum and
difference of two sufficiently separated unit interval indicators have the same
STFT magnitude everywhere but do not differ by a global phase. -/
theorem norm_stft_eq_and_not_samePhase_of_isBounded {g : H} {s : Set ℝ}
    (hs : Bornology.IsBounded s) (hg : ∀ᵐ t ∂volume, t ∉ s → g t = 0) :
    let a := Metric.diam s + 2
    let u : H := indicatorConstLp (s := Icc 0 1) 2 measurableSet_Icc measure_Icc_lt_top.ne 1
    let v : H := indicatorConstLp (s := Icc a (a + 1)) 2 measurableSet_Icc measure_Icc_lt_top.ne 1
    (∀ z, ‖stft g (u + v) z‖ = ‖stft g (u - v) z‖) ∧
      ¬ ∃ c : ℂ, ‖c‖ = 1 ∧ u - v = c • (u + v) := by
  intro a u v
  constructor
  · intro z
    have h : stft g u z = 0 ∨ stft g v z = 0 := by
      by_contra! hn
      obtain ⟨x, hx, hxs⟩ := exists_mem_Icc_of_stft_indicatorConstLp_ne_zero hg hn.1
      obtain ⟨y, hy, hys⟩ := exists_mem_Icc_of_stft_indicatorConstLp_ne_zero hg hn.2
      have hd := Metric.dist_le_diam_of_mem hs hys hxs
      rw [Real.dist_eq, abs_le] at hd
      linarith [hx.2, hy.1]
    rw [stft_apply, stft_apply, inner_add_right, inner_sub_right]
    rcases h with h | h <;> simp [← stft_apply, h]
  · have ha : 1 < a := by linarith [Metric.diam_nonneg (s := s)]
    have hd : Disjoint (Icc (0 : ℝ) 1) (Icc a (a + 1)) :=
      disjoint_left.mpr fun _ hx hy ↦ (ha.trans_le hy.1).not_ge hx.2
    have huv : ⟪u, v⟫_ℂ = 0 := by
      simp [u, v, L2.inner_indicatorConstLp_one_indicatorConstLp_one, hd.inter_eq]
    rintro ⟨c, _, hc⟩
    have h₁ := congrArg (inner ℂ u) hc
    have h₂ := congrArg (inner ℂ v) hc
    simp only [inner_sub_right, inner_smul_right, inner_add_right, huv,
      inner_eq_zero_symm.mp huv, u, v, L2.inner_indicatorConstLp_one_indicatorConstLp_one,
      inter_self, Real.volume_real_Icc_of_le zero_le_one,
      Real.volume_real_Icc_of_le (le_add_of_nonneg_right zero_le_one)] at h₁ h₂
    norm_num at h₁
    norm_num [← h₁] at h₂

/-- The window and first signal piece are the indicator of `[0,1]`, and the
second piece is the indicator of `[3,4]`. The sign of the latter is invisible. -/
theorem norm_stft_eq_and_not_samePhase_indicatorConstLp :
    let u : H := indicatorConstLp (s := Icc 0 1) 2 measurableSet_Icc measure_Icc_lt_top.ne 1
    let v : H := indicatorConstLp (s := Icc 3 4) 2 measurableSet_Icc measure_Icc_lt_top.ne 1
    (∀ z, ‖stft u (u + v) z‖ = ‖stft u (u - v) z‖) ∧
      ¬ ∃ c : ℂ, ‖c‖ = 1 ∧ u - v = c • (u + v) := by
  intro u _
  have hu : ∀ᵐ t ∂volume, t ∉ Icc (0 : ℝ) 1 → u t = 0 := by
    filter_upwards [indicatorConstLp_coeFn (hs := measurableSet_Icc (a := (0 : ℝ)) (b := 1))
      (hμs := measure_Icc_lt_top (μ := volume) |>.ne) (c := (1 : ℂ)) (p := 2)] with t ht h
    exact ht.trans (indicator_of_notMem h _)
  have h := norm_stft_eq_and_not_samePhase_of_isBounded (Metric.isBounded_Icc 0 1) hu
  norm_num only [Real.diam_Icc zero_le_one] at h
  exact h

end TauCeti.TimeFrequencyAnalysis
