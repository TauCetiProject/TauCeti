/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.ODE.OneStep.Basic
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Uniform bounds for the defect of a one-step method

The order of a one-step method is computed by a Taylor expansion of its defect
`y (t + h) - y t - h • Φ t (y t) h` at one time `t`, as `h → 0`. The convergence theorem needs
more: a constant `C` with defect at most `C h ^ (p + 1)` for all steps inside `[a, b]`, up to the
end points and without a restriction to small `h`. For an increment function `Φ` of class `C^p`
and a curve `y` of class `C^(p + 1)` on `[a, b]` the first statement, at the interior times,
implies the second.

The reason is that both `y (t + h) - y t` and `h • Φ t (y t) h` are polynomials of degree `p` in
`h`, with a remainder that Taylor's theorem bounds by `C h ^ (p + 1)`, with `C` a bound of a
derivative on a compact set. The pointwise estimate forces the two polynomials to be equal at each
interior time `t`, so there the defect is the difference of the remainders. The end point `t = a`
follows by continuity, along steps with the same end `t + h`.

## Main results

* `TauCeti.exists_norm_oneStepDefect_le_of_isBigO`: if the increment function is `C^p` and the
  curve is `C^(p + 1)` on `[a, b]`, a pointwise bound `O(h ^ (p + 1))` of the defect at the
  interior times is uniform on `[a, b]`.
-/

public section

open Set Filter Asymptotics
open scoped Topology Nat

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the increment along the step from `t` is `C^p`, the curve is `C^(p + 1)` on `[t, b]`,
their top derivatives are bounded by `M₂` and `M₁`, and at a time `t < b` the defect is
`O(h ^ (p + 1))` as `h → 0`, `h > 0`, then the defect is at most `(M₁ + M₂) h ^ (p + 1)` for
all steps inside `[t, b]`. -/
private theorem norm_oneStepDefect_le_of_isBigO {p : ℕ} {Φ : ℝ → E → ℝ → E} {y : ℝ → E}
    {t b M₁ M₂ : ℝ} (htb : t < b) (hΦ : ContDiff ℝ p (Φ t (y t)))
    (hy : ContDiffOn ℝ (p + 1 : ℕ) y (Icc t b))
    (hM₁ : ∀ x ∈ Icc t b, ‖iteratedDerivWithin (p + 1) y (Icc t b) x‖ ≤ M₁)
    (hM₂ : ∀ x ∈ Icc 0 (b - t), ‖iteratedDeriv p (Φ t (y t)) x‖ ≤ M₂)
    (hdef : oneStepDefect Φ y t =O[𝓝[>] 0] fun h ↦ h ^ (p + 1)) {h : ℝ} (hh : 0 ≤ h)
    (hb : t + h ≤ b) : ‖oneStepDefect Φ y t h‖ ≤ (M₁ + M₂) * h ^ (p + 1) := by
  set A : ℕ → E := fun m ↦ (m ! : ℝ)⁻¹ • iteratedDerivWithin m y (Icc t b) t
  set B : ℕ → E := fun m ↦ (m ! : ℝ)⁻¹ • iteratedDerivWithin m (Φ t (y t)) (Icc 0 (b - t)) 0
  -- the coefficients of the Taylor polynomial of the defect
  set c : ℕ → E := fun m ↦ m.casesOn (A 0 - y t) fun m ↦ A (m + 1) - B m
  have hrem {h : ℝ} (hh : 0 ≤ h) (hb : t + h ≤ b) :
      ‖oneStepDefect Φ y t h - ∑ m ∈ Finset.range (p + 1), h ^ m • c m‖ ≤
        (M₁ + M₂) * h ^ (p + 1) := by
    have hfac {C : ℝ} (hC : 0 ≤ C) (n : ℕ) : C * h ^ n / n ! ≤ C * h ^ n :=
      div_le_self (by positivity) (mod_cast Nat.one_le_iff_ne_zero.2 n.factorial_ne_zero)
    have h1 := norm_sub_sum_range_iteratedDerivWithin_Icc_le hy (x := t + h)
      ⟨by linarith, hb⟩ hM₁
    have h2 := norm_sub_sum_range_iteratedDerivWithin_Icc_le (a := 0) (x := h)
      (hΦ.contDiffOn (s := Icc 0 (b - t))) ⟨hh, by linarith⟩ fun x hx ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
          hΦ.contDiffAt hx]
        exact hM₂ x hx
    simp only [add_sub_cancel_left] at h1
    simp only [sub_zero] at h2
    replace h1 := h1.trans (hfac ((norm_nonneg _).trans (hM₁ t ⟨le_rfl, htb.le⟩)) _)
    replace h2 := h2.trans (hfac ((norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, by linarith⟩)) _)
    have hsplit : oneStepDefect Φ y t h - ∑ m ∈ Finset.range (p + 1), h ^ m • c m =
        (y (t + h) - ∑ m ∈ Finset.range (p + 1), h ^ m • A m) -
          h • (Φ t (y t) h - ∑ m ∈ Finset.range p, h ^ m • B m) := by
      have hc₀ : c 0 = A 0 - y t := rfl
      have hc₁ (m : ℕ) : c (m + 1) = A (m + 1) - B m := rfl
      simp only [oneStepDefect_def, Finset.sum_range_succ', hc₀, hc₁, pow_zero, one_smul,
        smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, ← pow_succ']
      abel
    rw [hsplit, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
    rw [norm_smul, Real.norm_of_nonneg hh, pow_succ', mul_left_comm]
    exact mul_le_mul_of_nonneg_left h2 hh
  have hc : ∀ m < p + 1, c m = 0 := by
    refine eq_zero_of_isBigO_sum_pow_smul (l := 𝓝[>] (0 : ℝ))
      (nhdsWithin_mono _ fun x hx ↦ ne_of_gt hx) ?_
    have hO : (fun h ↦ oneStepDefect Φ y t h - ∑ m ∈ Finset.range (p + 1), h ^ m • c m)
        =O[𝓝[>] 0] fun h ↦ h ^ (p + 1) := by
      refine .of_bound (M₁ + M₂) ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 htb)] with x hx
      rw [Real.norm_of_nonneg (pow_nonneg hx.1.le _)]
      exact hrem hx.1.le (by linarith [hx.2])
    exact (hdef.sub hO).congr_left fun x ↦ sub_sub_cancel _ _
  have hsum : ∑ m ∈ Finset.range (p + 1), h ^ m • c m = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by rw [hc m (Finset.mem_range.1 hm), smul_zero]
  simpa only [hsum, sub_zero] using hrem hh hb

/-- A bound for the steps from `a + ε` to `a + h`, `0 < ε < h`, extends to the step from `a`. -/
private theorem norm_oneStepDefect_left_le {n : ℕ} {Φ : ℝ → E → ℝ → E} {y : ℝ → E} {a h C : ℝ}
    (hΦ : Continuous fun q : ℝ × E × ℝ ↦ Φ q.1 q.2.1 q.2.2) (hy : ContinuousWithinAt y (Ioi a) a)
    (hh : 0 < h)
    (H : ∀ ε ∈ Ioo 0 h, ‖oneStepDefect Φ y (a + ε) (h - ε)‖ ≤ C * (h - ε) ^ n) :
    ‖oneStepDefect Φ y a h‖ ≤ C * h ^ n := by
  have hε : Tendsto (fun ε : ℝ ↦ a + ε) (𝓝[>] 0) (𝓝[>] a) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const_add a).tendsto' 0 a (add_zero a)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε using lt_add_of_pos_right a hε
  have hhε : Tendsto (fun ε : ℝ ↦ h - ε) (𝓝[>] 0) (𝓝 h) :=
    ((continuous_const.sub continuous_id).tendsto' 0 h (sub_zero h)).mono_left nhdsWithin_le_nhds
  have hyε := hy.tendsto.comp hε
  have hΦε := (hΦ.tendsto (a, y a, h)).comp
    ((hε.mono_right nhdsWithin_le_nhds).prodMk_nhds (hyε.prodMk_nhds hhε))
  rw [oneStepDefect_def]
  refine le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := y (a + h)).sub hyε).sub (hhε.smul hΦε)).norm
    ((hhε.pow n).const_mul C) ?_
  filter_upwards [Ioo_mem_nhdsGT hh] with ε hε
  have := H ε hε
  rwa [oneStepDefect_def, add_add_sub_cancel] at this

/-- **A pointwise defect bound is uniform.** Let `Φ` be an increment function of class `C^p` in
`(t, u, h)` and `y` a curve of class `C^(p + 1)` on `[a, b]`. If at every `t` in `(a, b)` the
defect of `y` is `O(h ^ (p + 1))` as `h → 0`, `h > 0`, then there is a constant `C` such that the
defect is at most `C h ^ (p + 1)` for all steps `h ≥ 0` from `t` to `t + h` inside `[a, b]`. -/
theorem exists_norm_oneStepDefect_le_of_isBigO {p : ℕ} {Φ : ℝ → E → ℝ → E} {y : ℝ → E} {a b : ℝ}
    (hΦ : ContDiff ℝ p fun q : ℝ × E × ℝ ↦ Φ q.1 q.2.1 q.2.2)
    (hy : ContDiffOn ℝ (p + 1) y (Icc a b))
    (hdef : ∀ t ∈ Ioo a b, oneStepDefect Φ y t =O[𝓝[>] 0] fun h ↦ h ^ (p + 1)) :
    ∃ C : ℝ, ∀ t h, a ≤ t → 0 ≤ h → t + h ≤ b →
      ‖oneStepDefect Φ y t h‖ ≤ C * h ^ (p + 1) := by
  rcases le_or_gt b a with hba | hab
  · refine ⟨0, fun t h ht hh hb ↦ ?_⟩
    obtain rfl : h = 0 := by linarith
    simp
  have hy' : ContDiffOn ℝ (p + 1 : ℕ) y (Icc a b) := by exact_mod_cast hy
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hy'.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab))
  have hG : ContDiff ℝ p fun q : (ℝ × E) × ℝ ↦ Φ q.1.1 q.1.2 q.2 :=
    hΦ.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := 0) (b := b - a))
    |>.exists_bound_of_continuousOn (f := fun q ↦ iteratedDeriv p (Φ q.1 (y q.1)) q.2)
      (((hG.continuous_iteratedFDeriv_prod_right p le_rfl).eval_const fun _ ↦ 1).comp_continuousOn
        (f := fun q : ℝ × ℝ ↦ ((q.1, y q.1), q.2)) ((continuousOn_fst.prodMk
          (hy.continuousOn.comp continuousOn_fst fun _ hq ↦ (mem_prod.1 hq).1)).prodMk
            continuousOn_snd))
  have hint {t h : ℝ} (ht : a < t) (hh : 0 ≤ h) (hb : t + h ≤ b) (htb : t < b) :
      ‖oneStepDefect Φ y t h‖ ≤ (M₁ + M₂) * h ^ (p + 1) := by
    have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.le
    refine norm_oneStepDefect_le_of_isBigO htb
      (hG.comp (f := fun x ↦ ((t, y t), x)) (contDiff_const.prodMk contDiff_id))
      (hy'.mono hsub) (fun x hx ↦ ?_)
      (fun x hx ↦ hM₂ (t, x) ⟨⟨ht.le, htb.le⟩, hx.1, by linarith [hx.2]⟩) (hdef t ⟨ht, htb⟩) hh hb
    rw [iteratedDerivWithin, iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc htb)
      (uniqueDiffOn_Icc hab) hy' hx]
    exact hM₁ x (hsub hx)
  refine ⟨M₁ + M₂, fun t h ht hh hb ↦ ?_⟩
  rcases hh.eq_or_lt with rfl | hh
  · simp
  rcases ht.eq_or_lt with rfl | ht
  swap
  · exact hint ht hh.le hb (by linarith)
  have hya : ContinuousWithinAt y (Ioi a) a :=
    (hy.continuousOn a ⟨le_rfl, hab.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hab)
  exact norm_oneStepDefect_left_le hΦ.continuous hya hh fun ε hε ↦
    hint (by linarith [hε.1]) (by linarith [hε.2]) (by linarith) (by linarith [hε.2])

end TauCeti
