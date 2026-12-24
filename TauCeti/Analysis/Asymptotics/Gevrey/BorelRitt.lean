/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Gevrey.Basic
public import TauCeti.Analysis.Asymptotics.Gevrey.Sector
import TauCeti.Analysis.Asymptotics.Expansion.Poincare
import TauCeti.Analysis.Asymptotics.Gevrey.BorelTransform
import TauCeti.Analysis.LaplaceTransform.Truncated
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Polar
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-!
# The Borel–Ritt theorem for Gevrey asymptotics

Let `k > 0`. On a sector `logSector α β ρ` of opening `β - α ≤ π / k` at `x = 0` (in the
coordinate `ζ`, `x = exp ζ`), every Gevrey series `∑ aₙ xⁿ` of order `1 / k` with coefficients in
a complete space is the Gevrey asymptotic series of order `1 / k` of a holomorphic function
(`TauCeti.exists_isGevreyAsymp`).

The function is a truncated Laplace integral of level `k` of the Borel transform. Let `θ` be the
bisecting direction of the sector and `bₙ = aₙ / Γ(1 + n / k)` the Borel transform, so that
`‖bₙ‖ ≤ C Bⁿ`. With `σ = s ^ (1 / k)` and `w = (exp (iθ) / x) ^ k`, the function is
`f(x) = ∫₀^R w exp (-w s) ∑ₙ σⁿ exp (inθ) bₙ ds`, where `R = (2B) ^ (-k)`; it is entire in `w`.
The full integral `∫₀^∞ w exp (-w s) σⁿ ds = Γ(1 + n / k) w ^ (-n / k)` turns the `n`-th Borel
term back into `aₙ xⁿ`, and the remainder after `N` terms is at most
`2C (2B)ᴺ ∫₀^∞ |w| exp (-s re w) σᴺ ds`. Since the opening is at most `π / k`, on a proper
subsector `re w ≥ c |w|` with `c > 0`, so the remainder is `O(Aᴺ Γ(1 + N / k) |x|ᴺ)`.

## Main results

* `TauCeti.exists_isGevreyAsymp`: the Gevrey Borel–Ritt theorem.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II*, Lecture Notes in Math.
  2154, Springer, 2016, Theorem 1.3.1 (ii), pp. 22–25.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped Nat Real Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### The truncated Laplace integral of the Borel series -/

/-- If `‖cₙ‖ ≤ C Bⁿ` and `0 ≤ σ ≤ (2B)⁻¹`, then `‖σⁿ cₙ‖ ≤ C (1 / 2)ⁿ`. -/
private theorem norm_pow_smul_le_half_pow {C B σ : ℝ} {c : ℕ → E}
    (hc : ∀ n, ‖c n‖ ≤ C * B ^ n) (hσ₀ : 0 ≤ σ) (hσ : σ ≤ (2 * B)⁻¹) (n : ℕ) :
    ‖σ ^ n • c n‖ ≤ C * (1 / 2) ^ n := by
  have h2B : 0 ≤ (2 * B)⁻¹ := hσ₀.trans hσ
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hc 0)
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hσ₀ n)]
  calc σ ^ n * ‖c n‖ ≤ (2 * B)⁻¹ ^ n * (C * B ^ n) := by gcongr; exact hc n
    _ = C * ((2 * B)⁻¹ * B) ^ n := by ring
    _ ≤ C * (1 / 2) ^ n := by
        rcases eq_or_ne B 0 with rfl | hB
        · gcongr; norm_num
        · rw [mul_inv, mul_assoc, inv_mul_cancel₀ hB, mul_one, one_div]

/-- If `‖cₙ‖ ≤ C Bⁿ` with `B > 0` and `k > 0`, the Borel series `s ↦ ∑ (s ^ (1 / k))ⁿ cₙ` agrees on
`(0, R]`, `R = (2B) ^ (-k)`, with a continuous function. -/
private theorem exists_continuous_eqOn_tsum [CompleteSpace E] {k C B : ℝ} {c : ℕ → E}
    (hk : 0 < k) (hB : 0 < B) (hc : ∀ n, ‖c n‖ ≤ C * B ^ n) :
    ∃ G : ℝ → E, Continuous G ∧
      EqOn G (fun s ↦ ∑' n, (s ^ k⁻¹) ^ n • c n) (Ioc 0 ((2 * B)⁻¹ ^ k)) := by
  set R := (2 * B)⁻¹ ^ k
  have hRk : R ^ k⁻¹ = (2 * B)⁻¹ := Real.rpow_rpow_inv (by positivity) hk.ne'
  refine ⟨fun s ↦ ∑' n, ((min |s| R) ^ k⁻¹) ^ n • c n, continuous_tsum (fun n ↦ ?_)
    (summable_geometric_two.mul_left C) fun n s ↦ ?_, fun s hs ↦ ?_⟩
  · exact (((Real.continuous_rpow_const (by positivity)).comp
      (continuous_abs.min continuous_const)).pow n).smul continuous_const
  · exact norm_pow_smul_le_half_pow hc (by positivity)
      (hRk ▸ Real.rpow_le_rpow (by positivity) (min_le_right _ _) (by positivity)) n
  · simp only [abs_of_pos hs.1, min_eq_left hs.2]

/-- If `‖cₙ‖ ≤ C Bⁿ` with `B > 0` and `k > 0`, the Borel series `∑ (s ^ (1 / k))ⁿ cₙ`, cut off at
`R = (2B) ^ (-k)`, differs from its partial sum of `N` terms by at most `2C (2B s ^ (1 / k))ᴺ`, for
every `s > 0`. -/
private theorem norm_indicator_tsum_sub_sum_le [CompleteSpace E] {k C B : ℝ} {c : ℕ → E}
    (hk : 0 < k) (hB : 0 < B) (hc : ∀ n, ‖c n‖ ≤ C * B ^ n) {s : ℝ} (hs : 0 < s) (N : ℕ) :
    ‖(Ioc 0 ((2 * B)⁻¹ ^ k)).indicator (fun s ↦ ∑' n, (s ^ k⁻¹) ^ n • c n) s -
      ∑ n ∈ Finset.range N, (s ^ k⁻¹) ^ n • c n‖ ≤ 2 * C * (2 * B * s ^ k⁻¹) ^ N := by
  have h2B : 0 < 2 * B := by positivity
  have hRk : ((2 * B)⁻¹ ^ k) ^ k⁻¹ = (2 * B)⁻¹ := Real.rpow_rpow_inv (by positivity) hk.ne'
  by_cases hsR : s ≤ (2 * B)⁻¹ ^ k
  · rw [indicator_of_mem (show s ∈ Ioc 0 _ from ⟨hs, hsR⟩)]
    have hσ : s ^ k⁻¹ ≤ (2 * B)⁻¹ := hRk ▸ Real.rpow_le_rpow hs.le hsR (by positivity)
    have hσ₀ : 0 < s ^ k⁻¹ := by positivity
    have hcB (n : ℕ) : ‖c n‖ ≤ C * ‖B‖ ^ n := by rw [Real.norm_of_nonneg hB.le]; exact hc n
    have hz : 2 * ‖B‖ ≤ ‖(s ^ k⁻¹)⁻¹‖ := by
      rw [Real.norm_of_nonneg hB.le, Real.norm_of_nonneg (by positivity)]
      exact (le_inv_comm₀ hσ₀ h2B).mp hσ
    have hterm (n : ℕ) : ‖((s ^ k⁻¹)⁻¹ ^ n)⁻¹ • c n‖ ≤ C * (1 / 2) ^ n := by
      rw [inv_pow, inv_inv]
      exact norm_pow_smul_le_half_pow hc hσ₀.le hσ n
    have h := Asymptotics.norm_sub_sum_le_of_hasSum (hB.trans_eq (Real.norm_of_nonneg hB.le).symm)
      hz hcB (Summable.of_norm_bounded (summable_geometric_two.mul_left C) hterm).hasSum N
    simp only [inv_pow, inv_inv, Real.norm_of_nonneg hB.le, norm_pow,
      Real.norm_of_nonneg hσ₀.le] at h
    have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hc 0)
    calc _ ≤ 2 * C * B ^ N * (s ^ k⁻¹) ^ N := h
      _ = 2 * C * (B * s ^ k⁻¹) ^ N := by ring
      _ ≤ 2 * C * (2 * B * s ^ k⁻¹) ^ N := by gcongr; linarith
  · rw [indicator_of_notMem (show s ∉ Ioc 0 _ from fun h ↦ hsR h.2), zero_sub, norm_neg]
    have hσ : (2 * B)⁻¹ ≤ s ^ k⁻¹ :=
      hRk ▸ Real.rpow_le_rpow (by positivity) (not_le.1 hsR).le (by positivity)
    exact norm_sum_pow_smul_le_of_geometric_bound hc
      ((mul_inv_cancel₀ h2B.ne').symm.trans_le (mul_le_mul_of_nonneg_left hσ h2B.le)) N

/-- **The remainder estimate.** Let `‖cₙ‖ ≤ C Bⁿ` with `B > 0`, `k > 0`, `R = (2B) ^ (-k)`, and
`w = exp u` with `|im u| < π / 2`. Then `w ∫₀^R exp (-w s) ∑ₙ (s ^ (1 / k))ⁿ cₙ ds` differs from
`∑_{n < N} Γ(1 + n / k) exp (-u n / k) cₙ` by at most
`2C (2B)ᴺ |w| (1 / re w) ^ (1 + N / k) Γ(1 + N / k)`. -/
private theorem norm_laplace_sub_sum_le [CompleteSpace E] {k C B : ℝ} {c : ℕ → E}
    (hk : 0 < k) (hB : 0 < B) (hc : ∀ n, ‖c n‖ ≤ C * B ^ n) {u : ℂ} (hu : |u.im| < π / 2)
    (N : ℕ) :
    ‖cexp u • (∫ s in (0 : ℝ)..(2 * B)⁻¹ ^ k, cexp (-cexp u * s) • ∑' n, (s ^ k⁻¹) ^ n • c n) -
        ∑ n ∈ Finset.range N, (Real.Gamma (1 + n / k) * cexp (-(u * n / k))) • c n‖ ≤
      2 * C * (2 * B) ^ N * ‖cexp u‖ *
        ((1 / (cexp u).re) ^ (1 + N / k) * Real.Gamma (1 + N / k)) := by
  set R := (2 * B)⁻¹ ^ k
  have hterm := integral_exp_mul_rpow_inv_pow_mul_exp_neg_mul_Ioi hk.le hu
  set w := cexp u
  have hre : 0 < w.re := exp_re_pos hu
  set K : ℝ → ℂ := fun s ↦ w * cexp (-(w * s))
  obtain ⟨G, hG, hGeq⟩ := exists_continuous_eqOn_tsum hk hB hc
  have hF : IntegrableOn (fun s ↦ K s • ∑' n, (s ^ k⁻¹) ^ n • c n) (Ioc 0 R) :=
    (((by fun_prop : Continuous K).smul hG).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).congr_fun (fun s hs ↦ congrArg (K s • ·) (hGeq hs)) measurableSet_Ioc
  have hKσ (n : ℕ) (s : ℝ) : (w * ((((s ^ k⁻¹) ^ n : ℝ) : ℂ) * cexp (-(w * s)))) • c n =
      K s • ((s ^ k⁻¹) ^ n • c n) := by
    rw [← Complex.coe_smul, smul_smul, mul_comm (((s ^ k⁻¹) ^ n : ℝ) : ℂ), ← mul_assoc]
  have hP (n : ℕ) : IntegrableOn (fun s : ℝ ↦ K s • ((s ^ k⁻¹) ^ n • c n)) (Ioi 0) :=
    IntegrableOn.congr_fun (Integrable.smul_const ((integrableOn_rpow_inv_pow_mul_exp_neg_mul_Ioi
      hk.le hre n).const_mul w) (c n)) (fun s _ ↦ hKσ n s) measurableSet_Ioi
  have h₁ : w • (∫ s in (0 : ℝ)..R, cexp (-w * s) • ∑' n, (s ^ k⁻¹) ^ n • c n) =
      ∫ s in Ioi 0, (Ioc 0 R).indicator (fun s ↦ K s • ∑' n, (s ^ k⁻¹) ^ n • c n) s := by
    rw [intervalIntegral.integral_of_le (by positivity), setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 Ioc_subset_Ioi_self, ← integral_smul]
    simp only [K, smul_smul, neg_mul]
  have h₂ : ∑ n ∈ Finset.range N, (Real.Gamma (1 + n / k) * cexp (-(u * n / k))) • c n =
      ∫ s in Ioi 0, ∑ n ∈ Finset.range N, K s • ((s ^ k⁻¹) ^ n • c n) := by
    rw [integral_finsetSum _ fun n _ ↦ hP n]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← hterm n, ← integral_smul_const]
    simp only [hKσ]
  rw [h₁, h₂, ← integral_sub ((hF.integrable_indicator measurableSet_Ioc).integrableOn)
    (integrable_finsetSum _ fun n _ ↦ hP n)]
  refine (norm_integral_le_of_norm_le
    ((Real.integrableOn_rpow_inv_pow_mul_exp_neg_mul_Ioi hk.le hre N).const_mul
      (2 * C * (2 * B) ^ N * ‖w‖))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)).trans_eq
    (by rw [integral_const_mul, Real.integral_rpow_inv_pow_mul_exp_neg_mul_Ioi hk.le hre N])
  have hs₀ : 0 < s := hs
  have hX := norm_indicator_tsum_sub_sum_le hk hB hc hs₀ N
  rw [← Finset.smul_sum, indicator_smul_apply, ← smul_sub, norm_smul, norm_mul,
    Complex.norm_exp_neg_mul_ofReal]
  calc _ ≤ ‖w‖ * Real.exp (-(w.re * s)) * (2 * C * (2 * B * s ^ k⁻¹) ^ N) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The final Gevrey estimate: if `c exp (-k X) ≤ r` with `c, k > 0`, then
`2C (2B)ᴺ exp (-k X) (1 / r) ^ (1 + N / k) Γ(1 + N / k) ≤ 4C c⁻¹ Aᴺ (N!) ^ (1 / k) exp (N X)` with
`A = 2B c ^ (-1 / k) (2 / k) ^ (1 / k)`. -/
private theorem laplace_bound_le {k c C B X r : ℝ} (hk : 0 < k) (hc : 0 < c) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hr : c * Real.exp (-(k * X)) ≤ r) (N : ℕ) :
    2 * C * (2 * B) ^ N * Real.exp (-(k * X)) *
        ((1 / r) ^ (1 + N / k) * Real.Gamma (1 + N / k)) ≤
      4 * C * c⁻¹ * (2 * B * (c⁻¹ ^ k⁻¹ * (2 / k) ^ (1 / k))) ^ N * (N ! : ℝ) ^ (1 / k) *
        Real.exp (N * X) := by
  set q := c * Real.exp (-(k * X))
  have hq : 0 < q := by positivity
  have h₁ : (1 / r) ^ (1 + N / k) ≤ (1 / q) ^ (1 + N / k) :=
    Real.rpow_le_rpow (one_div_pos.2 (hq.trans_le hr)).le (one_div_le_one_div_of_le hq hr)
      (by positivity)
  -- `(1 / q) ^ (1 + N / k) = (1 / q) (c ^ (-1 / k) exp X)ᴺ`.
  have h₂ : (1 / q) ^ (1 + N / k) = 1 / q * (c⁻¹ ^ k⁻¹ * Real.exp X) ^ N := by
    have hq' : 1 / q = c⁻¹ * Real.exp (k * X) := by
      rw [one_div, mul_inv, ← Real.exp_neg, neg_neg]
    -- `(1 / q) ^ (N / k) = ((1 / q) ^ (1 / k)) ^ N`
    have h₃ : (1 / q) ^ ((N : ℝ) / k) = ((1 / q) ^ k⁻¹) ^ N := by
      rw [← Real.rpow_mul_natCast (by positivity), inv_mul_eq_div]
    -- `(1 / q) ^ (1 / k) = c ^ (-1 / k) exp X`
    have h₄ : (1 / q) ^ k⁻¹ = c⁻¹ ^ k⁻¹ * Real.exp X := by
      rw [hq', Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul, mul_comm k X,
        mul_inv_cancel_right₀ hk.ne']
    rw [Real.rpow_add (by positivity), Real.rpow_one, h₃, h₄]
  have hΓ := Real.Gamma_one_add_natCast_div_le hk.le N
  calc 2 * C * (2 * B) ^ N * Real.exp (-(k * X)) *
        ((1 / r) ^ (1 + N / k) * Real.Gamma (1 + N / k))
      ≤ 2 * C * (2 * B) ^ N * Real.exp (-(k * X)) *
          ((1 / q) ^ (1 + N / k) * (2 * ((2 / k) ^ (1 / k)) ^ N * (N ! : ℝ) ^ (1 / k))) := by
        gcongr
    _ = 4 * C * (Real.exp (-(k * X)) / q) *
          (2 * B * (c⁻¹ ^ k⁻¹ * (2 / k) ^ (1 / k))) ^ N * (N ! : ℝ) ^ (1 / k) *
          Real.exp X ^ N := by
        rw [h₂]
        ring
    _ = _ := by
        rw [Real.exp_natCast_mul, div_mul_cancel_right₀ (Real.exp_pos _).ne', one_div]

/-! ### The Borel–Ritt theorem -/

/-- **The Gevrey Borel–Ritt theorem.** On a sector `logSector α β ρ` of opening `β - α ≤ π / k`,
every Gevrey series of order `1 / k` with coefficients in a complete space is the Gevrey
asymptotic series of order `1 / k` of some function holomorphic on the sector (Loday-Richaud,
Theorem 1.3.1 (ii)). For `k ≤ 0` the sector is empty and the statement is vacuous. -/
theorem exists_isGevreyAsymp {k α β ρ : ℝ} [CompleteSpace E] (hopen : β - α ≤ π / k)
    {a : ℕ → E} (ha : IsGevrey (1 / k) a) : ∃ f : ℂ → E, IsGevreyAsymp (1 / k) a f α β ρ := by
  rcases le_or_gt k 0 with hk | hk
  · have hβα := le_of_sub_le_pi_div_of_nonpos hopen hk
    refine ⟨0, isGevreyAsymp_iff.2 ⟨by simp [logSector_eq_empty hβα], fun α' β' _ hα hβ _ _ ↦
      ⟨0, 0, fun N ζ _ hζ ↦ ?_⟩⟩⟩
    exact absurd ((hα.trans_le (hζ.1.trans hζ.2)).trans hβ) hβα.not_gt
  obtain ⟨C, B, hC, hB, hb⟩ :=
    (IsGevrey.borelTransform (s := 0) k (by rwa [zero_add])).exists_nonneg_one_le
  have hB₀ : 0 < B := by linarith
  set θ := (α + β) / 2
  set c : ℕ → E := fun n ↦ cexp (n * θ * I) • borelTransform k a n
  have hc (n : ℕ) : ‖c n‖ ≤ C * B ^ n := by
    have h := hb n
    rw [Real.rpow_zero, mul_one] at h
    rwa [norm_smul, show (n : ℂ) * θ * I = ((n * θ : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_mul]
  set w : ℂ → ℂ := fun ζ ↦ cexp (k * (θ * I - ζ))
  refine ⟨fun ζ ↦ w ζ • ∫ s in (0 : ℝ)..(2 * B)⁻¹ ^ k, cexp (-w ζ * s) •
    ∑' n, (s ^ k⁻¹) ^ n • c n, isGevreyAsymp_iff.2 ⟨?_, fun α' β' ρ' hα hβ _ _ ↦ ?_⟩⟩
  · exact ((by fun_prop : Differentiable ℂ w).smul
      (differentiable_intervalIntegral_cexp_neg_mul_smul.comp (by fun_prop))).differentiableOn
  obtain ⟨cc, hcc, hcos⟩ := exists_pos_le_cos_mul_sub_sector_bisector hopen hα hβ
  refine ⟨4 * C * cc⁻¹, 2 * B * (cc⁻¹ ^ k⁻¹ * (2 / k) ^ (1 / k)), fun N ζ _ hζ ↦ ?_⟩
  obtain ⟨hπ, hcos⟩ := hcos ζ.im hζ
  set u : ℂ := k * (θ * I - ζ)
  have hu_im : u.im = k * (θ - ζ.im) := by simp [u]
  have hu_re : u.re = -(k * ζ.re) := by simp [u]
  have hre : cc * Real.exp (-(k * ζ.re)) ≤ (cexp u).re := by
    rw [exp_re, mul_comm, hu_re]
    gcongr
    rwa [hu_im]
  rw [Finset.sum_congr rfl fun n _ ↦ cexp_natCast_mul_smul_eq_smul_borelTransform hk θ ζ a n]
  refine (norm_laplace_sub_sum_le hk hB₀ hc (hu_im ▸ hπ) N).trans ?_
  rw [Complex.norm_exp, hu_re]
  exact laplace_bound_le hk hcc hC hB₀.le hre N

end TauCeti
