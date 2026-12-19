/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Gevrey.Basic
public import TauCeti.Analysis.Asymptotics.Gevrey.Sector
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Asymptotics.Gevrey.BorelTransform
import TauCeti.Analysis.LaplaceTransform.Truncated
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

/-! ### Geometric bounds on the Borel series -/

omit [NormedSpace ℂ E] in
/-- A bound `‖cₙ‖ ≤ C Bⁿ` forces `C ≥ 0` (take `n = 0`). -/
private theorem nonneg_of_norm_le_mul_pow {C B : ℝ} {c : ℕ → E} (hc : ∀ n, ‖c n‖ ≤ C * B ^ n) :
    0 ≤ C := by
  simpa using (norm_nonneg _).trans (hc 0)

/-- If `‖cₙ‖ ≤ C Bⁿ` with `B ≥ 0`, `σ ≥ 0` and `2Bσ ≤ 1`, the tail of `∑ σⁿ cₙ` after `N` terms
is at most `2C (2Bσ)ᴺ`. -/
private theorem norm_tsum_sub_sum_le {C B σ : ℝ} {c : ℕ → E} [CompleteSpace E] (hB : 0 ≤ B)
    (hc : ∀ n, ‖c n‖ ≤ C * B ^ n) (hσ₀ : 0 ≤ σ) (hσ : 2 * B * σ ≤ 1) (N : ℕ) :
    ‖∑' n, σ ^ n • c n - ∑ n ∈ Finset.range N, σ ^ n • c n‖ ≤ 2 * C * (2 * B * σ) ^ N := by
  have hC := nonneg_of_norm_le_mul_pow hc
  have hx₀ : 0 ≤ B * σ := by positivity
  have hx : B * σ ≤ 1 / 2 := by linarith
  have hterm (n : ℕ) : ‖σ ^ n • c n‖ ≤ C * (B * σ) ^ n := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    calc σ ^ n * ‖c n‖ ≤ σ ^ n * (C * B ^ n) := by gcongr; exact hc n
      _ = C * (B ^ n * σ ^ n) := by ring
  have hsum : Summable fun n ↦ σ ^ n • c n :=
    .of_norm_bounded ((summable_geometric_of_lt_one hx₀ (by linarith)).mul_left C) hterm
  rw [← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
  refine (tsum_of_norm_bounded (hasSum_geometric_two.mul_left (C * (B * σ) ^ N))
    fun n ↦ (hterm _).trans ?_).trans ?_
  · calc C * (B * σ) ^ (n + N) = C * (B * σ) ^ N * (B * σ) ^ n := by ring
      _ ≤ C * (B * σ) ^ N * (1 / 2) ^ n := by gcongr
  · calc C * (B * σ) ^ N * 2 = 2 * C * (B * σ) ^ N := by ring
      _ ≤ 2 * C * (2 * B * σ) ^ N := by gcongr; linarith

/-- If `‖cₙ‖ ≤ C Bⁿ` and `2Bσ ≥ 1`, the partial sum `∑_{n < N} σⁿ cₙ` is at most `2C (2Bσ)ᴺ`. -/
private theorem norm_sum_le_of_le {C B σ : ℝ} {c : ℕ → E} (hc : ∀ n, ‖c n‖ ≤ C * B ^ n)
    (hx : 1 ≤ 2 * B * σ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, σ ^ n • c n‖ ≤ 2 * C * (2 * B * σ) ^ N := by
  have hC := nonneg_of_norm_le_mul_pow hc
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.range N, ‖σ ^ n • c n‖
      ≤ ∑ n ∈ Finset.range N, C * (2 * B * σ) ^ N * (1 / 2) ^ n := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [norm_smul, norm_pow, Real.norm_eq_abs]
        calc |σ| ^ n * ‖c n‖ ≤ |σ| ^ n * (C * |B| ^ n) := by
              gcongr
              exact (hc n).trans
                (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_pow B n).le) hC)
          _ = C * (|2 * B * σ| * (1 / 2)) ^ n := by
              rw [abs_mul, abs_mul, abs_two]; ring
          _ = C * ((2 * B * σ) ^ n * (1 / 2) ^ n) := by
              rw [abs_of_pos (by linarith), mul_pow]
          _ ≤ C * ((2 * B * σ) ^ N * (1 / 2) ^ n) := by
            gcongr
            exact (Finset.mem_range.1 hn).le
          _ = _ := by ring
    _ = C * (2 * B * σ) ^ N * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n := by
        rw [Finset.mul_sum]
    _ ≤ C * (2 * B * σ) ^ N * 2 := by gcongr; exact sum_geometric_two_le N
    _ = 2 * C * (2 * B * σ) ^ N := by ring

/-! ### Laplace integrals of level `k` -/

/-- For `s ≥ 0`, `(s ^ (1 / k)) ^ n = s ^ (1 + n / k - 1)`. -/
private theorem rpow_inv_pow_eq {k s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    (s ^ k⁻¹) ^ n = s ^ (1 + n / k - 1) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
  ring_nf

/-- The real Laplace integrals `∫₀^∞ (s ^ (1 / k))ᴺ exp (-r s) ds` converge for `k ≥ 0` and
`r > 0`. -/
private theorem integrableOn_rpow_inv_pow_mul_exp {k r : ℝ} (hk : 0 ≤ k) (hr : 0 < r) (N : ℕ) :
    IntegrableOn (fun s : ℝ ↦ (s ^ k⁻¹) ^ N * Real.exp (-(r * s))) (Ioi 0) := by
  have hN : -1 < 1 + N / k - 1 := by
    have : 0 ≤ (N : ℝ) / k := by positivity
    linarith
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow hN one_pos hr).congr_fun (fun s hs ↦ ?_)
    measurableSet_Ioi
  dsimp only
  rw [rpow_inv_pow_eq (le_of_lt hs), Real.rpow_one, neg_mul]

/-- `∫₀^∞ (s ^ (1 / k))ᴺ exp (-r s) ds = (1 / r) ^ (1 + N / k) Γ(1 + N / k)` for `k ≥ 0` and
`r > 0`. -/
private theorem integral_rpow_inv_pow_mul_exp {k r : ℝ} (hk : 0 ≤ k) (hr : 0 < r) (N : ℕ) :
    ∫ s in Ioi (0 : ℝ), (s ^ k⁻¹) ^ N * Real.exp (-(r * s)) =
      (1 / r) ^ (1 + N / k) * Real.Gamma (1 + N / k) := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hr]
  exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by rw [rpow_inv_pow_eq (le_of_lt hs)]

/-- For `|im u| < π / 2`, `w = exp u` lies in the right half-plane. -/
private theorem re_cexp_pos {u : ℂ} (hu : |u.im| < π / 2) : 0 < (cexp u).re := by
  rw [exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 hu))

/-- The Laplace integral of level `k` of a monomial: for `|im u| < π / 2` and `w = exp u`,
`∫₀^∞ w exp (-w s) (s ^ (1 / k))ⁿ ds = Γ(1 + n / k) exp (-u n / k)`. -/
private theorem integral_cexp_mul_rpow_pow {k : ℝ} (hk : 0 ≤ k) {u : ℂ} (hu : |u.im| < π / 2)
    (n : ℕ) :
    IntegrableOn (fun s : ℝ ↦ cexp u * cexp (-(cexp u * s)) * (((s ^ k⁻¹) ^ n : ℝ) : ℂ))
        (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), cexp u * cexp (-(cexp u * s)) * (((s ^ k⁻¹) ^ n : ℝ) : ℂ) =
        Real.Gamma (1 + n / k) * cexp (-(u * n / k)) := by
  obtain ⟨hu₁, hu₂⟩ := abs_lt.1 hu
  have hre := re_cexp_pos hu
  have hs : 0 < ((1 : ℂ) + n / k).re := by
    have : 0 ≤ (n : ℝ) / k := by positivity
    simpa [div_re] using by positivity
  have heq : EqOn (fun s : ℝ ↦ cexp u * cexp (-(cexp u * s)) * (((s ^ k⁻¹) ^ n : ℝ) : ℂ))
      (fun s : ℝ ↦ cexp u * ((s : ℂ) ^ ((1 + n / k : ℂ) - 1) * cexp (-(cexp u * s))))
      (Ioi 0) := fun s hs ↦ by
    simp only
    rw [rpow_inv_pow_eq (le_of_lt hs), ofReal_cpow (le_of_lt hs)]
    push_cast
    ring
  refine ⟨IntegrableOn.congr_fun
    (Integrable.const_mul (integrableOn_cpow_mul_exp_neg_mul_Ioi hs hre) _) heq.symm
    measurableSet_Ioi, ?_⟩
  -- `w ^ (-(1 + n / k)) = exp (-u (1 + n / k))`, since `log (exp u) = u` for `|im u| < π / 2`
  have hpow : cexp u ^ (-(1 + n / k : ℂ)) = cexp (-(u * (1 + n / k))) := by
    rw [cpow_def_of_ne_zero (exp_ne_zero u),
      log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    congr 1
    ring
  have hΓ : Gamma (1 + n / k : ℂ) = Real.Gamma (1 + n / k) := by
    rw [← Gamma_ofReal]
    congr 1
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hs hre, hpow, hΓ]
  -- `w Γ(1 + n / k) exp (-u (1 + n / k)) = Γ(1 + n / k) exp (-u n / k)` with `w = exp u`
  rw [mul_left_comm, ← exp_add]
  congr 2
  ring

/-- The norm of the Laplace kernel `w exp (-w s)` for real `s`. -/
private theorem norm_mul_cexp_neg_mul (w : ℂ) (s : ℝ) :
    ‖w * cexp (-(w * s))‖ = ‖w‖ * Real.exp (-(w.re * s)) := by
  simp [Complex.norm_exp]

/-! ### The sector condition -/

/-- For `k ≤ 0`, an opening `β - α ≤ π / k` forces `β ≤ α`: the sector is empty. -/
private theorem le_of_sub_le_pi_div_of_nonpos {k α β : ℝ} (hopen : β - α ≤ π / k) (hk : k ≤ 0) :
    β ≤ α := by
  have : π / k ≤ 0 := div_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hk
  linarith

/-- On a proper subsector `α' ≤ y ≤ β'` of a sector `α < y < β` of opening at most `π / k`, the
angle `k (θ - y)` to the bisector `θ` stays in `(-π / 2, π / 2)` and its cosine is bounded below
by a positive constant. -/
private theorem exists_cos_ge {k α β α' β' : ℝ} (hopen : β - α ≤ π / k) (hα : α < α')
    (hβ : β' < β) :
    ∃ c > 0, ∀ y ∈ Icc α' β',
      |k * ((α + β) / 2 - y)| < π / 2 ∧ c ≤ Real.cos (k * ((α + β) / 2 - y)) := by
  rcases le_or_gt k 0 with hk | hk
  · -- For `k ≤ 0` the opening is `β - α ≤ π / k ≤ 0`, so `Icc α' β'` is empty.
    exact ⟨1, one_pos, fun y hy ↦ absurd ((hα.trans_le (hy.1.trans hy.2)).trans hβ)
      (le_of_sub_le_pi_div_of_nonpos hopen hk).not_gt⟩
  set δ := min (α' - α) (β - β')
  set η := min (k * δ) (π / 2)
  have hδ : 0 < δ := lt_min (sub_pos.2 hα) (sub_pos.2 hβ)
  have hη : 0 < η := lt_min (mul_pos hk hδ) (by positivity)
  have hηπ : η ≤ π / 2 := min_le_right _ _
  have hπ : (β - α) * k ≤ π := (le_div_iff₀ hk).1 hopen
  refine ⟨Real.sin η, Real.sin_pos_of_pos_of_lt_pi hη (by linarith [Real.pi_pos]),
    fun y hy ↦ ?_⟩
  have hδ₁ : δ ≤ α' - α := min_le_left _ _
  have hδ₂ : δ ≤ β - β' := min_le_right _ _
  have habs : |k * ((α + β) / 2 - y)| ≤ π / 2 - η := by
    rw [abs_mul, abs_of_pos hk]
    calc k * |(α + β) / 2 - y| ≤ k * ((β - α) / 2 - δ) := by
          gcongr
          exact abs_le.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩
      _ = (β - α) * k / 2 - k * δ := by ring
      _ ≤ π / 2 - η := by linarith [min_le_left (k * δ) (π / 2)]
  refine ⟨by linarith, ?_⟩
  rw [← Real.cos_abs, ← Real.cos_pi_div_two_sub]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs

/-! ### The truncated Laplace integral of the Borel series -/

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
  · have h₁ : (min |s| R) ^ k⁻¹ ≤ (2 * B)⁻¹ :=
      hRk ▸ Real.rpow_le_rpow (by positivity) (min_le_right _ _) (by positivity)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((min |s| R) ^ k⁻¹) ^ n * ‖c n‖ ≤ (2 * B)⁻¹ ^ n * (C * B ^ n) := by
          gcongr
          exact hc n
      _ = C * ((2 * B)⁻¹ * B) ^ n := by ring
      _ = C * (1 / 2) ^ n := by
          congr 2
          field_simp
  · simp only [abs_of_pos hs.1, min_eq_left hs.2]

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
  have hRk : R ^ k⁻¹ = (2 * B)⁻¹ := Real.rpow_rpow_inv (by positivity) hk.ne'
  have hterm := integral_cexp_mul_rpow_pow hk.le hu
  set w := cexp u
  have hre : 0 < w.re := re_cexp_pos hu
  set K : ℝ → ℂ := fun s ↦ w * cexp (-(w * s))
  obtain ⟨G, hG, hGeq⟩ := exists_continuous_eqOn_tsum hk hB hc
  have hF : IntegrableOn (fun s ↦ K s • ∑' n, (s ^ k⁻¹) ^ n • c n) (Ioc 0 R) :=
    (((by fun_prop : Continuous K).smul hG).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).congr_fun (fun s hs ↦ congrArg (K s • ·) (hGeq hs)) measurableSet_Ioc
  have hP (n : ℕ) : IntegrableOn (fun s : ℝ ↦ K s • ((s ^ k⁻¹) ^ n • c n)) (Ioi 0) :=
    IntegrableOn.congr_fun (Integrable.smul_const (hterm n).1 (c n))
      (fun s _ ↦ by simp only [K, ← Complex.coe_smul, smul_smul]) measurableSet_Ioi
  have h₁ : w • (∫ s in (0 : ℝ)..R, cexp (-w * s) • ∑' n, (s ^ k⁻¹) ^ n • c n) =
      ∫ s in Ioi 0, (Ioc 0 R).indicator (fun s ↦ K s • ∑' n, (s ^ k⁻¹) ^ n • c n) s := by
    rw [intervalIntegral.integral_of_le (by positivity), setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 Ioc_subset_Ioi_self, ← integral_smul]
    simp only [K, smul_smul, neg_mul]
  have h₂ : ∑ n ∈ Finset.range N, (Real.Gamma (1 + n / k) * cexp (-(u * n / k))) • c n =
      ∫ s in Ioi 0, ∑ n ∈ Finset.range N, K s • ((s ^ k⁻¹) ^ n • c n) := by
    rw [integral_finsetSum _ fun n _ ↦ hP n]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← (hterm n).2, ← integral_smul_const]
    simp only [K, ← Complex.coe_smul, smul_smul]
  rw [h₁, h₂, ← integral_sub ((hF.integrable_indicator measurableSet_Ioc).integrableOn)
    (integrable_finsetSum _ fun n _ ↦ hP n)]
  refine (norm_integral_le_of_norm_le ((integrableOn_rpow_inv_pow_mul_exp hk.le hre N).const_mul
    (2 * C * (2 * B) ^ N * ‖w‖))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)).trans_eq
    (by rw [integral_const_mul, integral_rpow_inv_pow_mul_exp hk.le hre N])
  have hs₀ : 0 < s := hs
  have h2B : 0 < 2 * B := by positivity
  -- the Borel series cut off at `R`, minus its partial sum, is at most `2C (2B s ^ (1 / k))ᴺ`
  have hX : ‖(Ioc 0 R).indicator (fun s ↦ ∑' n, (s ^ k⁻¹) ^ n • c n) s -
      ∑ n ∈ Finset.range N, (s ^ k⁻¹) ^ n • c n‖ ≤ 2 * C * (2 * B * s ^ k⁻¹) ^ N := by
    by_cases hsR : s ≤ R
    · rw [indicator_of_mem (show s ∈ Ioc 0 R from ⟨hs₀, hsR⟩)]
      have hσ : s ^ k⁻¹ ≤ (2 * B)⁻¹ := hRk ▸ Real.rpow_le_rpow hs₀.le hsR (by positivity)
      exact norm_tsum_sub_sum_le hB.le hc (by positivity)
        ((mul_le_mul_of_nonneg_left hσ (by positivity)).trans_eq (mul_inv_cancel₀ h2B.ne')) N
    · rw [indicator_of_notMem (show s ∉ Ioc 0 R from fun h ↦ hsR h.2), zero_sub, norm_neg]
      have hσ : (2 * B)⁻¹ ≤ s ^ k⁻¹ :=
        hRk ▸ Real.rpow_le_rpow (by positivity) (not_le.1 hsR).le (by positivity)
      exact norm_sum_le_of_le hc
        ((mul_inv_cancel₀ h2B.ne').symm.trans_le (mul_le_mul_of_nonneg_left hσ h2B.le)) N
  rw [← Finset.smul_sum, indicator_smul_apply, ← smul_sub, norm_smul, norm_mul_cexp_neg_mul]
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
      rw [rpow_inv_pow_eq (by positivity)]
      congr 1
      ring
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

/-- The `n`-th Borel term of the truncated Laplace integral: with `u = k (iθ - ζ)`, the term
`Γ(1 + n / k) exp (-u n / k) exp (inθ) bₙ` equals `exp (n ζ) aₙ`, `bₙ = aₙ / Γ(1 + n / k)`. -/
private theorem cexp_natCast_mul_smul_eq {k : ℝ} (hk : 0 < k) (θ : ℝ) (ζ : ℂ) (a : ℕ → E)
    (n : ℕ) :
    cexp (n * ζ) • a n = (Real.Gamma (1 + n / k) * cexp (-(k * (θ * I - ζ) * n / k))) •
      cexp (n * θ * I) • borelTransform k a n := by
  have hΓ : (Real.Gamma (1 + n / k) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
  rw [borelTransform_apply, ← Complex.coe_smul, smul_smul, smul_smul]
  congr 1
  calc cexp (n * ζ) = (Real.Gamma (1 + n / k) * (Real.Gamma (1 + n / k) : ℂ)⁻¹) *
        cexp (-(k * (θ * I - ζ) * n / k) + n * θ * I) := by
        rw [mul_inv_cancel₀ hΓ, one_mul]
        congr 1
        field_simp
        ring
    _ = _ := by rw [exp_add, ofReal_inv]; ring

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
  obtain ⟨cc, hcc, hcos⟩ := exists_cos_ge hopen hα hβ
  refine ⟨4 * C * cc⁻¹, 2 * B * (cc⁻¹ ^ k⁻¹ * (2 / k) ^ (1 / k)), fun N ζ _ hζ ↦ ?_⟩
  obtain ⟨hπ, hcos⟩ := hcos ζ.im hζ
  set u : ℂ := k * (θ * I - ζ)
  have hu_im : u.im = k * (θ - ζ.im) := by simp [u]
  have hu_re : u.re = -(k * ζ.re) := by simp [u]
  have hre : cc * Real.exp (-(k * ζ.re)) ≤ (cexp u).re := by
    rw [exp_re, mul_comm, hu_re]
    gcongr
    rwa [hu_im]
  rw [Finset.sum_congr rfl fun n _ ↦ cexp_natCast_mul_smul_eq hk θ ζ a n]
  refine (norm_laplace_sub_sum_le hk hB₀ hc (hu_im ▸ hπ) N).trans ?_
  rw [Complex.norm_exp, hu_re]
  exact laplace_bound_le hk hcc hC hB₀.le hre N

end TauCeti
