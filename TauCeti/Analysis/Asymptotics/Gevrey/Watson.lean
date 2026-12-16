/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Gevrey.Sector
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.PhragmenLindelof.Basic

/-!
# Watson's lemma and the uniqueness of Gevrey asymptotic functions on wide sectors

Let `k > 0`. A function holomorphic on a sector of opening exactly `π / k` at `x = 0` that satisfies
a bound `‖f x‖ ≤ K exp (-A / |x| ^ k)` with `A > 0` on the whole sector vanishes
(`TauCeti.watson_lemma`). Consequently, on a sector of opening larger than `π / k` at most one
function is Gevrey asymptotic of order `1 / k` to a given series
(`TauCeti.isGevreyAsymp_unique`): a Gevrey series of order `1 / k` determines its sum on such a
sector. Sectors are the half-strips `TauCeti.logSector` in the coordinate `ζ`, `x = exp ζ`.

The variable `W = x ^ (-k)`, rotated so that the sector is symmetric about the positive real axis,
maps the sector of opening `π / k` to the part `‖W‖ > ρ ^ (-k)` of the right half-plane and the
bound to `K exp (-A ‖W‖)`. A holomorphic function with this bound on a half-plane vanishes there
(`TauCeti.PhragmenLindelof.eqOn_zero_of_norm_le_mul_exp_neg_mul_norm`), and the identity theorem
gives the whole sector. For uniqueness, the difference of two functions with the same expansion is
exponentially flat of order `k` (`TauCeti.isGevreyAsymp_zero_iff`), so Watson's lemma applies on a
proper subsector of opening `π / k`.

Neither statement needs `k > 0` as a hypothesis. For `k ≤ 0` the sector of Watson's lemma is empty
(in Lean `π / 0 = 0`), and a function Gevrey asymptotic of order `1 / k ≤ 0` to the zero series
vanishes near `x = 0` in any sector.

## Main results

* `TauCeti.watson_lemma`: Watson's lemma on a sector of opening `π / k`.
* `TauCeti.isGevreyAsymp_unique`: uniqueness of the Gevrey asymptotic function on a sector of
  opening larger than `π / k`.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II*, Lecture Notes in
  Mathematics 2154, Springer, 2016, Theorem 5.1.3 and Corollary 5.1.4, p. 136.
-/

public section

open Set Complex Filter
open scoped Nat Real Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Watson's lemma.** A function holomorphic on a sector of opening exactly `π / k` with
`‖f x‖ ≤ K exp (-A / |x| ^ k)`, `A > 0`, on the whole sector vanishes there (Loday-Richaud,
Theorem 5.1.3). For `k ≤ 0` the sector is empty. -/
theorem watson_lemma {k θ ρ K A : ℝ} (hA : 0 < A) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (logSector θ (θ + π / k) ρ))
    (hb : ∀ ζ ∈ logSector θ (θ + π / k) ρ,
      ‖f ζ‖ ≤ K * Real.exp (-A * Real.exp (-k * ζ.re))) :
    EqOn f 0 (logSector θ (θ + π / k) ρ) := by
  rcases le_or_gt k 0 with hk | hk
  · rw [logSector_eq_empty (by linarith [div_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hk])]
    exact eqOn_empty _ _
  -- The bisecting ray, the radius in the variable `W`, and the inverse of `ζ ↦ W`.
  set c : ℝ := θ + π / k / 2 with hc_def
  set R : ℝ := Real.exp (-k * Real.log ρ)
  set Φ : ℂ → ℂ := fun W ↦ -(log W / k) + c * I with hΦ_def
  have hre (W : ℂ) : (Φ W).re = -(Real.log ‖W‖ / k) := by simp [hΦ_def, div_ofReal_re, log_re]
  have him (W : ℂ) : (Φ W).im = c - arg W / k := by
    simp [hΦ_def, div_ofReal_im, log_im]
    ring
  have hpos (W : ℂ) (hW : R < W.re) : 0 < W.re := (Real.exp_pos _).trans hW
  have hnorm (W : ℂ) (hW : R < W.re) : 0 < ‖W‖ := (hpos W hW).trans_le (re_le_norm W)
  have hmaps (W : ℂ) (hW : R < W.re) : Φ W ∈ logSector θ (θ + π / k) ρ := by
    have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl (hpos W hW)))
    have hhalf : π / 2 / k = π / k / 2 := by ring
    rw [mem_logSector, hre, him]
    refine ⟨?_, ?_, ?_⟩
    · have := (Real.lt_log_iff_exp_lt (hnorm W hW)).2 (hW.trans_le (re_le_norm W))
      rw [neg_lt, lt_div_iff₀ hk]
      linarith
    · have := div_lt_div_of_pos_right harg.2 hk
      linarith
    · have := div_lt_div_of_pos_right harg.1 hk
      rw [neg_div] at this
      linarith
  have hzero := PhragmenLindelof.eqOn_zero_of_norm_le_mul_exp_neg_mul_norm (f := f ∘ Φ) (a := R)
    (K := K) hA
    (hf.comp (((differentiableOn_id.clog fun W hW ↦
      mem_slitPlane_iff.2 (.inl (hpos W hW))).div_const _).neg.add_const _) hmaps)
    fun W hW ↦ by
      have hexp : Real.exp (-k * (Φ W).re) = ‖W‖ := by
        rw [hre, neg_mul_neg, mul_div_cancel₀ _ hk.ne', Real.exp_log (hnorm W hW)]
      simpa only [Function.comp_apply, hexp] using hb _ (hmaps W hW)
  -- On the bisecting ray `W` is real, so `f` vanishes on the whole ray.
  refine hf.eqOn_zero_logSector (c := c) (T := Real.log ρ) ?_ fun t ht ↦ ?_
  · have : 0 < π / k := by positivity
    constructor <;> linarith
  · have hW : R < ((Real.exp (-k * t) : ℝ) : ℂ).re := by
      rw [ofReal_re]
      exact Real.exp_lt_exp.2 (mul_lt_mul_of_neg_left ht (neg_neg_of_pos hk))
    have hΦ : Φ (Real.exp (-k * t) : ℝ) = t + c * I := by
      have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
      simp only [hΦ_def]
      rw [← ofReal_log (Real.exp_pos _).le, Real.log_exp]
      push_cast
      field_simp
    simpa only [Function.comp_apply, hΦ, Pi.zero_apply] using hzero hW

/-- A function Gevrey asymptotic of order `s ≤ 0` to the zero series vanishes near `x = 0` on every
ray of the sector: the bounds `C A^N (N!)^s |x|^N` tend to `0` as `N → ∞` for `|x| < 1 / A`. -/
private theorem IsGevreyAsymp.exists_forall_lt_eq_zero {s α β ρ c : ℝ} (hs : s ≤ 0) {f : ℂ → E}
    (hρ : 0 < ρ) (hc : c ∈ Ioo α β) (h : IsGevreyAsymp s 0 f α β ρ) :
    ∃ T : ℝ, ∀ t : ℝ, t < T → f (t + c * I) = 0 := by
  obtain ⟨C, A, hCA⟩ := h.exists_bound hc.1 hc.2 (half_pos hρ) (half_lt_self hρ)
  refine ⟨min (Real.log (ρ / 2)) (-Real.log (|A| + 1)), fun t ht ↦ ?_⟩
  set q := |A| * Real.exp t
  have hq : q < 1 := by
    have hA : 0 < |A| + 1 := by positivity
    have hexp : Real.exp t < (|A| + 1)⁻¹ := by
      rw [← Real.exp_log hA, ← Real.exp_neg]
      exact Real.exp_lt_exp.2 (ht.trans_le (min_le_right _ _))
    calc q ≤ (|A| + 1) * Real.exp t :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos t).le
      _ < (|A| + 1) * (|A| + 1)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hA.ne'
  have hlim : Tendsto (fun N : ℕ ↦ |C| * q ^ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul |C|
  refine norm_le_zero_iff.1 (ge_of_tendsto' hlim fun N ↦ ?_)
  have hN := hCA N (t + c * I) (by simpa using (ht.trans_le (min_le_left _ _)).le) (by simp)
  simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, sub_zero] at hN
  have hfact : (N ! : ℝ) ^ s ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 N.factorial_pos) hs
  calc ‖f (t + c * I)‖ ≤ C * A ^ N * (N ! : ℝ) ^ s * Real.exp (N * t) := by simpa using hN
    _ ≤ |C * A ^ N * (N ! : ℝ) ^ s * Real.exp (N * t)| := le_abs_self _
    _ = |C| * |A| ^ N * (N ! : ℝ) ^ s * Real.exp t ^ N := by
        rw [Real.exp_natCast_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, Real.abs_exp,
          abs_of_nonneg (by positivity : 0 ≤ (N ! : ℝ) ^ s)]
    _ ≤ |C| * |A| ^ N * 1 * Real.exp t ^ N := by gcongr
    _ = |C| * q ^ N := by rw [mul_one, mul_assoc, ← mul_pow]

/-- **Watson uniqueness.** On a sector of opening larger than `π / k` a series has at most one
Gevrey asymptotic function of order `1 / k` (Loday-Richaud, Corollary 5.1.4). The statement also
holds for `k ≤ 0`, where `1 / k ≤ 0`. -/
theorem isGevreyAsymp_unique {k α β ρ : ℝ} (hopen : π / k < β - α) (hρ : 0 < ρ) {a : ℕ → E}
    {f g : ℂ → E} (hf : IsGevreyAsymp (1 / k) a f α β ρ) (hg : IsGevreyAsymp (1 / k) a g α β ρ) :
    EqOn f g (logSector α β ρ) := by
  have hfg : IsGevreyAsymp (1 / k) 0 (f - g) α β ρ := sub_self a ▸ hf.sub hg
  suffices h : EqOn (f - g) 0 (logSector α β ρ) from fun ζ hζ ↦ sub_eq_zero.1 (h hζ)
  rcases le_or_gt β α with hαβ | hαβ
  · rw [logSector_eq_empty hαβ]
    exact eqOn_empty _ _
  rcases le_or_gt k 0 with hk | hk
  · have hc : (α + β) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
    obtain ⟨T, hT⟩ := hfg.exists_forall_lt_eq_zero (one_div_nonpos.2 hk) hρ hc
    exact hfg.differentiableOn.eqOn_zero_logSector hc hT
  -- Apply Watson's lemma on a proper subsector `θ < arg x < θ + π / k`, `|x| < ρ / 2`.
  obtain ⟨θ, hαθ, hθβ⟩ := exists_between (show α < β - π / k by linarith)
  have hπk : 0 < π / k := by positivity
  have hβ : θ + π / k < β := by linarith
  obtain ⟨-, hflat⟩ := (isGevreyAsymp_zero_iff (one_div_pos.2 hk)).1 hfg
  rw [one_div_one_div] at hflat
  obtain ⟨K, A, hA, hKA⟩ :=
    isExpFlat_iff.1 hflat θ (θ + π / k) (ρ / 2) hαθ hβ (half_pos hρ) (half_lt_self hρ)
  have hlog : Real.log (ρ / 2) < Real.log ρ := Real.log_lt_log (half_pos hρ) (half_lt_self hρ)
  have hsub : logSector θ (θ + π / k) (ρ / 2) ⊆ logSector α β ρ := fun ζ hζ ↦ by
    rw [mem_logSector] at hζ ⊢
    exact ⟨hζ.1.trans hlog, hαθ.trans hζ.2.1, hζ.2.2.trans hβ⟩
  have hzero := watson_lemma hA (hfg.differentiableOn.mono hsub) fun ζ hζ ↦
    hKA ζ (mem_logSector.1 hζ).1.le (Ioo_subset_Icc_self (mem_logSector.1 hζ).2)
  refine hfg.differentiableOn.eqOn_zero_logSector (c := θ + π / k / 2) (T := Real.log (ρ / 2))
    ⟨by linarith, by linarith⟩ fun t ht ↦ hzero ?_
  rw [mem_logSector]
  refine ⟨by simpa using ht, ?_, ?_⟩ <;> simp <;> linarith

end TauCeti
