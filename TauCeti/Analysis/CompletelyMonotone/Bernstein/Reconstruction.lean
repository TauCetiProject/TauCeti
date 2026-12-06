/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Bernstein.KernelApproximation
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Measures
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.CompletelyMonotone.Closure

/-!
# Reconstruction from the Chafaï measures

Integration by parts against the alternating derivatives of a completely monotone function
expresses `f x - L` as the Bernstein kernel integral against each rescaled measure of
order at least two. Here `L` is the limit of `f` at infinity. The proof uses integrability
of the Chafaï densities to show that the boundary terms vanish.

## Main result

* `TauCeti.chafaiRescaled_integral_bernsteinKernel_eq_sub_tendsto_atTop`: Chafaï
  reconstruction identity `f x - L = ∫ bernsteinKernel ∂chafaiRescaled`.

## References

* D. Chafaï, *Aspects of the Bernstein theorem* (2013).
* R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions* (de Gruyter, 2nd ed. 2012), Ch. 1.
-/

public section

open MeasureTheory Set intervalIntegral Filter
open scoped ContDiff NNReal Topology

namespace TauCeti

/-- On nonnegative source points, pulling the Bernstein kernel back along the Chafaï rescaling
gives the classical finite-order kernel `(max (1 - x / t) 0) ^ (n - 1)`. -/
lemma bernsteinKernel_chafaiRescaling_of_nonneg {n : ℕ} (hn : 2 ≤ n) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bernsteinKernel n x (chafaiRescaling n t : ℝ) = (max (1 - x / t) 0) ^ (n - 1) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [bernsteinKernel_of_two_le hn, chafaiRescaling_coe_of_nonneg (by omega : 1 ≤ n) le_rfl]
  rw [bernsteinKernel_of_two_le hn]
  rw [chafaiRescaling_coe_of_nonneg (by omega : 1 ≤ n) ht.le]
  congr 2
  have hcast : ((n : ℝ) - 1) = (↑(n - 1) : ℝ) := by
    norm_num [Nat.cast_sub (by omega : 1 ≤ n)]
  have hn1 : (↑(n - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : n - 1 ≠ 0)
  rw [hcast]
  field_simp [hn1, ht.ne']

/-- Characteristic pairing of the rescaled Chafaï measure with the Bernstein kernel: integrating
`p ↦ φ_n(x,p)` against `chafaiRescaled f n` is the same as integrating its Chafaï-rescaling
pullback against the original Chafaï measure. -/
@[simp]
lemma chafaiRescaled_integral_bernsteinKernel (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    ∫ p, bernsteinKernel n x (p : ℝ) ∂(chafaiRescaled f n) =
      ∫ t, bernsteinKernel n x (chafaiRescaling n t : ℝ) ∂(chafaiMeasure f n) := by
  exact chafaiRescaled_integral f n
    (((continuous_bernsteinKernel n x).comp continuous_subtypeVal).measurable.aestronglyMeasurable)

/-- Bounded-continuous characteristic pairing of the rescaled Chafaï measure with the Bernstein
kernel. This lets weak-convergence consumers use the bundled test function while the right-hand
side is the concrete pullback along the Chafaï rescaling. -/
lemma chafaiRescaled_integral_bernsteinKernelBoundedContinuous
    (f : ℝ → ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ p, bernsteinKernelBoundedContinuous n hx p ∂(chafaiRescaled f n) =
      ∫ t, bernsteinKernel n x (chafaiRescaling n t : ℝ) ∂(chafaiMeasure f n) := by
  simpa only [bernsteinKernelBoundedContinuous_apply] using
    chafaiRescaled_integral_bernsteinKernel f n x

private lemma chafai_kernel_density_eq (f : ℝ → ℝ) (n : ℕ) (hn : 2 ≤ n) (x : ℝ) (hx : 0 ≤ x) :
    ∫ t in Ioi 0, bernsteinKernel n x (((n : ℝ) - 1) / t) *
      chafaiDensity f n t =
    ∫ t in Ioi x, (-1 : ℝ) ^ n / ↑(n - 1).factorial *
      (t - x) ^ (n - 1) * iteratedDerivWithin n f (Ici 0) t := by
  have hn0 : n ≠ 0 := by omega
  have hsubset : Ioi x ⊆ Ioi 0 := Ioi_subset_Ioi hx
  have hvanish : ∀ t ∈ Ioi 0 \ Ioi x,
      bernsteinKernel n x (((n : ℝ) - 1) / t) * chafaiDensity f n t = 0 := by
    intro t ht
    simp only [Set.mem_sdiff, mem_Ioi, not_lt] at ht
    rw [← chafaiRescaling_coe_of_nonneg (by omega : 1 ≤ n) ht.1.le,
      bernsteinKernel_chafaiRescaling_of_nonneg hn x ht.1.le,
      max_eq_right (by rw [sub_nonpos, le_div_iff₀ ht.1]; linarith)]
    rw [zero_pow (by omega : n - 1 ≠ 0), zero_mul]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsubset hvanish]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [mem_Ioi] at ht
  have ht_pos : 0 < t := lt_of_le_of_lt hx ht
  dsimp only
  rw [← chafaiRescaling_coe_of_nonneg (by omega : 1 ≤ n) ht_pos.le,
    bernsteinKernel_chafaiRescaling_of_nonneg hn x ht_pos.le,
    max_eq_left (by rw [sub_nonneg, div_le_one₀ ht_pos]; linarith)]
  rw [chafaiDensity_of_ne_zero hn0]
  have key : (1 - x / t) ^ (n - 1) * t ^ (n - 1) = (t - x) ^ (n - 1) := by
    rw [← mul_pow]
    congr 1
    field_simp [ne_of_gt ht_pos]
  calc
    (1 - x / t) ^ (n - 1) *
        (((-1 : ℝ) ^ n / ↑(n - 1).factorial * t ^ (n - 1)) *
          iteratedDerivWithin n f (Ici 0) t)
        = (-1 : ℝ) ^ n / ↑(n - 1).factorial *
          ((1 - x / t) ^ (n - 1) * t ^ (n - 1)) *
          iteratedDerivWithin n f (Ici 0) t := by ring
    _ = _ := by rw [key]

/-- For `k ≠ 0`, dividing by `k!` and multiplying by `k` is dividing by `(k - 1)!`. This is the
coefficient bookkeeping produced by differentiating the order-`k` kernel. -/
private lemma div_factorial_mul_natCast {k : ℕ} (hk : k ≠ 0) (c z : ℝ) :
    c / ↑k.factorial * ((k : ℝ) * z) = c / ↑(k - 1).factorial * z := by
  have hfact : k.factorial = k * (k - 1).factorial := (Nat.mul_factorial_pred hk).symm
  rw [hfact]
  push_cast
  field_simp

private lemma ibp_finite_interval (f : ℝ → ℝ) (hcm : IsCompletelyMonotone f)
    (k : ℕ) (hk : k ≠ 0) (x T : ℝ) (hx : 0 ≤ x) (hT : 0 ≤ T) :
    ∫ t in x..T, (-1 : ℝ) ^ (k + 1) / ↑k.factorial * (t - x) ^ k *
      iteratedDerivWithin (k + 1) f (Ici 0) t =
    (-1 : ℝ) ^ (k + 1) / ↑k.factorial * (T - x) ^ k *
      iteratedDerivWithin k f (Ici 0) T -
    ∫ t in x..T, (-1 : ℝ) ^ (k + 1) / ↑(k - 1).factorial * (t - x) ^ (k - 1) *
      iteratedDerivWithin k f (Ici 0) t := by
  set c := (-1 : ℝ) ^ (k + 1) / ↑k.factorial
  set g := iteratedDerivWithin k f (Ici 0)
  set g' := iteratedDerivWithin (k + 1) f (Ici 0)
  set u := fun t : ℝ => c * (t - x) ^ k
  set u' := fun t : ℝ => c * (↑k * (t - x) ^ (k - 1))
  have hu'_eq : ∀ t, u' t =
      (-1 : ℝ) ^ (k + 1) / ↑(k - 1).factorial * (t - x) ^ (k - 1) := fun t => by
    simp only [u', c]
    exact div_factorial_mul_natCast hk _ _
  have hu_cont : ContinuousOn u (uIcc x T) :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow _)
  have hg_cont : ContinuousOn g (uIcc x T) :=
    hcm.continuousOn_iteratedDerivWithin_uIcc k hx hT
  have hu_deriv : ∀ t ∈ Ioo (min x T) (max x T),
      HasDerivWithinAt u (u' t) (Ioi t) t := by
    intro t _ht
    apply HasDerivAt.hasDerivWithinAt
    simpa [u, u', mul_assoc] using
      (((hasDerivAt_pow k (t - x)).comp t
        ((hasDerivAt_id t).sub_const x)).const_mul c)
  have hg_deriv : ∀ t ∈ Ioo (min x T) (max x T),
      HasDerivWithinAt g (g' t) (Ioi t) t := by
    intro t ht
    exact (hcm.hasDerivAt_iteratedDerivWithin_succ k
      (lt_of_le_of_lt (le_min hx hT) ht.1)).hasDerivWithinAt
  have hu'_int : IntervalIntegrable u' volume x T :=
    (continuousOn_const.mul (continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).pow _))).intervalIntegrable
  have hg'_int : IntervalIntegrable g' volume x T :=
    (hcm.continuousOn_iteratedDerivWithin_uIcc (k + 1) hx hT).intervalIntegrable
  have hibp := integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    hu_cont hg_cont hu_deriv hg_deriv hu'_int hg'_int
  have hu0 : u x = 0 := by simp [u, sub_self, zero_pow hk]
  rw [hu0, zero_mul, sub_zero] at hibp
  have _ : ∫ t in x..T, (-1 : ℝ) ^ (k + 1) / ↑k.factorial * (t - x) ^ k *
        iteratedDerivWithin (k + 1) f (Ici 0) t =
      ∫ t in x..T, u t * g' t :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun t _ => by ring)
  have h2 : ∫ t in x..T, u' t * g t =
      ∫ t in x..T, (-1 : ℝ) ^ (k + 1) / ↑(k - 1).factorial * (t - x) ^ (k - 1) *
        iteratedDerivWithin k f (Ici 0) t :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun t _ => by rw [hu'_eq])
  linarith

/-- Pointwise lower bound for the density on `Icc (T/2) T`: at each such point `t`,
`chafaiDensity f k` is at least the constant `(1/(k-1)!)·(T/2)^(k-1)·h T`. -/
private lemma chafaiDensity_ge_const_on_Icc (f : ℝ → ℝ) (k : ℕ) (h : ℝ → ℝ)
    (T : ℝ) (hhT_nonneg : 0 ≤ h T) {t : ℝ} (ht : t ∈ Icc (T / 2) T) (hT_le_ht : h T ≤ h t)
    (h_density_eq_t :
      chafaiDensity f k t = (1 / ↑((k - 1).factorial)) * t ^ (k - 1) * h t) :
    (1 / ↑((k - 1).factorial)) * (T / 2) ^ (k - 1) * h T ≤ chafaiDensity f k t := by
  -- `0 ≤ T/2` follows from the membership hypothesis `T/2 ≤ t ≤ T`.
  have hT_nonneg : 0 ≤ T := by have := ht.1.trans ht.2; linarith
  -- Combine the power monotonicity `(T/2)^(k-1) ≤ t^(k-1)` with the pointwise bound `h T ≤ h t`.
  have hhalf_nonneg : 0 ≤ T / 2 := by linarith
  have ht_nonneg : 0 ≤ t := le_trans hhalf_nonneg ht.1
  have hpow : (T / 2) ^ (k - 1) ≤ t ^ (k - 1) := pow_le_pow_left₀ hhalf_nonneg ht.1 _
  have hcoeff_nonneg : (0 : ℝ) ≤ 1 / ↑((k - 1).factorial) := by positivity
  have hright_nonneg : 0 ≤ (1 / ↑((k - 1).factorial)) * t ^ (k - 1) :=
    mul_nonneg hcoeff_nonneg (pow_nonneg ht_nonneg _)
  rw [h_density_eq_t]
  calc
    (1 / ↑((k - 1).factorial)) * (T / 2) ^ (k - 1) * h T
        ≤ ((1 / ↑((k - 1).factorial)) * t ^ (k - 1)) * h T := by
          simpa [mul_assoc] using
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hcoeff_nonneg) hhT_nonneg
    _ ≤ ((1 / ↑((k - 1).factorial)) * t ^ (k - 1)) * h t :=
          mul_le_mul_of_nonneg_left hT_le_ht hright_nonneg

/-- Interval-integral form of the tail lower bound: integrating the pointwise bound
`chafaiDensity_ge_const_on_Icc` over `[T/2, T]` gives
`(1/(k-1)!)·(T/2)^k·h T ≤ ∫ t in T/2..T, chafaiDensity f k t`. -/
private lemma const_le_intervalIntegral_chafaiDensity (f : ℝ → ℝ) (k : ℕ) (hk : k ≠ 0)
    (h : ℝ → ℝ) (h_antitone : AntitoneOn h (Ici 0)) (T : ℝ) (hT_nonneg : 0 ≤ T) (h_density_eq :
      ∀ t ∈ Icc (T / 2) T,
        chafaiDensity f k t = (1 / ↑((k - 1).factorial)) * t ^ (k - 1) * h t)
    (hdens_int : IntervalIntegrable (chafaiDensity f k) volume (T / 2) T)
    (hhT_nonneg : 0 ≤ h T) :
    (1 / ↑((k - 1).factorial)) * (T / 2) ^ k * h T ≤
      ∫ t in T / 2..T, chafaiDensity f k t := by
  have hconst_int :
      IntervalIntegrable (fun _ : ℝ =>
        (1 / ↑((k - 1).factorial)) * (T / 2) ^ (k - 1) * h T) volume (T / 2) T :=
    intervalIntegrable_const
  -- Integrate the pointwise bound `chafaiDensity_ge_const_on_Icc` directly over `[T/2, T]`.
  have hmono_int :=
    intervalIntegral.integral_mono_on (by linarith) hconst_int hdens_int
      (fun t ht => chafaiDensity_ge_const_on_Icc f k h T hhT_nonneg ht
        (h_antitone (le_trans (by linarith : (0 : ℝ) ≤ T / 2) ht.1) hT_nonneg ht.2)
        (h_density_eq t ht))
  have hlen : T - T / 2 = T / 2 := by ring
  rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hmono_int
  -- Recombine `(T/2)·(T/2)^(k-1) = (T/2)^k` (uses `k ≠ 0`), as a named algebraic equality.
  have hpow : (T / 2) ^ (k - 1) * (T / 2) = (T / 2) ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)]
  have hconst_eq :
      T / 2 * ((1 / ↑((k - 1).factorial)) * (T / 2) ^ (k - 1) * h T) =
        (1 / ↑((k - 1).factorial)) * (T / 2) ^ k * h T := by
    rw [← hpow]; ring
  rwa [hconst_eq] at hmono_int

/-- Boundary-term tail estimate, the engine of
`tendsto_sub_pow_mul_normalized_iteratedDerivWithin`: `(T-x)^k · h T` is
eventually squeezed by a multiple of the vanishing density tail `∫_{Ioi (T/2)}`. -/
private lemma density_tail_lower_bound_eventually (f : ℝ → ℝ)
    (hcm : IsCompletelyMonotone f) (k : ℕ) (hk : k ≠ 0) (x : ℝ)
    (h : ℝ → ℝ) (h_nonneg : ∀ T, 0 ≤ T → 0 ≤ h T) (h_antitone : AntitoneOn h (Ici 0))
    (h_density_eq : ∀ t, chafaiDensity f k t = (1 / ↑((k - 1).factorial)) * t ^ (k - 1) * h t) :
    ∀ᶠ T in atTop,
      (T - x) ^ k * h T ≤
        ((4 : ℝ) ^ k * ↑((k - 1).factorial)) *
          ∫ t in Ioi (T / 2), chafaiDensity f k t := by
  have hcont_density : ContinuousOn (chafaiDensity f k) (Ici 0) :=
    continuousOn_chafaiDensity (n := k) (hcm.contDiffOn.of_le (mod_cast le_top))
  filter_upwards [eventually_gt_atTop (max (2 * |x|) 2)] with T hT
  have hT2 : (2 : ℝ) < T := lt_of_le_of_lt (le_max_right (2 * |x|) 2) hT
  have hTpos : 0 < T := by linarith
  have hTabs : 2 * |x| < T := lt_of_le_of_lt (le_max_left (2 * |x|) 2) hT
  -- the shift is dominated by `T` in both directions, so `T - x` sits between `0` and `2 * T`
  have hTx_nonneg : 0 ≤ T - x := by linarith [le_abs_self x, abs_nonneg x]
  have hTx_le : T - x ≤ 2 * T := by linarith [neg_abs_le x, abs_nonneg x]
  have hhalf_nonneg : 0 ≤ T / 2 := by linarith
  have hhT_nonneg : 0 ≤ h T := h_nonneg T hTpos.le
  have h_interval_le :
      ∫ t in T / 2..T, chafaiDensity f k t ≤ ∫ t in Ioi (T / 2), chafaiDensity f k t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set
      ((hcm.integrableOn_chafaiDensity k).mono_set (Ioi_subset_Ioi hhalf_nonneg))
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        chafaiDensity_nonneg (lt_of_le_of_lt hhalf_nonneg ht).le
          (hcm.neg_one_pow_mul_iteratedDerivWithin_nonneg k (lt_of_le_of_lt hhalf_nonneg ht).le))
      (ae_of_all _ fun _ ht => Ioc_subset_Ioi_self ht)
  have hhalf_le :
      (T / 2) ^ k * h T ≤ ↑((k - 1).factorial) * ∫ t in Ioi (T / 2), chafaiDensity f k t := by
    have hfact_pos : (0 : ℝ) < ↑((k - 1).factorial) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hIcc_subset : Icc (T / 2) T ⊆ Ici 0 := fun t ht => le_trans hhalf_nonneg ht.1
    have hmul := mul_le_mul_of_nonneg_left
      ((const_le_intervalIntegral_chafaiDensity f k hk h h_antitone T hTpos.le
        (fun t _ => h_density_eq t)
        ((hcont_density.mono hIcc_subset).intervalIntegrable_of_Icc (by linarith))
        hhT_nonneg).trans h_interval_le) hfact_pos.le
    have hfact_cancel :
        ↑((k - 1).factorial) * ((1 / ↑((k - 1).factorial)) * (T / 2) ^ k * h T) =
          (T / 2) ^ k * h T := by field_simp
    rwa [hfact_cancel] at hmul
  calc
    (T - x) ^ k * h T ≤ (2 * T) ^ k * h T := by gcongr
    _ = (4 : ℝ) ^ k * ((T / 2) ^ k * h T) := by
      -- doubling the bound and halving the argument each cost a factor `2 ^ k`
      have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
      rw [mul_pow, div_pow, h4]
      field_simp
    _ ≤ (4 : ℝ) ^ k * (↑((k - 1).factorial) * ∫ t in Ioi (T / 2), chafaiDensity f k t) := by gcongr
    _ = ((4 : ℝ) ^ k * ↑((k - 1).factorial)) *
          ∫ t in Ioi (T / 2), chafaiDensity f k t := by ring

/-- **The weighted normalized derivative vanishes at infinity.** Let `f` be completely monotone,
let `k` be a nonzero order and let `x` be any real shift. Writing `h T` for the normalized
derivative
`(-1) ^ k * iteratedDerivWithin k f (Ici 0) T`, the products `(T - x) ^ k * h T` tend to `0` as
`T → ∞`. -/
private lemma tendsto_sub_pow_mul_normalized_iteratedDerivWithin (f : ℝ → ℝ)
    (hcm : IsCompletelyMonotone f) (k : ℕ) (hk : k ≠ 0) (x : ℝ) :
    Tendsto (fun T => (T - x) ^ k * ((-1 : ℝ) ^ k * iteratedDerivWithin k f (Ici 0) T))
      atTop (nhds 0) := by
  set h := fun T => (-1 : ℝ) ^ k * iteratedDerivWithin k f (Ici 0) T
  have hcm' : IsCompletelyMonotone h := hcm.neg_one_pow_mul_iteratedDerivWithin k
  have h_nonneg : ∀ T, 0 ≤ T → 0 ≤ h T := fun _ hT => hcm'.nonneg hT
  -- `tendsto_integral_Ioi_zero` takes the cut point along any map to `atTop`, so `T / 2` needs
  -- no separate composition argument.
  have htail_half : Tendsto (fun T : ℝ => ∫ t in Ioi (T / 2), chafaiDensity f k t)
      atTop (nhds 0) :=
    tendsto_integral_Ioi_zero (b := fun T : ℝ => T / 2)
      (tendsto_id.atTop_div_const (by norm_num))
  have hupper := density_tail_lower_bound_eventually f hcm k hk x h h_nonneg hcm'.antitoneOn
    (by
      intro t
      rw [chafaiDensity_of_ne_zero hk]
      simp only [h]
      field_simp)
  have hnonneg_event : ∀ᶠ T in atTop, 0 ≤ (T - x) ^ k * h T := by
    filter_upwards [eventually_gt_atTop (max x 0)] with T hT
    have hT0 : 0 < T := lt_of_le_of_lt (le_max_right x 0) hT
    have hxT : x < T := lt_of_le_of_lt (le_max_left x 0) hT
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hxT.le) _) (h_nonneg T hT0.le)
  have hupper_tendsto :
      Tendsto (fun T : ℝ =>
        ((4 : ℝ) ^ k * ↑((k - 1).factorial)) *
          ∫ t in Ioi (T / 2), chafaiDensity f k t) atTop (nhds 0) := by
    simpa [mul_zero] using htail_half.const_mul (((4 : ℝ) ^ k) * ↑((k - 1).factorial))
  -- squeeze between nonnegativity and the vanishing tail bound
  exact squeeze_zero' hnonneg_event hupper hupper_tendsto

/-- **The shifted order-`k` kernel is dominated by the Chafaï density.** For `0 ≤ x ≤ t` the
kernel built from `(t - x) ^ (k - 1)` is nonnegative and bounded by the density built from
`t ^ (k - 1)`. -/
private lemma norm_ibp_kernel_le_chafaiDensity (f : ℝ → ℝ)
    {k : ℕ} (hk0 : k ≠ 0) {x t : ℝ} (hx : 0 ≤ x) (ht : x ≤ t)
    (hcm_sign : 0 ≤ (-1 : ℝ) ^ k * iteratedDerivWithin k f (Ici 0) t) :
    ‖(-1 : ℝ) ^ k / ↑(k - 1).factorial * (t - x) ^ (k - 1) *
      iteratedDerivWithin k f (Ici 0) t‖ ≤ chafaiDensity f k t := by
  have htx : 0 ≤ t - x := by linarith
  have htx_le : t - x ≤ t := by linarith
  rw [chafaiDensity_of_ne_zero hk0]
  have hfact : (0 : ℝ) < ↑(k - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hval_nn : 0 ≤ (-1 : ℝ) ^ k / ↑(k - 1).factorial * (t - x) ^ (k - 1) *
      iteratedDerivWithin k f (Ici 0) t := by
    calc
      (-1 : ℝ) ^ k / ↑(k - 1).factorial * (t - x) ^ (k - 1) *
          iteratedDerivWithin k f (Ici 0) t
          = (t - x) ^ (k - 1) / ↑(k - 1).factorial *
            ((-1 : ℝ) ^ k * iteratedDerivWithin k f (Ici 0) t) := by field_simp
      _ ≥ 0 := mul_nonneg (div_nonneg (pow_nonneg htx _) hfact.le) hcm_sign
  rw [Real.norm_eq_abs, abs_of_nonneg hval_nn]
  calc
    (-1 : ℝ) ^ k / ↑(k - 1).factorial * (t - x) ^ (k - 1) *
        iteratedDerivWithin k f (Ici 0) t
        = (1 / ↑(k - 1).factorial) * (t - x) ^ (k - 1) *
          ((-1 : ℝ) ^ k * iteratedDerivWithin k f (Ici 0) t) := by field_simp
    _ ≤ (1 / ↑(k - 1).factorial) * t ^ (k - 1) *
        ((-1 : ℝ) ^ k * iteratedDerivWithin k f (Ici 0) t) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htx htx_le _) (by positivity))
            hcm_sign
    _ = (-1 : ℝ) ^ k / ↑(k - 1).factorial * t ^ (k - 1) *
        iteratedDerivWithin k f (Ici 0) t := by field_simp

private lemma ibp_kernel_integrableOn (f : ℝ → ℝ) (hcm : IsCompletelyMonotone f)
    (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : 0 ≤ x) :
    IntegrableOn (fun t => (-1 : ℝ) ^ k / ↑(k - 1).factorial * (t - x) ^ (k - 1) *
      iteratedDerivWithin k f (Ici 0) t) (Ioi x) := by
  have hk0 : k ≠ 0 := by omega
  have hint_density : IntegrableOn (chafaiDensity f k) (Ioi 0) :=
    hcm.integrableOn_chafaiDensity k
  apply Integrable.mono' (hint_density.mono_set (Ioi_subset_Ioi hx))
  · apply (ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi)
    exact ((continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).pow _)).mul
      ((hcm.contDiffOn.continuousOn_iteratedDerivWithin (mod_cast le_top)
        (uniqueDiffOn_Ici 0)).mono
        (fun t ht => mem_Ici.mpr (lt_of_le_of_lt hx ht).le)))
  · rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun t ht => norm_ibp_kernel_le_chafaiDensity f hk0 hx (le_of_lt ht)
      (hcm.neg_one_pow_mul_iteratedDerivWithin_nonneg k (le_trans hx (le_of_lt ht)))

/-- Raising the sign exponent of the order-`k` kernel by one negates its integral. -/
private lemma intervalIntegral_neg_one_pow_succ_kernel (f : ℝ → ℝ) (k : ℕ) (x T : ℝ) :
    ∫ t in x..T, (-1 : ℝ) ^ (k + 1) / ↑(k - 1).factorial * (t - x) ^ (k - 1) *
        iteratedDerivWithin k f (Ici 0) t =
      -(∫ t in x..T, (-1 : ℝ) ^ k / ↑(k - 1).factorial * (t - x) ^ (k - 1) *
        iteratedDerivWithin k f (Ici 0) t) := by
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t _ => ?_)
  rw [pow_succ (-1 : ℝ) k]
  ring

/-- For a completely monotone `f` with limit `L` at infinity, `0 ≤ x` and `k ≠ 0`, the order-`k`
kernel identity implies the order-`k + 1` one: if the order-`k` kernel integrates against the
`k`-th derivative to `f x - L` on `(x, ∞)`, then so does the order-`k + 1` kernel against the
`(k + 1)`-st derivative. -/
private lemma chafai_repeated_ibp_succ (f : ℝ → ℝ) (hcm : IsCompletelyMonotone f)
    (k : ℕ) (hk : k ≠ 0) (x : ℝ) (hx : 0 ≤ x) (L : ℝ)
    (ih : ∫ t in Ioi x, (-1 : ℝ) ^ k / ↑(k - 1).factorial * (t - x) ^ (k - 1) *
      iteratedDerivWithin k f (Ici 0) t = f x - L) :
    ∫ t in Ioi x, (-1 : ℝ) ^ (k + 1) / ↑k.factorial * (t - x) ^ k *
      iteratedDerivWithin (k + 1) f (Ici 0) t = f x - L := by
  -- Integrate by parts on `[x, T]`; the boundary term decays, so `T → ∞` transfers `ih`.
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  have hintk := ibp_kernel_integrableOn f hcm k hk1 x hx
  have hintkp1 := ibp_kernel_integrableOn f hcm (k + 1) (by omega) x hx
  simp only [show k + 1 - 1 = k by omega] at hintkp1
  have htend_k : Tendsto (fun T => ∫ t in x..T,
      (-1 : ℝ) ^ k / ↑(k - 1).factorial * (t - x) ^ (k - 1) *
      iteratedDerivWithin k f (Ici 0) t) atTop (nhds (f x - L)) := by
    rw [← ih]
    exact intervalIntegral_tendsto_integral_Ioi x hintk tendsto_id
  have htend_sum : Tendsto (fun T =>
      (-1 : ℝ) ^ (k + 1) / ↑k.factorial * (T - x) ^ k *
        iteratedDerivWithin k f (Ici 0) T +
      ∫ t in x..T, (-1 : ℝ) ^ k / ↑(k - 1).factorial * (t - x) ^ (k - 1) *
        iteratedDerivWithin k f (Ici 0) t) atTop (nhds (f x - L)) := by
    have hbdry : Tendsto (fun T => (-1 : ℝ) ^ (k + 1) / ↑k.factorial * (T - x) ^ k *
        iteratedDerivWithin k f (Ici 0) T) atTop (nhds 0) := by
      have heq : ∀ T, -(1 / (k.factorial : ℝ)) *
          ((T - x) ^ k * ((-1 : ℝ) ^ k * iteratedDerivWithin k f (Ici 0) T)) =
          (-1 : ℝ) ^ (k + 1) / ↑k.factorial * (T - x) ^ k *
            iteratedDerivWithin k f (Ici 0) T := fun T => by
        simp only [pow_succ]
        ring
      simpa using
        (((tendsto_sub_pow_mul_normalized_iteratedDerivWithin f hcm k hk x).const_mul
          (-(1 / (k.factorial : ℝ)))).congr heq)
    simpa [zero_add] using hbdry.add htend_k
  have htend_via_ibp : Tendsto (fun T => ∫ t in x..T,
      (-1 : ℝ) ^ (k + 1) / ↑k.factorial * (t - x) ^ k *
      iteratedDerivWithin (k + 1) f (Ici 0) t) atTop (nhds (f x - L)) :=
    Tendsto.congr' ((eventually_gt_atTop x).mono fun T hxT => by
      have := ibp_finite_interval f hcm k hk x T hx (hx.trans hxT.le)
      linarith [intervalIntegral_neg_one_pow_succ_kernel f k x T]) htend_sum
  exact tendsto_nhds_unique
    ((intervalIntegral_tendsto_integral_Ioi x hintkp1 tendsto_id).congr
      (fun T => by simp [id])) htend_via_ibp

/-- **Repeated integration by parts for a completely monotone function.** For `n ≥ 1`, `0 ≤ x`
and `f` tending to `L` at infinity, integrating the order-`n` kernel
`(-1) ^ n / (n - 1)! * (t - x) ^ (n - 1)` against the `n`-th derivative of `f` over `(x, ∞)`
recovers `f x - L`. This is the analytic identity behind the Chafaï reconstruction of `f` from
its derivatives. -/
private lemma chafai_repeated_ibp (f : ℝ → ℝ) (hcm : IsCompletelyMonotone f)
    (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : 0 ≤ x) (L : ℝ) (hL : Tendsto f atTop (nhds L)) :
    ∫ t in Ioi x, (-1 : ℝ) ^ n / ↑(n - 1).factorial *
      (t - x) ^ (n - 1) *
      iteratedDerivWithin n f (Ici 0) t = f x - L := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simpa using hcm.integral_Ioi_neg_iteratedDerivWithin_one_of_nonneg hx hL
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      simp only [show k + 1 - 1 = k by omega]
      exact chafai_repeated_ibp_succ f hcm k hk x hx L (ih hk1)

/-- **Chafaï reconstruction identity** for the nonconstant part. -/
lemma chafaiRescaled_integral_bernsteinKernel_eq_sub_tendsto_atTop
    (f : ℝ → ℝ) (hcm : IsCompletelyMonotone f) (n : ℕ) (hn : 2 ≤ n) (x : ℝ) (hx : 0 ≤ x)
    (L : ℝ) (hL : Tendsto f atTop (nhds L)) :
    ∫ p, bernsteinKernel n x (p : ℝ) ∂(chafaiRescaled f n) = f x - L := by
  have h_integral_density :
      ∫ t, bernsteinKernel n x (chafaiRescaling n t : ℝ) ∂(chafaiMeasure f n) =
        ∫ t in Ioi 0,
          bernsteinKernel n x (((n : ℝ) - 1) / t) * chafaiDensity f n t := by
    rw [chafaiMeasure_eq_withDensity]
    have hcont_density : ContinuousOn (chafaiDensity f n) (Ici 0) :=
      continuousOn_chafaiDensity (n := n) (hcm.contDiffOn.of_le (mod_cast le_top))
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (AEMeasurable.ennreal_ofReal
        ((hcont_density.mono Ioi_subset_Ici_self).aestronglyMeasurable
          measurableSet_Ioi |>.aemeasurable))
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact setIntegral_congr_ae measurableSet_Ioi
      (ae_of_all _ fun t ht => by
        simp only [smul_eq_mul, mem_Ioi] at ht ⊢
        rw [chafaiRescaling_coe_of_nonneg (by omega : 1 ≤ n) ht.le]
        rw [ENNReal.toReal_ofReal
          (chafaiDensity_nonneg ht.le
            (hcm.neg_one_pow_mul_iteratedDerivWithin_nonneg n ht.le))]
        ring)
  have hkernel := chafai_kernel_density_eq f n hn x hx
  have hibp := chafai_repeated_ibp f hcm n (by omega) x hx L hL
  rw [chafaiRescaled_integral_bernsteinKernel, h_integral_density, hkernel]
  exact hibp

end TauCeti
