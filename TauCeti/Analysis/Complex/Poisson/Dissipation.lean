/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.Poisson.NormDerivative
import TauCeti.Analysis.Complex.Poisson.MarkovForm
import TauCeti.Analysis.Complex.Poisson.Regularity
import TauCeti.Analysis.Complex.Poisson.Semigroup
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Entropy and Fourier energy along the Poisson semigroup

For positive trigonometric polynomials, bound the growth of the logarithmic moment norm
along the curve `q(t) = 1 + (p - 1) exp(2t)`. The bound compares the entropy of `u^q`
with twice the Fourier energy of `u^(q/2)`, where `u` is the Poisson average at time `t`.
This is the comparison needed to deduce hypercontractivity from the circle logarithmic
Sobolev inequality.

The generator in `Finset.hasDerivWithinAt_log_lpNorm_poissonDilation_re_sum_fourier`
acts on the initial polynomial. We identify its pairing after dilation with the spectral
pairing in `ContinuousMap.mul_tsum_natAbs_mul_sq_fourierCoeff_rpow_le` by taking the
Poisson difference quotient of the dilated polynomial.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, J. Funct. Anal. **37** (1980), 218–234.
-/

public section

open MeasureTheory Filter TauCeti
open scoped Topology

namespace Finset

variable (s : Finset ℤ) (a : ℤ → ℂ) {ρ : ℝ}

private theorem integral_poissonDilation_re_sum_fourier_mul
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {g : UnitAddCircle → ℝ} (hg : Continuous g) :
    (∫ x, poissonDilation ρ (fun y : UnitAddCircle ↦
      (∑ n ∈ s, a n * AddCircle.fourier n y).re) x * g x ∂AddCircle.haarAddCircle) =
      ∑ n ∈ s, ρ ^ n.natAbs * ∫ x, (a n * AddCircle.fourier n x).re * g x
        ∂AddCircle.haarAddCircle := by
  rw [poissonDilation_re_sum_fourier hρ0 hρ1]
  simp only [sum_mul, mul_assoc]
  rw [integral_finsetSum s fun _ _ ↦ (by fun_prop : Continuous _).integrable_of_compactSpace]
  simp only [integral_const_mul]

private theorem tendsto_integral_sub_poissonDilation_div_mul_re_sum_fourier
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {g : UnitAddCircle → ℝ} (hg : Continuous g) :
    let u := poissonDilation ρ (fun y : UnitAddCircle ↦
      (∑ n ∈ s, a n * AddCircle.fourier n y).re)
    let Lf := fun y : UnitAddCircle ↦
      (∑ n ∈ s, (n.natAbs : ℂ) * a n * AddCircle.fourier n y).re
    Tendsto (fun t : ℝ ↦ ∫ x, (t⁻¹ * (u x - poissonDilation (Real.exp (-t)) u x)) *
      g x ∂AddCircle.haarAddCircle) (𝓝[>] 0)
      (𝓝 (∫ x, poissonDilation ρ Lf x * g x ∂AddCircle.haarAddCircle)) := by
  let c (n : ℤ) := ρ ^ n.natAbs * ∫ x, (a n * AddCircle.fourier n x).re * g x
    ∂AddCircle.haarAddCircle
  have hlim (n : ℤ) : Tendsto (fun t : ℝ ↦ (1 - Real.exp (n.natAbs * -t)) / t * c n)
      (𝓝[>] 0) (𝓝 ((n.natAbs : ℝ) * c n)) := by
    simpa only [neg_neg, ← neg_div, neg_sub, mul_neg, neg_mul] using
      (((Real.tendsto_exp_mul_sub_one_div (-(n.natAbs : ℝ))).mono_left
        (nhdsGT_le_nhdsNE 0)).neg.mul_const (c n))
  dsimp only
  rw [integral_poissonDilation_re_sum_fourier_mul s _ hρ0 hρ1 hg]
  have hgen (n : ℤ) (x : UnitAddCircle) :
      ((n.natAbs : ℂ) * a n * AddCircle.fourier n x).re =
        (n.natAbs : ℝ) * (a n * AddCircle.fourier n x).re := by
    rw [mul_assoc, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  simp only [hgen]
  simp only [mul_assoc, integral_const_mul, mul_left_comm (ρ ^ _ : ℝ) (_ : ℝ)]
  apply (tendsto_finsetSum s fun n _ ↦ hlim n).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
  have ht0 := (Real.exp_pos (-t)).le
  rw [poissonDilation_poissonDilation ht0 ht1 hρ0 hρ1
    (by fun_prop : Continuous _).integrable_of_compactSpace]
  have hmul := (mul_le_of_le_one_left hρ0 ht1).trans hρ1
  have hi {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
      Integrable (fun x ↦ poissonDilation r (fun y : UnitAddCircle ↦
        (∑ n ∈ s, a n * AddCircle.fourier n y).re) x * g x) AddCircle.haarAddCircle := by
    rw [poissonDilation_re_sum_fourier hr hr']
    exact (by fun_prop : Continuous _).integrable_of_compactSpace
  simp only [sub_mul]
  rw [integral_sub (hi hρ0 hρ1) (hi (mul_nonneg ht0 hρ0) hmul),
    integral_poissonDilation_re_sum_fourier_mul s a hρ0 hρ1 hg,
    integral_poissonDilation_re_sum_fourier_mul s a (mul_nonneg ht0 hρ0) hmul hg,
    ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [Real.exp_natCast_mul, mul_pow]
  dsimp only [c]
  ring

-- The two generator pairings are limits of the same difference quotient.
private theorem mul_tsum_natAbs_mul_sq_fourierCoeff_rpow_poissonDilation_le
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {q : ℝ} (hq : 1 ≤ q)
    (hpos : ∀ x, 0 < poissonDilation ρ
      (fun y : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n y).re) x) :
    let u := poissonDilation ρ (fun y : UnitAddCircle ↦
      (∑ n ∈ s, a n * AddCircle.fourier n y).re)
    let Lf := fun y : UnitAddCircle ↦
      (∑ n ∈ s, (n.natAbs : ℂ) * a n * AddCircle.fourier n y).re
    let e := fun n : ℤ ↦ (n.natAbs : ℝ) *
      ‖AddCircle.fourierCoeff (fun x ↦ Complex.ofReal (u x ^ (q / 2))) n‖ ^ 2
    Summable e ∧ 4 * (q - 1) * (∑' n, e n) ≤
      q ^ 2 * ∫ x, u x ^ (q - 1) * poissonDilation ρ Lf x ∂AddCircle.haarAddCircle := by
  intro u Lf e
  -- Apply regularity at radius one to the dilated polynomial. Only this polynomial
  -- is known to be strictly positive.
  let b := fun n : ℤ ↦ a n * (ρ : ℂ) ^ n.natAbs
  have heval : u = fun x ↦ (∑ n ∈ s, b n * AddCircle.fourier n x).re := by
    have hi : Integrable (fun y : UnitAddCircle ↦ ∑ n ∈ s, a n * AddCircle.fourier n y)
        AddCircle.haarAddCircle := (by fun_prop : Continuous _).integrable_of_compactSpace
    have hc := Complex.reCLM.poissonDilation_comp hρ0 hρ1 hi
    rw [poissonDilation_sum_fourier hρ0 hρ1] at hc
    exact hc
  have hb : ∀ x : UnitAddCircle, 0 < (∑ n ∈ s, b n * AddCircle.fourier n x).re :=
    fun x ↦ (hpos x).trans_eq (congrFun heval x)
  have hsum (r : ℝ) : Summable fun n : ℤ ↦ (1 + (n.natAbs : ℝ)) *
      ‖AddCircle.fourierCoeff (fun x ↦ Complex.ofReal (u x ^ r)) n‖ := by
    rw [heval]
    simpa only [poissonDilation_one, CircleSobolev.weight_def, Real.rpow_one, Nat.cast_natAbs,
      Int.cast_abs] using s.summable_weight_mul_norm_fourierCoeff_rpow_poissonDilation b hb
        zero_le_one le_rfl r 1
  constructor
  · refine (hsum (q / 2)).sq.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg _)
      (sq_nonneg _)) fun n ↦ ?_
    unfold e
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n.natAbs])
      (sq_nonneg _)
  have huF : Summable fun n : ℤ ↦ (1 + (n.natAbs : ℝ)) *
      ‖AddCircle.fourierCoeff (fun x ↦ Complex.ofReal (u x)) n‖ := by
    simpa only [Real.rpow_one] using hsum 1
  have hu : Continuous u := by rw [heval]; fun_prop
  let U : C(UnitAddCircle, ℝ) := ⟨u, hu⟩
  have hg : Continuous fun x ↦ u x ^ (q - 1) :=
    hu.rpow_const (fun _ ↦ Or.inr (sub_nonneg.mpr hq))
  have heq := tendsto_nhds_unique
    (U.tendsto_integral_sub_poissonDilation_div_mul_real huF hg.integrable_of_compactSpace)
    (s.tendsto_integral_sub_poissonDilation_div_mul_re_sum_fourier a hρ0 hρ1 hg)
  have h := U.mul_tsum_natAbs_mul_sq_fourierCoeff_rpow_le
    (fun x ↦ (hpos x).le) hq huF (hsum _)
  refine h.trans_eq (congrArg (q ^ 2 * ·) (heq.trans ?_))
  exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)

/-- Along a differentiable exponent path, the derivative of the logarithmic norm is at
most `(q' Ent(v²) - 4 (q - 1) E(v)) / (q² ∫ v²)`, with `v = (P_exp(-t) f)^(q/2)` and
`E` the Fourier energy with weight `|n|`. The energy series converges. Strict positivity
is required only at the evaluation time, which may be zero for a right derivative. -/
theorem exists_hasDerivWithinAt_log_lpNorm_poissonDilation_le
    {q : ℝ → ℝ} {q' t : ℝ} (hq : HasDerivWithinAt q q' (Set.Ici 0) t)
    (hqt : 1 ≤ q t) (ht : 0 ≤ t)
    (hpos : ∀ x, 0 < poissonDilation (Real.exp (-t))
      (fun y : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n y).re) x) :
    let f := fun y : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n y).re
    let u := fun r : ℝ ↦ poissonDilation (Real.exp (-r)) f
    let v := fun x ↦ u t x ^ (q t / 2)
    let e := fun n : ℤ ↦ (n.natAbs : ℝ) *
      ‖AddCircle.fourierCoeff (fun x ↦ Complex.ofReal (v x)) n‖ ^ 2
    ∃ d : ℝ, HasDerivWithinAt
        (fun r ↦ Real.log (lpNorm (u r) (.ofReal (q r)) AddCircle.haarAddCircle))
        d (Set.Ici 0) t ∧
      Summable e ∧ d ≤ (q' * AddCircle.haarAddCircle.entropy (fun x ↦ v x ^ 2) -
        4 * (q t - 1) * ∑' n, e n) /
        (q t ^ 2 * ∫ x, v x ^ 2 ∂AddCircle.haarAddCircle) := by
  intro f u v e
  have hρ0 := (Real.exp_pos (-t)).le
  have hρ1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  obtain ⟨hs, hle⟩ := s.mul_tsum_natAbs_mul_sq_fourierCoeff_rpow_poissonDilation_le a
    hρ0 hρ1 hqt hpos
  refine ⟨_, s.hasDerivWithinAt_log_lpNorm_poissonDilation_re_sum_fourier a hq
    (zero_lt_one.trans_le hqt) ht hpos, hs, ?_⟩
  have hu : ∀ x, 0 < u t x := hpos
  have hv (x) : v x ^ 2 = u t x ^ q t := by
    unfold v
    rw [← Real.rpow_mul_natCast (hu x).le, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num)]
  simp only [hv, div_mul_eq_div_div]
  refine div_le_div_of_nonneg_right ?_ (integral_nonneg fun x ↦
    Real.rpow_nonneg (hu x).le _)
  rw [div_mul_eq_mul_div, sub_div]
  exact sub_le_sub_left ((div_le_iff₀' (pow_pos (zero_lt_one.trans_le hqt) 2)).mpr hle) _

/-- **Growth along the hypercontractive exponent curve.** For a strictly positive
trigonometric polynomial, the average rate of change of the logarithmic norm over
`[0,T]` is at most the normalized difference between entropy and twice the Fourier
energy at some intermediate time. The energy series converges at that time. -/
theorem exists_log_lpNorm_poissonDilation_sub_div_le
    (hpos : ∀ x : UnitAddCircle, 0 < (∑ n ∈ s, a n * AddCircle.fourier n x).re)
    {p T : ℝ} (hp : 1 ≤ p) (hT : 0 < T) :
    let f := fun y : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n y).re
    let u := fun t : ℝ ↦ poissonDilation (Real.exp (-t)) f
    let q := fun t : ℝ ↦ 1 + (p - 1) * Real.exp (2 * t)
    ∃ t ∈ Set.Ioo 0 T,
      let v := fun x ↦ u t x ^ (q t / 2)
      let e := fun n : ℤ ↦ (n.natAbs : ℝ) *
        ‖AddCircle.fourierCoeff (fun x ↦ Complex.ofReal (v x)) n‖ ^ 2
      Summable e ∧
        (Real.log (lpNorm (u T) (.ofReal (q T)) AddCircle.haarAddCircle) -
          Real.log (lpNorm f (.ofReal p) AddCircle.haarAddCircle)) / T ≤
        2 * (q t - 1) * (AddCircle.haarAddCircle.entropy (fun x ↦ v x ^ 2) - 2 * ∑' n, e n) /
          (q t ^ 2 * ∫ x, v x ^ 2 ∂AddCircle.haarAddCircle) := by
  intro f u q
  let F (t : ℝ) := Real.log (lpNorm (u t) (.ofReal (q t)) AddCircle.haarAddCircle)
  have hq (t) : HasDerivAt q (2 * (q t - 1)) t := by
    refine (((Real.hasDerivAt_exp_mul 2 t).const_mul (p - 1)).const_add 1).congr_deriv ?_
    unfold q
    ring
  have hq1 (t) : 1 ≤ q t :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp) (Real.exp_pos _).le)
  have hd (t : ℝ) (ht : 0 ≤ t) := s.exists_hasDerivWithinAt_log_lpNorm_poissonDilation_le
    a (hq t).hasDerivWithinAt (hq1 t) ht (poissonDilation_pos (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
      (by fun_prop : Continuous f).integrable_of_compactSpace hpos)
  choose! d hd hs hdle using hd
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F d hT
    (fun r hr ↦ (hd r hr.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
    (fun r hr ↦ (hd r hr.1.le).hasDerivAt (Ici_mem_nhds hr.1))
  refine ⟨t, ht, hs t ht.1.le, ?_⟩
  have h := hdle t ht.1.le
  have hzero : F 0 = Real.log (lpNorm f (.ofReal p) AddCircle.haarAddCircle) := by
    simp [F, u, q]
  rw [he, sub_zero, hzero] at h
  refine h.trans_eq ?_
  congr 1
  ring

end Finset
