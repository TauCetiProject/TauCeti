/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Poisson.Dissipation
public import TauCeti.Analysis.Complex.Poisson.PositivePolynomial
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Complex.Poisson.Generator
import TauCeti.Analysis.Complex.Poisson.Regularity
import TauCeti.Analysis.Fourier.AddCircle.LogSobolev.Extension
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Gross's theorem for Poisson dilation on the circle

For a real number `c`, the logarithmic Sobolev inequality with constant `c`

`c * Ent(f²) ≤ 2 * ∑ |n| ‖f̂ n‖²`

for strictly positive real trigonometric polynomials `f` is equivalent to hypercontractivity of
Poisson dilation at rate `c`: the estimate `‖P_ρ f‖_q ≤ ‖f‖_p` for all exponents `p ≥ 1` and `q`
and all radii `0 ≤ ρ ≤ 1` with `ρ ^ (2 * c) * (q - 1) ≤ p - 1`
(`Real.forall_mul_entropy_sq_le_iff_forall_eLpNorm_poissonDilation_le`). The data `f` in the
second statement take values in any fixed nonzero real Banach space. The implication from the
logarithmic Sobolev inequality is `TauCeti.eLpNorm_poissonDilation_le_of_mul_entropy_sq_le`.

Two degenerate cases are included in these statements. The estimate between moments concerns
`q > 0`: for `q ≤ 0` the exponent `ENNReal.ofReal q` is zero, and the estimate is trivial. The
implication from the logarithmic Sobolev inequality is stated without completeness of the target
space, but its content is the case of a Banach space: on an incomplete space the Bochner integral is
zero by convention, so `P_ρ f = 0` for all `ρ < 1`.

The equivalence concerns a given constant `c` and does not assert the inequality for any
particular one. Weissler's theorem is the inequality with `c = 1`, for which the condition on the
exponents reads `ρ² (q - 1) ≤ p - 1`.

Along `q(t) = 1 + (p - 1) exp(2ct)`, the logarithm of `‖P_exp(-t) f‖_{q(t)}` grows at most at a
rate controlled by `c * Ent(v²) - 2 * ∑ |n| ‖v̂ n‖²` with `v = (P_exp(-t) f) ^ (q(t) / 2)`
(`Finset.exists_log_lpNorm_poissonDilation_sub_div_le`). The power `v` is no longer a
trigonometric polynomial, but its Fourier series converges absolutely, so the inequality passes to
`v` from the partial sums of this series (`TauCeti.mul_entropy_sq_le_of_pos_re_sum_fourier`).
Conversely, for `p = 2` the derivative of the logarithm at `t = 0` is a positive multiple of
`c * Ent(f²) - 2 * ∑ |n| ‖f̂ n‖²`, and it is nonpositive if the norms do not exceed their initial
value.

## References

* L. Gross, *Logarithmic Sobolev inequalities*, American Journal of Mathematics **97** (1975),
  1061–1083, for the equivalence between the two inequalities.
* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, J. Funct. Anal. **37** (1980), 218–234.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TauCeti

/-- A strictly positive continuous function on the circle has positive moment norms. -/
private theorem lpNorm_haarAddCircle_pos {f : UnitAddCircle → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 < f x) {p : ℝ≥0∞} (hp : p ≠ 0) : 0 < lpNorm f p AddCircle.haarAddCircle := by
  refine lpNorm_nonneg.lt_of_ne' fun h ↦ ?_
  obtain ⟨x, hx⟩ := ((lpNorm_eq_zero (hf.memLp_of_hasCompactSupport (.of_compactSpace _)) hp).mp
    h).exists
  exact (hf0 x).ne' hx

section LogSobolev

-- The logarithmic Sobolev inequality with constant `c` for strictly positive trigonometric
-- polynomials.
variable {c : ℝ}
  (h : ∀ (s : Finset ℤ) (a : ℤ → ℂ),
    (∀ x : UnitAddCircle, 0 < (∑ n ∈ s, a n * AddCircle.fourier n x).re) →
    c * AddCircle.haarAddCircle.entropy
        (fun x : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re ^ 2) ≤
      2 * ∑' n : ℤ, (n.natAbs : ℝ) * ‖AddCircle.fourierCoeff (fun x : UnitAddCircle ↦
        Complex.ofReal (∑ m ∈ s, a m * AddCircle.fourier m x).re) n‖ ^ 2)
include h

/-- Hypercontractivity at rate `c` for strictly positive trigonometric polynomials, on the
extremal exponent curve and at radii strictly between zero and one. -/
private theorem eLpNorm_poissonDilation_exp_le_of_mul_entropy_sq_le
    (s : Finset ℤ) (a : ℤ → ℂ)
    (hpos : ∀ x : UnitAddCircle, 0 < (∑ n ∈ s, a n * AddCircle.fourier n x).re)
    {p T : ℝ} (hp : 1 ≤ p) (hT : 0 < T) :
    eLpNorm (poissonDilation (Real.exp (-T)) fun x : UnitAddCircle ↦
        (∑ n ∈ s, a n * AddCircle.fourier n x).re)
        (.ofReal (1 + (p - 1) * Real.exp (2 * c * T))) AddCircle.haarAddCircle ≤
      eLpNorm (fun x : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re) (.ofReal p)
        AddCircle.haarAddCircle := by
  obtain ⟨t, ht, he, hle⟩ := s.exists_log_lpNorm_poissonDilation_sub_div_le a hpos c hp hT
  set f : UnitAddCircle → ℝ := fun x ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re
  set q : ℝ → ℝ := fun t ↦ 1 + (p - 1) * Real.exp (2 * c * t)
  have hf : Continuous f := by fun_prop
  have hρ (r : ℝ) (hr : 0 < r) : Real.exp (-r) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr.le)
  have hu (r : ℝ) (hr : 0 < r) : Continuous (poissonDilation (Real.exp (-r)) f) :=
    continuous_poissonDilation (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr))
      hf.integrable_of_compactSpace
  have hut (x) : 0 < poissonDilation (Real.exp (-t)) f x :=
    poissonDilation_pos (Real.exp_pos _).le (hρ t ht.1) hf.integrable_of_compactSpace hpos x
  -- Apply the inequality to the power `v = (P_exp(-t) f) ^ (q t / 2)`.
  let v : C(UnitAddCircle, ℝ) := ⟨fun x ↦ poissonDilation (Real.exp (-t)) f x ^ (q t / 2),
    (hu t ht.1).rpow_const fun x ↦ Or.inl (hut x).ne'⟩
  have hF : Summable fun n ↦ ‖AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) n‖ := by
    have hcomm : poissonDilation (Real.exp (-t)) f = fun x ↦ (poissonDilation (Real.exp (-t))
        (fun y : UnitAddCircle ↦ ∑ n ∈ s, a n * AddCircle.fourier n y) x).re :=
      Complex.reCLM.poissonDilation_comp (Real.exp_pos _).le (hρ t ht.1)
        (by fun_prop : Continuous _).integrable_of_compactSpace
    simpa only [CircleSobolev.weight_zero_left, one_mul, v, ContinuousMap.coe_mk, hcomm] using
      s.summable_weight_mul_norm_fourierCoeff_rpow_poissonDilation a hpos
        (Real.exp_pos _).le (hρ t ht.1) (q t / 2) 0
  have hv := mul_entropy_sq_le_of_pos_re_sum_fourier (w := fun n ↦ 2 * (n.natAbs : ℝ))
    (fun n ↦ by positivity) (by simpa only [mul_assoc, tsum_mul_left] using h) v
    (fun x ↦ Real.rpow_pos_of_pos (hut x) _) hF
    (by simp only [mul_assoc]; exact he.mul_left 2)
  simp only [mul_assoc, tsum_mul_left] at hv
  have hq : 0 ≤ q t - 1 := by
    simpa [q] using mul_nonneg (sub_nonneg.mpr hp) (Real.exp_pos (2 * c * t)).le
  have hlog := hle.trans (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hq) (sub_nonpos.mpr hv))
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun x ↦ sq_nonneg _)))
  rw [div_le_iff₀ hT, zero_mul, sub_nonpos] at hlog
  have hqT : 0 < q T := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sub_nonneg.mpr hp) (Real.exp_pos _).le)
  exact (log_lpNorm_le_log_lpNorm_iff
    (lpNorm_haarAddCircle_pos (hu T hT)
      (poissonDilation_pos (Real.exp_pos _).le (hρ T hT) hf.integrable_of_compactSpace hpos)
      (ENNReal.ofReal_pos.mpr hqT).ne')
    (lpNorm_haarAddCircle_pos hf hpos
      (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne')).mp hlog

/-- **Hypercontractivity from the logarithmic Sobolev inequality.** Suppose that
`c * Ent(f²) ≤ 2 * ∑ |n| ‖f̂ n‖²` for the real parts `f` of all trigonometric polynomials that are
strictly positive at every point. If `p ≥ 1`, `0 ≤ ρ ≤ 1` and
`ρ ^ (2 * c) * (q - 1) ≤ p - 1`, then `‖P_ρ f‖_q ≤ ‖f‖_p` for every `f` with values in a real
Banach space.

The statement includes some degenerate cases. The estimate between moments concerns `q > 0`. For
`q ≤ 0` the exponent `ENNReal.ofReal q` is zero, and the left side is zero when `f` is almost
everywhere strongly measurable. A function which is not almost everywhere strongly measurable has
`‖f‖_p = ∞`. The space `E` need not be complete, but on an incomplete space the Bochner integral is
zero by convention, so `P_ρ f = 0` for `ρ < 1`, while `P_1 f = f` always. -/
theorem eLpNorm_poissonDilation_le_of_mul_entropy_sq_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {p q ρ : ℝ} (hp : 1 ≤ p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hq : ρ ^ (2 * c) * (q - 1) ≤ p - 1) (f : UnitAddCircle → E) :
    eLpNorm (poissonDilation ρ f) (.ofReal q) AddCircle.haarAddCircle ≤
      eLpNorm f (.ofReal p) AddCircle.haarAddCircle := by
  by_cases hf : AEStronglyMeasurable f AddCircle.haarAddCircle
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  rcases hρ0.eq_or_lt with rfl | hρ
  · exact (eLpNorm_le_eLpNorm_of_exponent_le (le_max_left _ 1)).trans
      (eLpNorm_poissonDilation_zero_le hf hp' (zero_lt_one.trans_le (le_max_right _ _)).ne')
  rcases hρ1.eq_or_lt with rfl | hρ1'
  · rw [Real.one_rpow, one_mul, sub_le_sub_iff_right] at hq
    rw [poissonDilation_one]
    exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hq)
  -- Write `ρ = exp (-T)`. The exponent `q` is at most the extremal one.
  obtain ⟨T, hT, rfl⟩ : ∃ T, 0 < T ∧ Real.exp (-T) = ρ :=
    ⟨-Real.log ρ, neg_pos.mpr (Real.log_neg hρ hρ1'), by rw [neg_neg, Real.exp_log hρ]⟩
  have hqT : q ≤ 1 + (p - 1) * Real.exp (2 * c * T) := by
    have hexp : Real.exp (-T) ^ (2 * c) * Real.exp (2 * c * T) = 1 := by
      rw [← Real.exp_mul, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    have := mul_le_mul_of_nonneg_right hq (Real.exp_pos (2 * c * T)).le
    rw [mul_right_comm, hexp, one_mul] at this
    linarith
  refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hqT)).trans ?_
  simpa only [one_mul] using eLpNorm_poissonDilation_le_of_pos_re_sum_fourier (K := 1) hρ0 hρ1 hp'
    (fun s a hpos ↦ by
      simpa only [one_mul] using
        eLpNorm_poissonDilation_exp_le_of_mul_entropy_sq_le h s a hpos hp hT) hf

end LogSobolev

/-- For a strictly positive trigonometric polynomial `f`, if the norms `‖P_exp(-t) f‖_{q(t)}` with
`q(t) = 1 + exp(2ct)` do not exceed their value `‖f‖₂` at `t = 0`, then `f` satisfies the
logarithmic Sobolev inequality with constant `c`. -/
private theorem mul_entropy_sq_le_of_forall_eLpNorm_poissonDilation_le {c : ℝ} (s : Finset ℤ)
    (a : ℤ → ℂ) (hpos : ∀ x : UnitAddCircle, 0 < (∑ n ∈ s, a n * AddCircle.fourier n x).re)
    (h : ∀ t : ℝ, 0 ≤ t →
      eLpNorm (poissonDilation (Real.exp (-t)) fun x : UnitAddCircle ↦
          (∑ n ∈ s, a n * AddCircle.fourier n x).re) (.ofReal (1 + Real.exp (2 * c * t)))
          AddCircle.haarAddCircle ≤
        eLpNorm (fun x : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re) (.ofReal 2)
          AddCircle.haarAddCircle) :
    c * AddCircle.haarAddCircle.entropy
        (fun x : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re ^ 2) ≤
      2 * ∑' n : ℤ, (n.natAbs : ℝ) * ‖AddCircle.fourierCoeff (fun x : UnitAddCircle ↦
        Complex.ofReal (∑ m ∈ s, a m * AddCircle.fourier m x).re) n‖ ^ 2 := by
  set f : UnitAddCircle → ℝ := fun x ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re
  have hf : Continuous f := by fun_prop
  -- The derivative of the logarithmic norm at zero is nonpositive.
  have hq : HasDerivWithinAt (fun t ↦ 1 + Real.exp (2 * c * t)) (2 * c) (Set.Ici 0) 0 := by
    simpa using ((Real.hasDerivAt_exp_mul (2 * c) 0).const_add 1).hasDerivWithinAt
  have hd := s.hasDerivWithinAt_log_lpNorm_poissonDilation_re_sum_fourier a hq (by positivity)
    le_rfl (by simpa using hpos)
  have hmax : IsLocalMaxOn (fun t ↦ Real.log (lpNorm (poissonDilation (Real.exp (-t)) f)
      (.ofReal (1 + Real.exp (2 * c * t))) AddCircle.haarAddCircle)) (Set.Ici 0) 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hρ1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    have hu : Continuous (poissonDilation (Real.exp (-t)) f) := by
      rw [poissonDilation_re_sum_fourier (Real.exp_pos _).le hρ1]
      fun_prop
    simp only [neg_zero, mul_zero, Real.exp_zero, poissonDilation_one, one_add_one_eq_two]
    exact (log_lpNorm_le_log_lpNorm_iff
      (lpNorm_haarAddCircle_pos hu
        (poissonDilation_pos (Real.exp_pos _).le hρ1 hf.integrable_of_compactSpace hpos)
        (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      (lpNorm_haarAddCircle_pos hf hpos (ENNReal.ofReal_pos.mpr two_pos).ne')).mpr (h t ht)
  have hd0 := hmax.hasDerivWithinAt_Ici_nonpos hd
  -- The pairing in this derivative is the Fourier energy of `f`.
  have hsum : Summable fun n : ℤ ↦ (1 + (n.natAbs : ℝ)) *
      ‖AddCircle.fourierCoeff (fun x ↦ (f x : ℂ)) n‖ := by
    simpa only [poissonDilation_one, CircleSobolev.weight_def, Real.rpow_one, Nat.cast_natAbs,
      Int.cast_abs] using s.summable_weight_mul_norm_fourierCoeff_rpow_poissonDilation a hpos
        zero_le_one le_rfl 1 1
  have henergy := tendsto_nhds_unique
    (s.tendsto_integral_sub_poissonDilation_div_mul_re_sum_fourier a hf.integrable_of_compactSpace)
    (ContinuousMap.tendsto_integral_sub_poissonDilation_div_mul_self ⟨f, hf⟩ hsum)
  have hint : 0 < ∫ x, f x ^ 2 ∂AddCircle.haarAddCircle :=
    (hf.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero (.of_compactSpace _)
      (fun x ↦ sq_nonneg _) (x := 0) (pow_pos (hpos 0) 2).ne'
  simp only [neg_zero, mul_zero, Real.exp_zero, poissonDilation_one, one_add_one_eq_two,
    Real.rpow_two, Real.rpow_one, show (2 : ℝ) - 1 = 1 by norm_num] at hd0
  rw [div_le_iff₀ hint, zero_mul, sub_nonpos] at hd0
  simp only [ContinuousMap.coe_mk, mul_comm _ (f _)] at henergy
  rw [henergy] at hd0
  linarith

/-- **Gross's theorem for Poisson dilation.** Let `c` be a real number and `E` a nonzero real
Banach space. The logarithmic Sobolev inequality `c * Ent(f²) ≤ 2 * ∑ |n| ‖f̂ n‖²` holds for the
real parts `f` of all trigonometric polynomials that are strictly positive at every point if and
only if `‖P_ρ f‖_q ≤ ‖f‖_p` for all `f` with values in `E`, whenever `p ≥ 1`, `0 ≤ ρ ≤ 1` and
`ρ ^ (2 * c) * (q - 1) ≤ p - 1`.

The estimate between moments concerns `q > 0`. For `q ≤ 0` the exponent `ENNReal.ofReal q` is zero,
and the left side is zero when `f` is almost everywhere strongly measurable. A function which is
not almost everywhere strongly measurable has `‖f‖_p = ∞`. -/
theorem _root_.Real.forall_mul_entropy_sq_le_iff_forall_eLpNorm_poissonDilation_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] (c : ℝ) :
    (∀ (s : Finset ℤ) (a : ℤ → ℂ),
      (∀ x : UnitAddCircle, 0 < (∑ n ∈ s, a n * AddCircle.fourier n x).re) →
      c * AddCircle.haarAddCircle.entropy
          (fun x : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re ^ 2) ≤
        2 * ∑' n : ℤ, (n.natAbs : ℝ) * ‖AddCircle.fourierCoeff (fun x : UnitAddCircle ↦
          Complex.ofReal (∑ m ∈ s, a m * AddCircle.fourier m x).re) n‖ ^ 2) ↔
    ∀ p q ρ : ℝ, 1 ≤ p → 0 ≤ ρ → ρ ≤ 1 → ρ ^ (2 * c) * (q - 1) ≤ p - 1 →
      ∀ f : UnitAddCircle → E,
        eLpNorm (poissonDilation ρ f) (.ofReal q) AddCircle.haarAddCircle ≤
          eLpNorm f (.ofReal p) AddCircle.haarAddCircle := by
  refine ⟨fun h p q ρ hp hρ0 hρ1 hq f ↦
    eLpNorm_poissonDilation_le_of_mul_entropy_sq_le h hp hρ0 hρ1 hq f, fun h s a hpos ↦
    mul_entropy_sq_le_of_forall_eLpNorm_poissonDilation_le s a hpos fun t ht ↦ ?_⟩
  have hρ1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hq : Real.exp (-t) ^ (2 * c) * (1 + Real.exp (2 * c * t) - 1) ≤ 2 - 1 := by
    rw [add_sub_cancel_left, ← Real.exp_mul, ← Real.exp_add,
      Real.exp_eq_one_iff _ |>.mpr (by ring)]
    norm_num
  simpa only [one_mul] using (eLpNorm_poissonDilation_le_iff_pos_re_sum_fourier (E := E) (K := 1)
    (Real.exp_pos _).le hρ1 (ENNReal.one_le_ofReal.mpr one_le_two)).mp
      (fun f _ ↦ by simpa only [one_mul] using h 2 _ _ one_le_two (Real.exp_pos _).le hρ1 hq f)
      s a hpos

end TauCeti
