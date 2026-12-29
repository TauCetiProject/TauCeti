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
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.AddCircle.RealPart
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Gross's theorem for Poisson dilation on the circle

For a real number `c`, the logarithmic Sobolev inequality with constant `c`

`c * Ent(f²) ≤ 2 * ∑ |n| ‖f̂ n‖²`

for strictly positive real trigonometric polynomials `f` is equivalent to hypercontractivity of
Poisson dilation at rate `c`: the estimate `‖P_ρ f‖_q ≤ ‖f‖_p` for all exponents `p ≥ 1` and `q`
and all radii `0 ≤ ρ ≤ 1` with `ρ ^ (2 * c) * (q - 1) ≤ p - 1`
(`TauCeti.forall_mul_entropy_sq_le_iff_forall_eLpNorm_poissonDilation_le`). The data `f` in the
second statement take values in any fixed nonzero real Banach space. The implication from the
logarithmic Sobolev inequality holds in every real normed space
(`TauCeti.eLpNorm_poissonDilation_le_of_mul_entropy_sq_le`).

The equivalence concerns a given constant `c` and does not assert the inequality for any
particular one. Weissler's theorem is the inequality with `c = 1`, for which the condition on the
exponents reads `ρ² (q - 1) ≤ p - 1`.

Along `q(t) = 1 + (p - 1) exp(2ct)`, the logarithm of `‖P_exp(-t) f‖_{q(t)}` grows at most at a
rate controlled by `c * Ent(v²) - 2 * ∑ |n| ‖v̂ n‖²` with `v = (P_exp(-t) f) ^ (q(t) / 2)`
(`Finset.exists_log_lpNorm_poissonDilation_sub_div_le`). The power `v` is no longer a
trigonometric polynomial, but its Fourier series converges absolutely, so the inequality passes to
`v` from the partial sums of this series. Conversely, for `p = 2` the derivative of the logarithm
at `t = 0` is a positive multiple of `c * Ent(f²) - 2 * ∑ |n| ‖f̂ n‖²`, and it is nonpositive if
the norms do not exceed their initial value.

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

/-- Taking the real part of a partial Fourier sum of a real function does not increase the
modulus of any Fourier coefficient of the function. -/
private theorem norm_fourierCoeff_re_sum_fourierCoeff_le (v : UnitAddCircle → ℝ)
    (s : Finset ℤ) (n : ℤ) :
    ‖AddCircle.fourierCoeff (fun x : UnitAddCircle ↦ Complex.ofReal
      (∑ m ∈ s, AddCircle.fourierCoeff (fun y ↦ (v y : ℂ)) m * AddCircle.fourier m x).re) n‖ ≤
      ‖AddCircle.fourierCoeff (fun y ↦ (v y : ℂ)) n‖ := by
  set b := AddCircle.fourierCoeff (fun y ↦ (v y : ℂ))
  have hb : AddCircle.fourierCoeff (fun x : UnitAddCircle ↦ ∑ m ∈ s, b m * AddCircle.fourier m x) =
      (s : Set ℤ).indicator b := by
    simpa only [smul_eq_mul, mul_comm] using fourierCoeff_sum_fourier_smul s b
  have hneg : ‖b (-n)‖ = ‖b n‖ :=
    (congrArg norm (fourierCoeff_ofReal_neg v n)).trans (RCLike.norm_conj _)
  rw [fourierCoeff_ofReal_re (by fun_prop : Continuous _).integrable_of_compactSpace, hb, norm_mul,
    norm_inv, RCLike.norm_ofNat, inv_mul_le_iff₀ two_pos, two_mul]
  refine (norm_add_le _ _).trans (add_le_add (norm_indicator_le_norm_self b n) ?_)
  rw [RCLike.norm_conj, ← hneg]
  exact norm_indicator_le_norm_self b (-n)

/-- For strictly positive continuous functions, comparing logarithms of moment norms with nonzero
exponents is comparing the norms. -/
private theorem log_lpNorm_le_log_lpNorm_iff {f g : UnitAddCircle → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hf0 : ∀ x, 0 < f x) (hg0 : ∀ x, 0 < g x) {p q : ℝ≥0∞} (hp : p ≠ 0)
    (hq : q ≠ 0) :
    Real.log (lpNorm f p AddCircle.haarAddCircle) ≤ Real.log (lpNorm g q AddCircle.haarAddCircle) ↔
      eLpNorm f p AddCircle.haarAddCircle ≤ eLpNorm g q AddCircle.haarAddCircle := by
  have hmem {k : UnitAddCircle → ℝ} (hk : Continuous k) (r : ℝ≥0∞) :
      MemLp k r AddCircle.haarAddCircle := hk.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hpos {k : UnitAddCircle → ℝ} (hk : Continuous k) (hk0 : ∀ x, 0 < k x) {r : ℝ≥0∞}
      (hr : r ≠ 0) : 0 < lpNorm k r AddCircle.haarAddCircle := by
    refine lpNorm_nonneg.lt_of_ne' fun h ↦ ?_
    obtain ⟨x, hx⟩ := ((lpNorm_eq_zero (hmem hk r) hr).mp h).exists
    exact (hk0 x).ne' hx
  rw [Real.log_le_log_iff (hpos hf hf0 hp) (hpos hg hg0 hq), ← ofReal_lpNorm (hmem hf p),
    ← ofReal_lpNorm (hmem hg q), ENNReal.ofReal_le_ofReal_iff lpNorm_nonneg]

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

/-- A logarithmic Sobolev inequality for strictly positive trigonometric polynomials passes to
strictly positive continuous functions whose Fourier series converges absolutely and whose
Fourier energy is finite. -/
private theorem mul_entropy_sq_le_of_pos_re_sum_fourier
    (v : C(UnitAddCircle, ℝ)) (hv : ∀ x, 0 < v x)
    (hF : Summable fun n ↦ ‖AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) n‖)
    (hE : Summable fun n : ℤ ↦
      (n.natAbs : ℝ) * ‖AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) n‖ ^ 2) :
    c * AddCircle.haarAddCircle.entropy (fun x ↦ v x ^ 2) ≤
      2 * ∑' n : ℤ, (n.natAbs : ℝ) * ‖AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) n‖ ^ 2 := by
  let V : C(UnitAddCircle, ℂ) := ⟨fun x ↦ (v x : ℂ), v.continuous.ofReal⟩
  set b := AddCircle.fourierCoeff (fun x ↦ (v x : ℂ))
  let S (s : Finset ℤ) (x : UnitAddCircle) : ℝ := (∑ n ∈ s, b n * AddCircle.fourier n x).re
  have hV : HasSum (fun n ↦ b n • AddCircle.fourier n) V :=
    AddCircle.hasSum_fourier_series_of_summable (f := V) hF.of_norm
  -- The partial sums converge uniformly, so they are eventually strictly positive.
  have hpos : ∀ᶠ s in atTop, ∀ x, 0 < S s x := by
    have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hV.eventually (ContinuousMap.eventually_mapsTo isCompact_univ hU
      fun x _ ↦ by simpa [V] using hv x)] with s hs x
    simpa [S] using hs (Set.mem_univ x)
  have hlim (x : UnitAddCircle) : Tendsto (fun s ↦ S s x ^ 2) atTop (𝓝 (v x ^ 2)) := by
    have hx := AddCircle.hasSum_fourier_series_apply_of_summable (f := V) hF.of_norm x
    exact ((Complex.continuous_re.tendsto _).comp hx).pow 2
  have hbound (s : Finset ℤ) (x : UnitAddCircle) : S s x ^ 2 ≤ (∑' n, ‖b n‖) ^ 2 := by
    refine sq_le_sq' (neg_le_of_abs_le ?_) (le_of_abs_le ?_) <;>
    · refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      simpa only [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one] using
        hF.sum_le_tsum s fun _ _ ↦ norm_nonneg _
  have hent : Tendsto (fun s ↦ AddCircle.haarAddCircle.entropy fun x ↦ S s x ^ 2) atTop
      (𝓝 (AddCircle.haarAddCircle.entropy fun x ↦ v x ^ 2)) :=
    Measure.tendsto_entropy_of_dominated (fun _ ↦ (∑' n, ‖b n‖) ^ 2)
      (.of_forall fun s ↦ (by fun_prop : Continuous fun x ↦ S s x ^ 2).aestronglyMeasurable)
      (.of_forall fun s ↦ .of_forall fun x ↦ sq_nonneg _)
      (.of_forall fun s ↦ .of_forall fun x ↦ hbound s x)
      (integrable_const _) (integrable_const _) (.of_forall hlim)
  refine le_of_tendsto (hent.const_mul c) ?_
  filter_upwards [hpos] with s hs
  refine (h s b hs).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have hle (n : ℤ) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_fourierCoeff_re_sum_fourierCoeff_le v s n) 2) (Nat.cast_nonneg (α := ℝ) n.natAbs)
  exact (hE.of_nonneg_of_le (fun n ↦ by positivity) hle).tsum_le_tsum hle hE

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
  have hv := mul_entropy_sq_le_of_pos_re_sum_fourier h v
    (fun x ↦ Real.rpow_pos_of_pos (hut x) _) hF he
  have hq : 0 ≤ q t - 1 := by
    simpa [q] using mul_nonneg (sub_nonneg.mpr hp) (Real.exp_pos (2 * c * t)).le
  have hlog := hle.trans (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hq) (sub_nonpos.mpr hv))
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun x ↦ sq_nonneg _)))
  rw [div_le_iff₀ hT, zero_mul, sub_nonpos] at hlog
  have hqT : 0 < q T := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sub_nonneg.mpr hp) (Real.exp_pos _).le)
  exact (log_lpNorm_le_log_lpNorm_iff (hu T hT) hf
    (poissonDilation_pos (Real.exp_pos _).le (hρ T hT) hf.integrable_of_compactSpace hpos) hpos
    (ENNReal.ofReal_pos.mpr hqT).ne' (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne').mp hlog

/-- **Hypercontractivity from the logarithmic Sobolev inequality.** Suppose that
`c * Ent(f²) ≤ 2 * ∑ |n| ‖f̂ n‖²` for the real parts `f` of all trigonometric polynomials that are
strictly positive at every point. If `p ≥ 1`, `0 ≤ ρ ≤ 1` and
`ρ ^ (2 * c) * (q - 1) ≤ p - 1`, then `‖P_ρ f‖_q ≤ ‖f‖_p` for every almost everywhere strongly
measurable `f` with values in a real normed space. -/
theorem eLpNorm_poissonDilation_le_of_mul_entropy_sq_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {p q ρ : ℝ} (hp : 1 ≤ p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hq : ρ ^ (2 * c) * (q - 1) ≤ p - 1) {f : UnitAddCircle → E}
    (hf : AEStronglyMeasurable f AddCircle.haarAddCircle) :
    eLpNorm (poissonDilation ρ f) (.ofReal q) AddCircle.haarAddCircle ≤
      eLpNorm f (.ofReal p) AddCircle.haarAddCircle := by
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
    exact (log_lpNorm_le_log_lpNorm_iff hu hf
      (poissonDilation_pos (Real.exp_pos _).le hρ1 hf.integrable_of_compactSpace hpos) hpos
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' (ENNReal.ofReal_pos.mpr two_pos).ne').mpr
        (h t ht)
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
only if `‖P_ρ f‖_q ≤ ‖f‖_p` for all almost everywhere strongly measurable `f` with values in `E`,
whenever `p ≥ 1`, `0 ≤ ρ ≤ 1` and `ρ ^ (2 * c) * (q - 1) ≤ p - 1`. -/
theorem forall_mul_entropy_sq_le_iff_forall_eLpNorm_poissonDilation_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] (c : ℝ) :
    (∀ (s : Finset ℤ) (a : ℤ → ℂ),
      (∀ x : UnitAddCircle, 0 < (∑ n ∈ s, a n * AddCircle.fourier n x).re) →
      c * AddCircle.haarAddCircle.entropy
          (fun x : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re ^ 2) ≤
        2 * ∑' n : ℤ, (n.natAbs : ℝ) * ‖AddCircle.fourierCoeff (fun x : UnitAddCircle ↦
          Complex.ofReal (∑ m ∈ s, a m * AddCircle.fourier m x).re) n‖ ^ 2) ↔
    ∀ p q ρ : ℝ, 1 ≤ p → 0 ≤ ρ → ρ ≤ 1 → ρ ^ (2 * c) * (q - 1) ≤ p - 1 →
      ∀ f : UnitAddCircle → E, AEStronglyMeasurable f AddCircle.haarAddCircle →
        eLpNorm (poissonDilation ρ f) (.ofReal q) AddCircle.haarAddCircle ≤
          eLpNorm f (.ofReal p) AddCircle.haarAddCircle := by
  refine ⟨fun h p q ρ hp hρ0 hρ1 hq f hf ↦
    eLpNorm_poissonDilation_le_of_mul_entropy_sq_le h hp hρ0 hρ1 hq hf, fun h s a hpos ↦
    mul_entropy_sq_le_of_forall_eLpNorm_poissonDilation_le s a hpos fun t ht ↦ ?_⟩
  have hρ1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hq : Real.exp (-t) ^ (2 * c) * (1 + Real.exp (2 * c * t) - 1) ≤ 2 - 1 := by
    rw [add_sub_cancel_left, ← Real.exp_mul, ← Real.exp_add,
      Real.exp_eq_one_iff _ |>.mpr (by ring)]
    norm_num
  simpa only [one_mul] using (eLpNorm_poissonDilation_le_iff_pos_re_sum_fourier (E := E) (K := 1)
    (Real.exp_pos _).le hρ1 (ENNReal.one_le_ofReal.mpr one_le_two)).mp
      (fun f hf ↦ by simpa only [one_mul] using h 2 _ _ one_le_two (Real.exp_pos _).le hρ1 hq f hf)
      s a hpos

end TauCeti
