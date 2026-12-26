/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The moment formula for the pointwise Hilbert transform

If the principal value `H f (x) = L` exists and `t ↦ tᵐ f(t)` is integrable for every `m < n`,
then the principal value of `t ↦ tⁿ f(t)` at `x` exists and

`H(tⁿ f)(x) = xⁿ L - π⁻¹ ∑_{k < n} xᵏ ∫ t^{n-1-k} f(t) dt`.

The integrability of `tⁿ f` itself is not needed. For `n = 1` this rests on the identity of
truncations `H^{(ε)}(t f)(x) = x H^{(ε)} f (x) - π⁻¹ ∫_{|x - t| > ε} f`, obtained from
`t / (x - t) = x / (x - t) - 1`, and on the convergence of the integrals of `f` over the
truncation sets to `∫ f`; the general case follows by induction.

## Main results

* `TauCeti.tendsto_setIntegral_lt_abs_sub`: for integrable `f`, the integrals of `f` over
  `{y | ε < |x - y|}` tend to `∫ f` as `ε → 0⁺`.
* `TauCeti.hilbertTruncated_id_smul`: the truncations of `t ↦ t • f t`, for `f` integrable on
  the truncation set.
* `TauCeti.HasHilbertTransformAt.pow_smul`: the moment formula for `f : ℝ → E`.
* `TauCeti.HasHilbertTransformAt.pow_mul`: the moment formula for `f : ℝ → ℂ`, with complex
  powers of `t`.

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, (4.111), p. 160,
  and (4.113), p. 161.
* B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>), file
  `SFIT/Hilbert/Basic/PrincipalValue.lean` (`tendsto_setIntegral_lt_abs_sub`,
  `hilbertTruncated_smul_id`, `HasHilbertTransformAt.smul_id`,
  `HasHilbertTransformAt.pow_smul`), from which the proofs here are adapted.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {L : E} {x : ℝ}

/-- For integrable `f`, the integrals of `f` over the truncation sets `{y | ε < |x - y|}` tend to
`∫ f` as `ε → 0⁺`. -/
theorem tendsto_setIntegral_lt_abs_sub (hf : Integrable f) (x : ℝ) :
    Tendsto (fun ε ↦ ∫ y in {y : ℝ | ε < |x - y|}, f y) (𝓝[>] 0) (𝓝 (∫ y, f y)) := by
  have hS (ε : ℝ) : MeasurableSet {y : ℝ | ε < |x - y|} :=
    measurableSet_lt measurable_const (by fun_prop)
  simp only [← integral_indicator (hS _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
    (.of_forall fun ε ↦ hf.aestronglyMeasurable.indicator (hS ε))
    (.of_forall fun ε ↦ .of_forall fun y ↦ norm_indicator_le_norm_self _ _) hf.norm ?_
  -- Off the null set `{x}`, the indicator is eventually `1` as `ε → 0⁺`.
  filter_upwards [Measure.ae_ne volume x] with y hy
  have hpos : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hy))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hpos)] with ε hε
  exact (indicator_of_mem (show y ∈ {y : ℝ | ε < |x - y|} from hε) f).symm

/-- The truncations of `t ↦ t • f t`: for `ε > 0` and `f` integrable on `{y | ε < |x - y|}`,
`H^{(ε)}(t f)(x) = x H^{(ε)} f (x) - π⁻¹ ∫_{|x - t| > ε} f`. -/
theorem hilbertTruncated_id_smul {ε : ℝ} (hf : IntegrableOn f {y : ℝ | ε < |x - y|})
    (hε : 0 < ε) :
    hilbertTruncated (fun t ↦ t • f t) ε x =
      x • hilbertTruncated f ε x - Real.pi⁻¹ • ∫ y in {y : ℝ | ε < |x - y|}, f y := by
  have hS : MeasurableSet {y : ℝ | ε < |x - y|} := measurableSet_lt measurable_const (by fun_prop)
  -- On the truncation set the kernel `(x - y)⁻¹` is bounded by `ε⁻¹`.
  have h₀ : IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|} :=
    hf.bdd_smul ε⁻¹ (by fun_prop : Measurable fun y : ℝ ↦ (x - y)⁻¹).aestronglyMeasurable
      (ae_restrict_of_forall_mem hS fun y (hy : ε < |x - y|) ↦ by
        rw [norm_inv, Real.norm_eq_abs]
        exact inv_anti₀ hε hy.le)
  have h₁ : IntegrableOn (fun y ↦ x • ((x - y)⁻¹ • f y)) {y : ℝ | ε < |x - y|} := h₀.smul x
  -- On the truncation set, `y / (x - y) = x / (x - y) - 1`.
  have key : ∫ y in {y : ℝ | ε < |x - y|}, (x - y)⁻¹ • y • f y =
      ∫ y in {y : ℝ | ε < |x - y|}, (x • ((x - y)⁻¹ • f y) - f y) := by
    refine setIntegral_congr_fun hS fun y (hy : ε < |x - y|) ↦ ?_
    have hxy : x - y ≠ 0 := abs_pos.1 (hε.trans hy)
    have hc : (x - y)⁻¹ * y = x * (x - y)⁻¹ - 1 := by
      rw [← mul_inv_cancel₀ hxy]
      ring
    rw [smul_smul, smul_smul, hc, sub_smul, one_smul]
  rw [hilbertTruncated_def, hilbertTruncated_def, key, integral_sub h₁ hf,
    integral_smul, smul_sub, smul_comm x Real.pi⁻¹]

/-- **The moment formula** (King (4.113)). If `t ↦ tᵐ • f t` is integrable for every `m < n`
and `H f (x) = L`, then `H(tⁿ f)(x) = xⁿ L - π⁻¹ ∑_{k < n} xᵏ ∫ t^{n-1-k} f(t) dt`. No
integrability of `tⁿ f` itself is assumed. -/
theorem HasHilbertTransformAt.pow_smul {n : ℕ} (hmom : ∀ m < n, Integrable fun t ↦ t ^ m • f t)
    (h : HasHilbertTransformAt f L x) :
    HasHilbertTransformAt (fun t ↦ t ^ n • f t)
      (x ^ n • L - Real.pi⁻¹ • ∑ k ∈ Finset.range n, x ^ k • ∫ t, t ^ (n - 1 - k) • f t) x := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hn := hmom n n.lt_succ_self
    -- The first moment rule applied to `g t = tⁿ • f t`.
    have hstep : HasHilbertTransformAt (fun t ↦ t • t ^ n • f t)
        (x • (x ^ n • L - Real.pi⁻¹ • ∑ k ∈ Finset.range n, x ^ k • ∫ t, t ^ (n - 1 - k) • f t) -
          Real.pi⁻¹ • ∫ t, t ^ n • f t) x := by
      rw [hasHilbertTransformAt_iff_tendsto] at ih ⊢
      refine (((ih fun m hm ↦ hmom m (hm.trans n.lt_succ_self)).const_smul x).sub
        ((tendsto_setIntegral_lt_abs_sub hn x).const_smul Real.pi⁻¹)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (hilbertTruncated_id_smul hn.integrableOn hε).symm
    have hfun : (fun t : ℝ ↦ t • t ^ n • f t) = fun t ↦ t ^ (n + 1) • f t := by
      funext t
      rw [smul_smul, pow_succ']
    rw [hfun] at hstep
    have hsum : ∑ k ∈ Finset.range (n + 1), x ^ k • ∫ t, t ^ (n + 1 - 1 - k) • f t =
        x • (∑ k ∈ Finset.range n, x ^ k • ∫ t, t ^ (n - 1 - k) • f t) +
          ∫ t, t ^ n • f t := by
      rw [Finset.sum_range_succ', Finset.smul_sum, pow_zero, one_smul, Nat.add_sub_cancel,
        Nat.sub_zero]
      refine congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [smul_smul, pow_succ', Nat.sub_sub, add_comm 1 k]
    convert hstep using 1
    rw [hsum, pow_succ']
    module

/-- **The moment formula** for complex-valued `f` (King (4.111) and (4.113)). If
`t ↦ tᵐ f(t)` is integrable for every `m < n` and `H f (x) = L`, then
`H(tⁿ f)(x) = xⁿ L - π⁻¹ ∑_{k < n} xᵏ ∫ t^{n-1-k} f(t) dt`. No integrability of `tⁿ f` itself is
assumed. -/
theorem HasHilbertTransformAt.pow_mul {f : ℝ → ℂ} {n : ℕ}
    (hmom : ∀ m < n, Integrable fun t : ℝ ↦ (t : ℂ) ^ m * f t) {x : ℝ} {L : ℂ}
    (h : HasHilbertTransformAt f L x) :
    HasHilbertTransformAt (fun t : ℝ ↦ (t : ℂ) ^ n * f t)
      ((x : ℂ) ^ n * L - (Real.pi : ℂ)⁻¹ * ∑ k ∈ Finset.range n,
        (x : ℂ) ^ k * ∫ t : ℝ, (t : ℂ) ^ (n - 1 - k) * f t) x := by
  have hsmul (m : ℕ) (t : ℝ) (z : ℂ) : (t : ℂ) ^ m * z = t ^ m • z := by
    rw [Complex.real_smul, Complex.ofReal_pow]
  simp only [hsmul] at hmom ⊢
  convert h.pow_smul hmom using 2
  simp only [← Complex.ofReal_inv, Complex.real_smul]

end TauCeti
