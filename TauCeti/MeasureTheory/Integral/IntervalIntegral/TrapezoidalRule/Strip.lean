/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Fourier.Aliasing
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The trapezoidal rule for analytic periodic integrands

Let `f : ℂ → ℂ` be holomorphic on the strip `|Im z| < a`, `a > 0`, with `f (z + 2π) = f z` and
`‖f z‖ ≤ M` there. The `N`-point trapezoidal rule `(2π/N) ∑_{j<N} f(2πj/N)` for `∫_0^{2π} f`,
`N ≥ 1`, then has error at most `4πM/(e^{aN} - 1)`: it converges geometrically in `N`
(`TauCeti.norm_trapezoid_sub_integral_le_of_strip`). For a periodic integrand the rule has the
same value as the composite trapezoidal rule on `[0, 2π]` with `N` subintervals, since the two
endpoint values agree.

The proof compares Fourier coefficients. For every `0 < δ < a`, Cauchy's theorem on a rectangle
moves the coefficient integrals to the lines `Im z = ±δ`, so the `n`-th Fourier coefficient `cₙ`
of `f` on `[0, 2π]` has norm at most `M e^{-|n|δ}`
(`TauCeti.norm_fourierCoeff_le_of_differentiableOn_strip`). These coefficients are summable, and
by aliasing (`TauCeti.hasSum_sampleDFT_and_norm_sub_le`) the rule is `2π ∑_{l ∈ ℤ} c_{lN}`, while
the integral is `2π c₀`. The error is therefore at most
`2π ∑_{l ≠ 0} M e^{-|l|Nδ} = 4πM/(e^{δN} - 1)`, and letting `δ` tend to `a` gives the bound.

## Main results

* `TauCeti.norm_trapezoid_sub_integral_le_of_strip`: the geometric error bound.

## References

* L. N. Trefethen and J. A. C. Weideman, *The exponentially convergent trapezoidal rule*,
  SIAM Review 56 (2014), 385–458, Theorem 3.2 and equations (3.17) and (3.18), pp. 396–397.
-/

public section

open Complex Real Filter Set Topology

namespace TauCeti

/-- The Fourier coefficients on `[0, 2π]` of a `2π`-periodic function holomorphic and bounded by
`M` on the strip `|Im z| < a` satisfy `‖cₙ‖ ≤ M e^{-|n|δ}` for every `0 ≤ δ < a`. -/
private lemma norm_fourierCoeffOn_le_of_strip {f : ℂ → ℂ} {a M δ : ℝ}
    (hf : DifferentiableOn ℂ f {z | |z.im| < a})
    (hper : ∀ z : ℂ, |z.im| < a → f (z + 2 * π) = f z)
    (hM : ∀ z : ℂ, |z.im| < a → ‖f z‖ ≤ M) (hδ : 0 ≤ δ) (hδa : δ < a) (n : ℤ) :
    ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun t : ℝ ↦ f t) n‖ ≤
      M * Real.exp (-(|(n : ℝ)| * δ)) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hsub : {z : ℂ | |z.im| ≤ δ} ⊆ {z | |z.im| < a} := fun z hz ↦ lt_of_le_of_lt hz hδa
  have hp : Function.Periodic (fun t : ℝ ↦ f t) (2 * π) := fun t ↦ by
    simpa using hper t (by simpa using hδ.trans_lt hδa)
  have h := norm_fourierCoeff_le_of_differentiableOn_strip (T := 2 * π) (f := hp.lift) hδ
    (fun x ↦ hp.lift_coe x) (fun z hz ↦ by exact_mod_cast hper z (hsub hz)) (hf.mono hsub)
    (fun z hz ↦ hM z (hsub hz)) n
  rw [fourierCoeff_eq_fourierCoeffOn 0] at h
  simp only [Function.Periodic.lift_coe, zero_add] at h
  have hexp : 2 * π * |(n : ℝ)| * δ / (2 * π) = |(n : ℝ)| * δ := by field_simp
  rwa [hexp] at h

/-- The strip `|Im z| < a` is preconnected. -/
private lemma isPreconnected_strip (a : ℝ) : IsPreconnected {z : ℂ | |z.im| < a} := by
  have hS : {z : ℂ | |z.im| < a} = {z | -a < z.im} ∩ {z | z.im < a} := by
    ext; simp [abs_lt]
  exact hS ▸ ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected

/-- A function holomorphic on the strip `|Im z| < a`, `a > 0`, and `2π`-periodic on `ℝ` is
`2π`-periodic on the whole strip, by the identity theorem. -/
private lemma apply_add_two_pi_eq_of_strip {f : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hf : DifferentiableOn ℂ f {z | |z.im| < a}) (hper : ∀ x : ℝ, f (x + 2 * π) = f x)
    {z : ℂ} (hz : |z.im| < a) : f (z + 2 * π) = f z := by
  have hshift : DifferentiableOn ℂ (fun z ↦ f (z + 2 * π)) {z | |z.im| < a} :=
    hf.comp (by fun_prop) fun z hz ↦ by simpa using hz
  exact hshift.eqOn_of_frequently_ofReal_eq hf
    (isOpen_lt (continuous_abs.comp continuous_im) continuous_const) (isPreconnected_strip a)
    (t₀ := 0) (by simpa using ha) (Frequently.of_forall hper) hz

/-- The `N`-point trapezoidal rule minus the integral over `[0, 2π]` is `2π` times the
difference of the trapezoidal value `sampleDFT N f 0` and the Fourier coefficient `c₀` of `f`. -/
private lemma trapezoid_sub_integral_eq (f : ℂ → ℂ) (N : ℕ) [NeZero N] :
    2 * π / N * ∑ j ∈ Finset.range N, f (2 * π * j / N) - ∫ x in (0 : ℝ)..2 * π, f x =
      2 * π * (sampleDFT N (fun t : ℝ ↦ f t) 0 -
        AddCircle.fourierCoeffOn Real.two_pi_pos (fun t : ℝ ↦ f t) 0) := by
  have hrule : 2 * π / N * ∑ j ∈ Finset.range N, f (2 * π * j / N) =
      2 * π * sampleDFT N (fun t : ℝ ↦ f t) 0 := by
    rw [sampleDFT_def, ZMod.dft_apply]
    simp only [Int.cast_zero, mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]
    rw [ZMod.sum_val_eq_sum_range fun i ↦ f ((2 * π * i / N : ℝ) : ℂ)]
    push_cast
    ring
  have hint : ∫ x in (0 : ℝ)..2 * π, f x =
      2 * π * AddCircle.fourierCoeffOn Real.two_pi_pos (fun t : ℝ ↦ f t) 0 := by
    simp only [AddCircle.fourierCoeffOn_eq_integral, neg_zero, AddCircle.fourier_zero,
      one_smul, sub_zero, Complex.real_smul]
    push_cast
    field_simp
  rw [hrule, hint, mul_sub]

/-- The bound of `TauCeti.norm_trapezoid_sub_integral_le_of_strip` with `a` replaced by any
`δ ∈ (0, a)`. -/
private lemma norm_trapezoid_sub_integral_le_of_lt {f : ℂ → ℂ} {a M δ : ℝ}
    (hf : DifferentiableOn ℂ f {z | |z.im| < a})
    (hper : ∀ z : ℂ, |z.im| < a → f (z + 2 * π) = f z)
    (hM : ∀ z : ℂ, |z.im| < a → ‖f z‖ ≤ M) (hδ : 0 < δ) (hδa : δ < a) {N : ℕ} (hN : 0 < N) :
    ‖2 * π / N * ∑ j ∈ Finset.range N, f (2 * π * j / N) - ∫ x in (0 : ℝ)..2 * π, f x‖ ≤
      4 * π * M / (Real.exp (δ * N) - 1) := by
  have : NeZero N := ⟨hN.ne'⟩
  set c := AddCircle.fourierCoeffOn Real.two_pi_pos fun t : ℝ ↦ f t
  have hc := norm_fourierCoeffOn_le_of_strip hf hper hM hδ.le hδa
  have hexp (k : ℤ) : Real.exp (-(|(k : ℝ)| * δ)) = Real.exp (-δ) ^ k.natAbs := by
    rw [← Real.exp_natCast_mul, Nat.cast_natAbs, Int.cast_abs]
    congr 1
    ring
  have hr0 : 0 ≤ Real.exp (-δ) := (Real.exp_pos _).le
  have hr1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos hδ)
  have hs : Summable fun n ↦ ‖c n‖ :=
    ((summable_pow_natAbs hr0 hr1).mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ (hc n).trans_eq (by rw [hexp])
  have hcont : ContinuousOn (fun t : ℝ ↦ f t) (Icc 0 (2 * π)) :=
    hf.continuousOn.comp continuous_ofReal.continuousOn fun t _ ↦ by
      simpa using hδ.trans hδa
  -- The rule minus `2π c₀` is `2π` times the sum of the aliases `c_{lN}`, `l ≠ 0`.
  have herr :=
    hasSum_ite_sub_hasSum (hasSum_sampleDFT_and_norm_sub_le (N := N) _ hcont hs 0).1 0
  set ρ := Real.exp (-δ) ^ N with hρ
  have hρ0 : 0 ≤ ρ := pow_nonneg hr0 N
  have hρ1 : ρ < 1 := pow_lt_one₀ hr0 hr1 hN.ne'
  have hg : HasSum (fun l : ℤ ↦ M * if l = 0 then (0 : ℝ) else ρ ^ l.natAbs)
      (M * (2 * (ρ * (1 - ρ)⁻¹))) := by
    rw [← tsum_ite_eq_zero_pow_natAbs hρ0 hρ1]
    exact
      (hasSum_ite_sub_hasSum (summable_pow_natAbs hρ0 hρ1).hasSum 0).summable.hasSum.mul_left M
  have hbound := herr.norm_le_of_bounded hg fun l ↦ by
    split_ifs with hl
    · simp
    · refine (hc _).trans_eq ?_
      rw [hexp, zero_add, Int.natAbs_mul, Int.natAbs_natCast, pow_mul']
  rw [trapezoid_sub_integral_eq, norm_mul]
  simp only [zero_mul, add_zero] at hbound
  calc _ ≤ ‖(2 * π : ℂ)‖ * (M * (2 * (ρ * (1 - ρ)⁻¹))) := by gcongr
    _ = 4 * π * M / (Real.exp (δ * N) - 1) := by
      have hE : Real.exp (δ * N) = ρ⁻¹ := by
        rw [hρ, ← Real.exp_natCast_mul, ← Real.exp_neg]
        congr 1
        ring
      have : ρ ≠ 0 := (pow_pos (Real.exp_pos _) N).ne'
      have : 1 - ρ ≠ 0 := sub_ne_zero.2 hρ1.ne'
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, hE]
      field_simp
      ring

/-- **The trapezoidal rule for analytic periodic integrands.** If `f : ℂ → ℂ` is holomorphic and
bounded by `M` on the strip `|Im z| < a`, `a > 0`, and `2π`-periodic on `ℝ`, then for `N ≥ 1` the
`N`-point trapezoidal rule `(2π/N) ∑_{j<N} f(2πj/N)` approximates `∫_0^{2π} f` with error at most
`4πM/(e^{aN} - 1)`. -/
theorem norm_trapezoid_sub_integral_le_of_strip {f : ℂ → ℂ} {a M : ℝ} (ha : 0 < a)
    (hf : DifferentiableOn ℂ f {z | |z.im| < a}) (hper : ∀ x : ℝ, f (x + 2 * π) = f x)
    (hM : ∀ z : ℂ, |z.im| < a → ‖f z‖ ≤ M) {N : ℕ} (hN : 0 < N) :
    ‖2 * π / N * ∑ j ∈ Finset.range N, f (2 * π * j / N) - ∫ x in (0 : ℝ)..2 * π, f x‖ ≤
      4 * π * M / (Real.exp (a * N) - 1) := by
  -- The bound holds with `δ ∈ (0, a)` in place of `a`, and it is continuous in `δ` at `a`.
  have hne : Real.exp (a * N) - 1 ≠ 0 :=
    (sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity))).ne'
  have hden : ContinuousAt (fun δ : ℝ ↦ Real.exp (δ * N) - 1) a := by fun_prop
  have hlim : Tendsto (fun δ : ℝ ↦ 4 * π * M / (Real.exp (δ * N) - 1)) (𝓝[<] a)
      (𝓝 (4 * π * M / (Real.exp (a * N) - 1))) :=
    ((continuousAt_const.div hden hne).tendsto).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT ha) fun δ hδ ↦
    norm_trapezoid_sub_integral_le_of_lt hf
      (fun _ hz ↦ apply_add_two_pi_eq_of_strip ha hf hper hz) hM hδ.1 hδ.2 hN)

end TauCeti
