/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Topology.ContinuousMap.Stopped
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.LocalLimit.ConditionedSum

/-!
# The Łukasiewicz bridge before a time `a < 1`

Let `ν` be a critical offspring law with a finite positive variance `σ²` and span `1`. The
**Łukasiewicz bridge** is the Łukasiewicz path `W 0, …, W n` of a word of `n` independent letters
of law `ν` conditioned on having sum `n - 1`, that is, on `W n = -1`. Up to a cyclic shift this word
is the depth-first word of the Bienaymé–Galton–Watson tree conditioned to have `n` vertices
(`MeasureTheory.Measure.map_degrees_sizeConditionedLaw`).

Let `X n` be the linear interpolation of `W j / (σ √n)` at the times `j / n`. This file compares the
path `X n` stopped at a fixed time `a < 1` under the conditioning with the same path for
independent letters: for every function `F` on `C([0, 1], ℝ)` bounded by `1`, the conditioned mean
of `F (stopAt a (X n))` is close to the free mean of

`F (stopAt a (X n)) p_{1-a}(X n a, 0) / p_1(0, 0)`,

uniformly in `F`, where `p_t(x, y)` is Mathlib's `gaussianPDFReal x t y`. The weight is the density
of the Brownian bridge stopped at `a` with respect to Brownian motion stopped at `a`
(`TauCeti.IsBrownianBridge.map_stopAt_eq_withDensity`). So this reduces the convergence of the
Łukasiewicz bridge before time `a` to the convergence of the free path, Donsker's theorem.

The interpolated path on `[0, a]` is a function of `W 0, …, W ⌈n a⌉`, and the density of these
values is a function of `W ⌈n a⌉`. The value at `⌊n a⌋` does not suffice when `n a` is not an
integer. In the limit `W ⌈n a⌉ / (σ √n)` can be replaced by `X n a`: their distance is at most one
step divided by `σ √n`, whose mean tends to `0`.

## Main results

* `TauCeti.Probability.eventually_abs_integral_stopAt_lukasiewiczPath_sub_le_ceil`: the comparison
  with the weight at the grid value `W ⌈n a⌉ / (σ √n)`.
* `TauCeti.Probability.eventually_abs_integral_stopAt_lukasiewiczPath_sub_le`: the comparison with
  the weight at `X n a`.

## References

* T. M. Liggett, *An invariance principle for conditioned sums of independent random variables*,
  J. Math. Mech. **18** (1968), 559–570.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real unitInterval
open scoped NNReal Topology

namespace TauCeti.Probability

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- The steps `k - 1` of the Łukasiewicz path of a critical offspring law of positive variance and
span `1` have maximal span one: such a law charges `0`, so a common divisor of the differences of
its atoms divides the atoms. -/
private theorem hasMaximalSpanOne_map_sub_one (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (hspan : ν.offspringSpan = 1) :
    (ν.map fun k : ℕ ↦ (k : ℤ) - 1).HasMaximalSpanOne := by
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) ν := .of_integral_ne_zero (by simp [hmean])
  -- If `ν {0} = 0` then `k ≥ 1` almost surely, and the mean `1` forces `k = 1` almost surely.
  have h0 : ν {0} ≠ 0 := by
    intro h0
    have hpos : 0 ≤ᵐ[ν] fun k : ℕ ↦ (k : ℝ) - 1 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with k hk
      exact sub_nonneg.2 (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hk))
    have hzero : ∫ k : ℕ, ((k : ℝ) - 1) ∂ν = 0 := by
      rw [integral_sub hint (integrable_const 1), hmean]
      simp
    have hae : (fun k : ℕ ↦ (k : ℝ)) =ᵐ[ν] fun _ ↦ 1 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hpos
        (hint.sub (integrable_const 1))).1 hzero] with k hk
      exact sub_eq_zero.1 hk
    rw [variance_congr hae, variance_eq_integral aemeasurable_const] at hvar
    simp at hvar
  refine Measure.hasMaximalSpanOne_iff.2 fun b h hh hnull ↦ ?_
  rw [Measure.map_apply .of_discrete .of_discrete] at hnull
  have hatom {k : ℕ} (hk : ν {k} ≠ 0) : (h : ℤ) ∣ (k : ℤ) - 1 - b := by
    by_contra hdvd
    exact hk (measure_mono_null (Set.singleton_subset_iff.2 hdvd) hnull)
  have hdvd : h ∣ ν.offspringSpan := Measure.dvd_offspringSpan_iff.2 fun k hk ↦
    Int.natCast_dvd_natCast.1 (by simpa using dvd_sub (hatom hk) (hatom h0))
  rw [hspan, Nat.dvd_one] at hdvd
  omega

/-- Between two grid points `j ≤ k ≤ j + 1` the Łukasiewicz path of `n` independent letters moves by
at most `∫ |k - 1| dν` in mean. -/
private theorem integrable_abs_lukasiewiczPath_sub_and_integral_le
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) {n j k : ℕ} (hjk : j ≤ k) (hkj : k ≤ j + 1) :
    Integrable (fun x : Fin n → ℕ ↦ |((List.ofFn x).lukasiewiczPath k : ℝ) -
        (List.ofFn x).lukasiewiczPath j|) (Measure.pi fun _ : Fin n ↦ ν) ∧
      ∫ x : Fin n → ℕ, |((List.ofFn x).lukasiewiczPath k : ℝ) -
        (List.ofFn x).lukasiewiczPath j| ∂Measure.pi (fun _ : Fin n ↦ ν) ≤
        ∫ k : ℕ, |(k : ℝ) - 1| ∂ν := by
  rcases hjk.eq_or_lt with rfl | hlt
  · simpa using integral_nonneg fun _ ↦ abs_nonneg _
  obtain rfl : k = j + 1 := hkj.antisymm hlt
  rcases le_or_gt n j with hjn | hkn
  · -- The path is constant from time `n` on.
    have hlt' (i : Fin n) : (i : ℕ) < j ∧ (i : ℕ) < j + 1 := by omega
    simpa [List.lukasiewiczPath_ofFn, hlt'] using integral_nonneg fun _ ↦ abs_nonneg _
  have hstep (x : Fin n → ℕ) : ((List.ofFn x).lukasiewiczPath (j + 1) : ℝ) -
      (List.ofFn x).lukasiewiczPath j = (x ⟨j, hkn⟩ : ℝ) - 1 := by
    rw [List.lukasiewiczPath_succ (by simpa using hkn)]
    simp
  have heval := measurePreserving_eval (fun _ : Fin n ↦ ν) ⟨j, hkn⟩
  simp only [hstep]
  exact ⟨(heval.integrable_comp .of_discrete).2 (hint.sub (integrable_const 1)).abs,
    (heval.hasLaw.integral_comp (f := fun k : ℕ ↦ |(k : ℝ) - 1|) .of_discrete).le⟩

/-- For an `L`-Lipschitz weight `D`, replacing the grid value of the path at `⌈n a⌉` by
the value at `a` of the interpolation costs at most `L ∫ |k - 1| dν / c` in mean, where `c` is the
scale of the path. -/
private theorem abs_integral_mul_lukasiewiczPath_sub_le
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) {n : ℕ} {a : I} {c : ℝ} (hc : 0 ≤ c)
    {D : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L D)
    {G : (Fin n → ℕ) → ℝ} (hG : ∀ x, |G x| ≤ 1) :
    |∫ x, G x * D ((List.ofFn x).lukasiewiczPath ⌈(n : ℝ) * a⌉₊ / c)
          ∂Measure.pi (fun _ : Fin n ↦ ν) -
        ∫ x, G x * D (interpolate n (fun j ↦ (List.ofFn x).lukasiewiczPath j / c) a)
          ∂Measure.pi (fun _ : Fin n ↦ ν)| ≤ L * ((∫ k : ℕ, |(k : ℝ) - 1| ∂ν) / c) := by
  obtain ⟨hWint, hW⟩ := integrable_abs_lukasiewiczPath_sub_and_integral_le (n := n) hint
    (Nat.floor_le_ceil ((n : ℝ) * a)) (Nat.ceil_le_floor_add_one _)
  set g₁ : (Fin n → ℕ) → ℝ := fun x ↦
    G x * D ((List.ofFn x).lukasiewiczPath ⌈(n : ℝ) * a⌉₊ / c)
  set g₂ : (Fin n → ℕ) → ℝ := fun x ↦
    G x * D (interpolate n (fun j ↦ (List.ofFn x).lukasiewiczPath j / c) a)
  have hbound (x : Fin n → ℕ) : ‖(g₁ - g₂) x‖ ≤
      L * (|((List.ofFn x).lukasiewiczPath ⌈(n : ℝ) * a⌉₊ : ℝ) -
        (List.ofFn x).lukasiewiczPath ⌊(n : ℝ) * a⌋₊| / c) := by
    rw [Pi.sub_apply, ← mul_sub, norm_mul]
    refine (mul_le_mul (hG x) (hL.norm_sub_le _ _) (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul, Real.norm_eq_abs, abs_sub_comm]
    refine mul_le_mul_of_nonneg_left ((abs_interpolate_apply_sub_ceil_le _ _ _).trans_eq ?_)
      L.coe_nonneg
    rw [← sub_div, abs_div, abs_of_nonneg hc]
  have hdom := (hWint.div_const c).const_mul (L : ℝ)
  have hdiff : Integrable (g₁ - g₂) (Measure.pi fun _ : Fin n ↦ ν) :=
    hdom.mono' .of_discrete (.of_forall hbound)
  by_cases h₁ : Integrable g₁ (Measure.pi fun _ : Fin n ↦ ν)
  · have h₂ : Integrable g₂ (Measure.pi fun _ : Fin n ↦ ν) := by simpa using h₁.sub hdiff
    rw [← integral_sub h₁ h₂, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hdom (.of_forall hbound)).trans ?_
    rw [integral_const_mul, integral_div]
    gcongr
  · have h₂ : ¬Integrable g₂ (Measure.pi fun _ : Fin n ↦ ν) := fun h₂ ↦
      h₁ (by simpa using hdiff.add h₂)
    rw [integral_undef h₁, integral_undef h₂, sub_zero, abs_zero]
    have := integral_nonneg (μ := ν) fun k : ℕ ↦ abs_nonneg ((k : ℝ) - 1)
    positivity

/-- **The Łukasiewicz bridge before time `a < 1`, with the density at a grid point.** Let `ν` be a
probability measure on `ℕ` of mean `1`, finite variance `σ² > 0` and span `1`, and let
`W x j` be the Łukasiewicz path of the word `x` of length `n` at time `j`, divided by `σ √n`. For
large `n`, for every `F` with `|F| ≤ 1`, the mean of `F` at the interpolated path stopped at `a`,
for independent letters conditioned on having sum `n - 1`, differs by at most `ε` from its mean for
independent letters weighted by `p_{1-a}(W x ⌈n a⌉, 0) / p_1(0, 0)`, where `p_t(x, y)` is
`gaussianPDFReal x t y`. A variance `Var[·; ν]` that is infinite is `0` by convention, so `hvar`
contains the finiteness. No measurability of `F` is needed, since the words are countably many. -/
theorem eventually_abs_integral_stopAt_lukasiewiczPath_sub_le_ceil (hmean : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (hspan : ν.offspringSpan = 1) {a : I}
    (ha : (a : ℝ) < 1) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ F : C(I, ℝ) → ℝ, (∀ f, |F f| ≤ 1) →
      let W : (Fin n → ℕ) → ℕ → ℝ := fun x j ↦
        (List.ofFn x).lukasiewiczPath j / (√(Var[fun k : ℕ ↦ (k : ℝ); ν]) * √(n : ℝ))
      |∫ x, F (stopAt a (interpolate n (W x)))
          ∂(Measure.pi fun _ : Fin n ↦ ν)[|{x | ∑ i, x i + 1 = n}] -
        ∫ x, F (stopAt a (interpolate n (W x))) *
          (gaussianPDFReal (W x ⌈(n : ℝ) * a⌉₊) (1 - (a : ℝ)).toNNReal 0 / gaussianPDFReal 0 1 0)
          ∂Measure.pi fun _ : Fin n ↦ ν| ≤ ε := by
  have hL2 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν := memLp_two_of_variance_ne_zero .of_discrete hvar.ne'
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) ν := hL2.integrable one_le_two
  have hmean' : ∫ k : ℕ, (k : ℝ) ∂ν = 1 := by
    rw [Measure.offspringMean_eq_ofReal_integral hint] at hmean
    simpa using hmean
  have hstep : ∫ k : ℕ, (((k : ℤ) - 1 : ℤ) : ℝ) ∂ν = 0 := by
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    rw [integral_sub hint (integrable_const 1), hmean']
    simp
  have hstepvar : Var[fun k : ℕ ↦ (((k : ℤ) - 1 : ℤ) : ℝ); ν] = Var[fun k : ℕ ↦ (k : ℝ); ν] := by
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    exact variance_sub_const .of_discrete 1
  have hceil : Tendsto (fun n : ℕ ↦ (⌈(n : ℝ) * a⌉₊ : ℝ) / n) atTop (𝓝 a) := by
    simp_rw [mul_comm _ (a : ℝ)]
    exact (tendsto_nat_ceil_mul_div_atTop a.property.1).comp tendsto_natCast_atTop_atTop
  have hend : Tendsto (fun n : ℕ ↦ (((-1 : ℤ) : ℝ) - n * ∫ k : ℕ, (((k : ℤ) - 1 : ℤ) : ℝ) ∂ν) /
      √(n : ℝ)) atTop (𝓝 0) := by
    simp only [hstep, mul_zero, sub_zero]
    exact (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  have hcmp := eventually_abs_integral_cond_sum_eq_sub_le
    (hasMaximalSpanOne_map_sub_one hmean' hvar hspan) .of_discrete
    (by simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one, Pi.sub_def] using
      hL2.sub (memLp_const (1 : ℝ))) ha hceil hend
  simp only [hstep, hstepvar, mul_zero, sub_zero] at hcmp
  intro ε hε
  filter_upwards [hcmp ε hε] with n hn F hF W
  -- The path stopped at `a` depends only on the first `⌈n a⌉` letters.
  have hdep : DependsOn (fun x ↦ F (stopAt a (interpolate n (W x))))
      {i : Fin n | (i : ℕ) < ⌈(n : ℝ) * a⌉₊} :=
    fun x x' hx ↦ congrArg F <| stopAt_interpolate_congr fun j hj ↦ by
      simp only [W, List.lukasiewiczPath_ofFn]
      rw [Finset.sum_congr rfl fun i hi ↦ by
        rw [hx i ((Finset.mem_filter_univ i).1 hi |>.trans_le hj)]]
  have hevent : {x : Fin n → ℕ | ∑ i, ((x i : ℤ) - 1) = -1} = {x | ∑ i, x i + 1 = n} := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Nat.cast_sum]
    omega
  have hratio (w : ℝ) := gaussianPDFReal_toNNReal_mul_div hvar (1 - (a : ℝ)) 1 (w / √(n : ℝ)) 0 0 0
  simp only [one_mul, zero_div, Real.toNNReal_one, div_div, mul_comm √(n : ℝ)] at hratio
  have h := hn _ .of_discrete (fun x ↦ hF (stopAt a (interpolate n (W x)))) hdep
  simpa only [hevent, hratio, ← Int.cast_sum, ← List.lukasiewiczPath_ofFn] using h

/-- **The Łukasiewicz bridge before time `a < 1`.** Let `ν` be a probability measure on `ℕ` of mean
`1`, finite variance `σ² > 0` and span `1`, and let `X x` be the linear interpolation of the
Łukasiewicz path of the word `x` of length `n`, divided by `σ √n` and run at speed `n`. For large
`n`, for every `F` with `|F| ≤ 1`, the mean of `F (stopAt a (X x))` for independent letters
conditioned on having sum `n - 1` differs by at most `ε` from its mean for independent letters
weighted by `p_{1-a}(X x a, 0) / p_1(0, 0)`, where `p_t(x, y)` is `gaussianPDFReal x t y`. This
weight is the density of `TauCeti.IsBrownianBridge.map_stopAt_eq_withDensity`. -/
theorem eventually_abs_integral_stopAt_lukasiewiczPath_sub_le (hmean : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (hspan : ν.offspringSpan = 1) {a : I}
    (ha : (a : ℝ) < 1) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ F : C(I, ℝ) → ℝ, (∀ f, |F f| ≤ 1) →
      let X : (Fin n → ℕ) → C(I, ℝ) := fun x ↦ interpolate n fun j ↦
        (List.ofFn x).lukasiewiczPath j / (√(Var[fun k : ℕ ↦ (k : ℝ); ν]) * √(n : ℝ))
      |∫ x, F (stopAt a (X x)) ∂(Measure.pi fun _ : Fin n ↦ ν)[|{x | ∑ i, x i + 1 = n}] -
        ∫ x, F (stopAt a (X x)) *
          (gaussianPDFReal (X x a) (1 - (a : ℝ)).toNNReal 0 / gaussianPDFReal 0 1 0)
          ∂Measure.pi fun _ : Fin n ↦ ν| ≤ ε := by
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) ν :=
    (memLp_two_of_variance_ne_zero .of_discrete hvar.ne').integrable one_le_two
  have hceil := eventually_abs_integral_stopAt_lukasiewiczPath_sub_le_ceil hmean hvar hspan ha
  have hs : 0 < √(Var[fun k : ℕ ↦ (k : ℝ); ν]) := sqrt_pos.2 hvar
  set s := √(Var[fun k : ℕ ↦ (k : ℝ); ν])
  set V := (1 - (a : ℝ)).toNNReal
  set g₀ := gaussianPDFReal 0 1 0
  -- The density of the limit, as a function of the position, is Lipschitz.
  set D : ℝ → ℝ := fun x ↦ gaussianPDFReal x V 0 / g₀
  obtain ⟨L, hL⟩ : ∃ L, LipschitzWith L D := by
    have h := (lipschitzWith_smul g₀⁻¹).comp (lipschitzWith_gaussianPDFReal 0 V)
    simp only [Function.comp_def, gaussianPDFReal_comm 0 V, smul_eq_mul, inv_mul_eq_div] at h
    exact ⟨_, h⟩
  have hsmall : Tendsto (fun n : ℕ ↦ L * ((∫ k : ℕ, |(k : ℝ) - 1| ∂ν) / (s * √(n : ℝ)))) atTop
      (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ s * √(n : ℝ)) atTop atTop :=
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hs
    simpa using (h.const_div_atTop (∫ k : ℕ, |(k : ℝ) - 1| ∂ν)).const_mul (L : ℝ)
  intro ε hε
  filter_upwards [hceil (ε / 2) (half_pos hε), hsmall.eventually_le_const (half_pos hε),
    eventually_gt_atTop 0] with n hn hnL hn0 F hF X
  have hc : 0 < s * √(n : ℝ) := mul_pos hs (sqrt_pos.2 (Nat.cast_pos.2 hn0))
  exact (abs_sub_le _ _ _).trans ((add_le_add (hn F hF) ((abs_integral_mul_lukasiewiczPath_sub_le
    hint hc.le hL fun x ↦ hF (stopAt a (X x))).trans hnL)).trans_eq (add_halves ε))

end TauCeti.Probability
