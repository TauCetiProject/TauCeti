/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Algebra.Ring.CyclicDilog.Basic
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Cast.SetInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Asymptotics.Sum.EulerMaclaurin
import TauCeti.Analysis.Complex.RootsOfUnity.SlitPlane
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Distribution
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Holomorphy
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.RadialIntegrand
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ZetaValues

/-!
# Radial asymptotics of the infinite q-Pochhammer product at a root of unity

Let `ζ` be a primitive `n`-th root of unity and let `q = ζ exp (-ε / n)` tend radially to `ζ` as
`ε → 0⁺`. For `x ^ n ∉ [1, ∞)`,

`(x; q)_∞ ^ (-n) = D_ζ(x) (1 - x ^ n) ^ (-n / 2) exp (Li₂(x ^ n) / ε) (1 + O(ε))`,

uniformly for `x` in compact sets. Here `D_ζ(x) = ∏_{k < n} (1 - ζ ^ k x) ^ k` is the cyclic
dilogarithm `TauCeti.cyclicDilog`, `Li₂` is the principal dilogarithm `TauCeti.Polylog.polylog 2`,
and the half power is the principal one, `exp (-(n / 2) Log (1 - x ^ n))`. This is how the cyclic
dilogarithm arises from the Pochhammer products in the Kashaev–Mangazeev–Stroganov identity and in
the asymptotics of Nahm sums at roots of unity.

For the proof, sort the factors by exponent modulo `n`. This writes `(x; q)_∞` as the product over
`r < n` of `(exp (-ε r / n) ζ ^ r x; exp (-ε))_∞`. For each of these the second-order
Euler–Maclaurin formula, applied to `t ↦ -Log (1 - exp (-ε t) w)`, gives

`(exp (-ε a) w; exp (-ε))_∞ = exp (-Li₂(w) / ε + (1 / 2 - a) Log (1 - w) + O(ε))`.

The terms `a = r / n` give the factors `(1 - ζ ^ r x) ^ r` of `D_ζ(x)`, and the distribution
relations of `Li₁` and `Li₂` give the other two factors.

## Main results

* `TauCeti.exists_tprod_one_sub_exp_neg_mul_eq`: the asymptotics of `(exp (-ε a) w; exp (-ε))_∞`
  for `0 ≤ a ≤ 1`, with an error in the exponent that is `O(ε)` uniformly for `w` in a compact
  subset of `ℂ ∖ [1, ∞)`.
* `IsPrimitiveRoot.exists_tprod_one_sub_mul_pow_zpow_neg_eq`: the asymptotics at a primitive `n`-th
  root of unity, with the same uniform error.
* `IsPrimitiveRoot.tendstoUniformlyOn_tprod_one_sub_mul_pow_zpow_neg`,
  `IsPrimitiveRoot.tendsto_tprod_one_sub_mul_pow_zpow_neg`: the resulting limits as `ε → 0⁺`,
  uniformly on compact sets and at a single point.
* `TauCeti.cyclicDilog_eq_exp_sum_log`: where `D_ζ(x) ≠ 0`, it is the exponential of
  `∑_{r < n} r Log (1 - ζ ^ r x)`.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238; arXiv:1812.07690, Lemma 2.1, equation (4), §4.1 and Appendix A, equation (57).
-/

public section

open Filter Finset Set
open scoped Topology

namespace TauCeti

open Polylog

variable {K : Set ℂ} {w : ℂ} {ε : ℝ}

/-! ### The Euler–Maclaurin estimate -/

private theorem exp_neg_mul_mem_Icc {x : ℝ} (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    Real.exp (-ε * x) ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by nlinarith)⟩

private theorem one_sub_exp_neg_mul_mem_slitPlane {x : ℝ} (hw : 1 - w ∈ Complex.slitPlane)
    (hε : 0 ≤ ε) (hx : 0 ≤ x) : 1 - (Real.exp (-ε * x) : ℂ) * w ∈ Complex.slitPlane :=
  Complex.one_sub_ofReal_mul_mem_slitPlane hw (exp_neg_mul_mem_Icc hε hx)

/-- The `i`-th derivative of `x ↦ Li₁(exp (-ε x) w)`. -/
private noncomputable def radialDeriv (w : ℂ) (ε : ℝ) (i : ℕ) (x : ℝ) : ℂ :=
  (-ε : ℂ) ^ i * polylog (1 - i) ((Real.exp (-ε * x) : ℂ) * w)

private theorem radialDeriv_zero (w : ℂ) (ε x : ℝ) :
    radialDeriv w ε 0 x = polylog 1 ((Real.exp (-ε * x) : ℂ) * w) := by
  simp [radialDeriv]

private theorem hasDerivAt_radialDeriv (hw : 1 - w ∈ Complex.slitPlane) (hε : 0 ≤ ε) (i : ℕ)
    {x : ℝ} (hx : 0 ≤ x) : HasDerivAt (radialDeriv w ε i) (radialDeriv w ε (i + 1) x) x := by
  refine ((hasDerivAt_polylog_exp_mul (1 - i)
    (one_sub_exp_neg_mul_mem_slitPlane hw hε hx)).const_mul ((-ε : ℂ) ^ i)).congr_deriv ?_
  simp only [radialDeriv, pow_succ]
  push_cast
  rw [sub_sub]
  ring

private theorem continuousOn_radialDeriv (hw : 1 - w ∈ Complex.slitPlane) (hε : 0 ≤ ε) (i : ℕ) :
    ContinuousOn (radialDeriv w ε i) (Ici 0) :=
  fun _ hx ↦ (hasDerivAt_radialDeriv hw hε i hx).continuousAt.continuousWithinAt

private theorem integral_radialDeriv_zero (w : ℂ) (hε : ε ≠ 0) (N : ℕ) :
    ∫ x in (0 : ℝ)..N, radialDeriv w ε 0 x =
      (polylog 2 w - polylog 2 ((Real.exp (-ε * N) : ℂ) * w)) / ε := by
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  set g : ℝ → ℂ := fun u ↦ polylog 1 ((u : ℂ) * w) / u with hg
  -- `Li₂(s w)` is the integral of `g` over `[0, s]`.
  have hrad {s : ℝ} (hs : s ≠ 0) : IntervalIntegrable g MeasureTheory.volume 0 s ∧
      polylog 2 ((s : ℂ) * w) = ∫ u in (0 : ℝ)..s, g u := by
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
    have hscale : (fun t : ℝ ↦ ((-Real.log t : ℝ) : ℂ) ^ 0 *
        (-Complex.log (1 - t * ((s : ℂ) * w))) / t) = fun t ↦ (s : ℂ) * g (t * s) := by
      ext t
      simp only [hg, pow_zero, one_mul, polylog_one, Complex.ofReal_mul, mul_assoc]
      field_simp
    constructor
    · have h := intervalIntegrable_radialIntegrand 0 ((s : ℂ) * w)
      rw [hscale] at h
      simpa [hs, hs', mul_assoc] using (h.const_mul (s : ℂ)⁻¹).comp_mul_right (c := s⁻¹)
    · have h := polylog_nat_add_two 0 ((s : ℂ) * w)
      rw [hscale, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_right g hs] at h
      simpa [hs'] using h
  have hexp (x : ℝ) : HasDerivAt (fun y ↦ Real.exp (-ε * y)) (Real.exp (-ε * x) * -ε) x := by
    simpa using ((hasDerivAt_id x).const_mul (-ε)).exp
  have hcont : ContinuousOn (fun y ↦ Real.exp (-ε * y)) (uIcc 0 (N : ℝ)) := by fun_prop
  -- Substitute `u = exp (-ε x)`.
  have hsub : ∫ x in (0 : ℝ)..N, (Real.exp (-ε * x) * -ε) • g (Real.exp (-ε * x)) =
      ∫ u in Real.exp (-ε * 0)..Real.exp (-ε * N), g u := by
    rcases hε.lt_or_gt with h | h
    · exact intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := g) hcont
        (fun x _ ↦ hexp x) fun x _ ↦ mul_nonneg (Real.exp_pos _).le (by linarith)
    · exact intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos (g := g) hcont
        (fun x _ ↦ hexp x) fun x _ ↦
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hint (x : ℝ) : (Real.exp (-ε * x) * -ε) • g (Real.exp (-ε * x)) =
      -ε * radialDeriv w ε 0 x := by
    have : (Real.exp (-ε * x) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    rw [radialDeriv_zero, Complex.real_smul, hg]
    push_cast at this ⊢
    field_simp
  obtain ⟨h1, e1⟩ := hrad one_ne_zero
  obtain ⟨h2, e2⟩ := hrad (Real.exp_pos (-ε * N)).ne'
  simp only [hint, mul_zero, Real.exp_zero, intervalIntegral.integral_const_mul] at hsub
  rw [Complex.ofReal_one, one_mul] at e1
  rw [← intervalIntegral.integral_interval_sub_left h2 h1, ← e1, ← e2] at hsub
  rw [eq_div_iff hε']
  linear_combination -hsub

/-- The remainder integral of the Euler–Maclaurin formula is `O(ε)`: its integrand is
`O(ε ^ 2 exp (-ε x))`. -/
private theorem norm_integral_bernoulliFun_smul_radialDeriv_two_le {M : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖polylog (-1) ((t : ℂ) * w)‖ ≤ M * t) (N : ℕ) :
    ‖∫ x in (0 : ℝ)..N, bernoulliFun 2 (Int.fract x) • radialDeriv w ε 2 x‖ ≤ ε * M / 6 := by
  have hM₀ : 0 ≤ M := by simpa using (norm_nonneg _).trans (hM 1 (by simp))
  have hE (x : ℝ) : HasDerivAt (fun x ↦ -(ε * M / 6 * Real.exp (-ε * x)))
      (ε ^ 2 * M / 6 * Real.exp (-ε * x)) x := by
    refine ((((hasDerivAt_id x).const_mul (-ε)).exp).const_mul (ε * M / 6)).neg.congr_deriv ?_
    simp only [id_eq]
    ring
  have hEc : Continuous fun x : ℝ ↦ ε ^ 2 * M / 6 * Real.exp (-ε * x) := by fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le N.cast_nonneg
    (Eventually.of_forall fun x hx ↦ ?_) (hEc.intervalIntegrable 0 N)).trans ?_
  · have hB : |bernoulliFun 2 (Int.fract x)| ≤ 1 / 6 := by
      simpa [bernoulli_two] using abs_bernoulliFun_even_fract_le 1 x
    have h : ‖radialDeriv w ε 2 x‖ ≤ ε ^ 2 * (M * Real.exp (-ε * x)) := by
      simp only [radialDeriv, norm_mul, norm_pow, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hε]
      gcongr
      simpa using hM _ (exp_neg_mul_mem_Icc hε hx.1.le)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hB h (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hE x)
      (hEc.intervalIntegrable 0 N)]
    have : 0 ≤ ε * M / 6 * Real.exp (-ε * N) := by positivity
    simpa using this

/-- The second-order Euler–Maclaurin formula for the partial sums of `∑ⱼ Li₁(exp (-ε j) w)`, with
an error that is `O(ε)` uniformly in the number of terms and in `w ∈ K`. -/
private theorem exists_norm_sum_polylog_one_sub_le (hK : IsCompact K)
    (hKΩ : K ⊆ {z : ℂ | 1 - z ∈ Complex.slitPlane}) :
    ∃ C, ∀ w ∈ K, ∀ ε > (0 : ℝ), ∀ N : ℕ,
      ‖∑ j ∈ range (N + 1), polylog 1 ((Real.exp (-ε * j) : ℂ) * w) -
        ((polylog 2 w - polylog 2 ((Real.exp (-ε * N) : ℂ) * w)) / ε +
          (polylog 1 w + polylog 1 ((Real.exp (-ε * N) : ℂ) * w)) / 2)‖ ≤ C * ε := by
  obtain ⟨M₀, hM₀⟩ := exists_norm_polylog_ofReal_mul_le 0 hK hKΩ
  obtain ⟨M₁, hM₁⟩ := exists_norm_polylog_ofReal_mul_le (-1) hK hKΩ
  refine ⟨M₀ / 6 + M₁ / 12, fun w hw ε hε N ↦ ?_⟩
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have hcont (i : ℕ) : ContinuousOn (radialDeriv w ε i) (Icc (0 : ℝ) N) :=
    (continuousOn_radialDeriv (hKΩ hw) hε.le i).mono Icc_subset_Ici_self
  have hEM := sum_Icc_eq_eulerMaclaurin_of_hasDerivAt (g := radialDeriv w ε) (a := 0) (n := N)
    (k := 2) (by positivity) (by norm_num) (fun i _ ↦ by simpa using hcont i)
    (fun i _ x hx ↦ hasDerivAt_radialDeriv (hKΩ hw) hε.le i (by simpa using hx.1.le))
    (by simpa using (hcont 2).intervalIntegrable_of_Icc hN)
  have hsum : ∑ j ∈ Finset.Icc (0 : ℤ) N, radialDeriv w ε 0 j =
      ∑ j ∈ range (N + 1), polylog 1 ((Real.exp (-ε * j) : ℂ) * w) := by
    have hmap : (Finset.Icc 0 N).map Nat.castEmbedding = Finset.Icc (0 : ℤ) N := by
      simpa [← Finset.coe_inj] using Nat.image_cast_int_Icc 0 N
    rw [← hmap, sum_map, Nat.range_succ_eq_Icc_zero]
    simp [radialDeriv]
  have hbd (x : ℝ) (hx : 0 ≤ x) : ‖radialDeriv w ε 1 x‖ ≤ ε * M₀ := by
    have h0 : 0 ≤ M₀ := by simpa using (norm_nonneg _).trans (hM₀ w hw 1 (by simp))
    have hmem := exp_neg_mul_mem_Icc hε.le hx
    simp only [radialDeriv, pow_one, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hε.le]
    gcongr
    simpa using (hM₀ w hw _ hmem).trans (mul_le_of_le_one_right h0 hmem.2)
  have key : ∑ j ∈ range (N + 1), polylog 1 ((Real.exp (-ε * j) : ℂ) * w) -
        ((polylog 2 w - polylog 2 ((Real.exp (-ε * N) : ℂ) * w)) / ε +
          (polylog 1 w + polylog 1 ((Real.exp (-ε * N) : ℂ) * w)) / 2) =
      (1 / 12 : ℝ) • (radialDeriv w ε 1 N - radialDeriv w ε 1 0) -
        (1 / 2 : ℝ) • ∫ x in (0 : ℝ)..N, bernoulliFun 2 (Int.fract x) • radialDeriv w ε 2 x := by
    rw [← hsum, hEM, Finset.Icc_self, Finset.sum_singleton, Int.cast_zero, Int.cast_natCast,
      integral_radialDeriv_zero w hε.ne']
    simp only [bernoulli_two, Complex.real_smul, radialDeriv_zero]
    generalize ∫ x in (0 : ℝ)..N, bernoulliFun 2 (Int.fract x) • radialDeriv w ε 2 x = J
    norm_num
    ring
  rw [key]
  calc _ ≤ 1 / 12 * (ε * M₀ + ε * M₀) + 1 / 2 * (ε * M₁ / 6) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 12),
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        gcongr
        · exact (norm_sub_le _ _).trans (add_le_add (hbd _ hN) (hbd _ le_rfl))
        · exact norm_integral_bernoulliFun_smul_radialDeriv_two_le hε.le (hM₁ w hw) N
    _ = _ := by ring

/-- The estimate `∑ⱼ Li₁(exp (-ε j) w) = Li₂(w) / ε + Li₁(w) / 2 + O(ε)`, uniformly in `w ∈ K`. -/
private theorem exists_norm_tsum_polylog_one_sub_le (hK : IsCompact K)
    (hKΩ : K ⊆ {z : ℂ | 1 - z ∈ Complex.slitPlane}) :
    ∃ C, ∀ w ∈ K, ∀ ε > (0 : ℝ),
      Summable (fun j : ℕ ↦ polylog 1 ((Real.exp (-ε * j) : ℂ) * w)) ∧
      ‖∑' j : ℕ, polylog 1 ((Real.exp (-ε * j) : ℂ) * w) -
        (polylog 2 w / ε + polylog 1 w / 2)‖ ≤ C * ε := by
  obtain ⟨C, hC⟩ := exists_norm_sum_polylog_one_sub_le hK hKΩ
  refine ⟨C, fun w hw ε hε ↦ ?_⟩
  have hexp (j : ℕ) : Real.exp (-ε * j) = Real.exp (-ε) ^ j := by
    rw [← Real.exp_natCast_mul, mul_comm]
  have hq : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hbd (n : ℤ) : ∃ M, ∀ j : ℕ,
      ‖polylog n ((Real.exp (-ε * j) : ℂ) * w)‖ ≤ M * Real.exp (-ε) ^ j := by
    obtain ⟨M, hM⟩ := exists_norm_polylog_ofReal_mul_le n hK hKΩ
    exact ⟨M, fun j ↦ hexp j ▸ hM w hw _ (exp_neg_mul_mem_Icc hε.le j.cast_nonneg)⟩
  have hs : Summable (fun j : ℕ ↦ polylog 1 ((Real.exp (-ε * j) : ℂ) * w)) := by
    obtain ⟨M, hM⟩ := hbd 1
    exact .of_norm_bounded ((summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left M) hM
  have hlim (n : ℤ) :
      Tendsto (fun N : ℕ ↦ polylog n ((Real.exp (-ε * N) : ℂ) * w)) atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := hbd n
    refine squeeze_zero_norm hM ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hq).const_mul M
  refine ⟨hs, le_of_tendsto (Tendsto.norm (Tendsto.sub
    (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) ?_))
    (Eventually.of_forall fun N ↦ hC w hw ε hε N)⟩
  simpa using ((tendsto_const_nhds.sub (hlim 2)).div_const (ε : ℂ)).add
    ((tendsto_const_nhds.add (hlim 1)).div_const 2)

/-! ### Shifted arguments -/

/-- The expansions of `Li₁` to first order and of `Li₂` to second order along
`t ↦ exp (-t) w`, uniformly in `w ∈ K`. -/
private theorem exists_norm_polylog_exp_neg_mul_sub_le (hK : IsCompact K)
    (hKΩ : K ⊆ {z : ℂ | 1 - z ∈ Complex.slitPlane}) :
    ∃ C, ∀ w ∈ K, ∀ t ≥ (0 : ℝ),
      ‖polylog 1 ((Real.exp (-1 * t) : ℂ) * w) - polylog 1 w‖ ≤ C * t ∧
      ‖polylog 2 ((Real.exp (-1 * t) : ℂ) * w) - polylog 2 w + t * polylog 1 w‖ ≤ C * t ^ 2 := by
  obtain ⟨M, hM⟩ := exists_norm_polylog_ofReal_mul_le 0 hK hKΩ
  refine ⟨M, fun w hw t ht ↦ ?_⟩
  have hM₀ : 0 ≤ M := by simpa using (norm_nonneg _).trans (hM w hw 1 (by simp))
  have hderiv (n : ℤ) {s : ℝ} (hs : 0 ≤ s) := hasDerivAt_polylog_exp_mul n
    (one_sub_exp_neg_mul_mem_slitPlane (hKΩ hw) zero_le_one hs)
  have h1 {s : ℝ} (hs : 0 ≤ s) :
      ‖polylog 1 ((Real.exp (-1 * s) : ℂ) * w) - polylog 1 w‖ ≤ M * s := by
    simpa using norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s)
      (fun x hx ↦ (hderiv 1 hx.1).hasDerivWithinAt)
      (fun x hx ↦ by
        have hmem := exp_neg_mul_mem_Icc zero_le_one hx.1
        simpa using (hM w hw _ hmem).trans (mul_le_of_le_one_right hM₀ hmem.2))
      s ⟨hs, le_rfl⟩
  refine ⟨h1 ht, ?_⟩
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t) (C := M * t)
      (f := fun s : ℝ ↦ polylog 2 ((Real.exp (-1 * s) : ℂ) * w) + s * polylog 1 w)
      (fun x hx ↦ ((hderiv 2 hx.1).add
        ((hasDerivAt_id x).ofReal_comp.mul_const (polylog 1 w))).hasDerivWithinAt)
      (fun x hx ↦ by
        have h := (h1 hx.1).trans (mul_le_mul_of_nonneg_left hx.2.le hM₀)
        rw [norm_sub_rev] at h
        refine (congrArg norm ?_).trans_le h
        norm_num
        ring)
      t ⟨ht, le_rfl⟩
  have hsub : polylog 2 ((Real.exp (-1 * t) : ℂ) * w) - polylog 2 w + t * polylog 1 w =
      polylog 2 ((Real.exp (-1 * t) : ℂ) * w) + t * polylog 1 w -
        (polylog 2 ((Real.exp (-1 * 0) : ℂ) * w) + (0 : ℝ) * polylog 1 w) := by
    simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul]
    ring
  rw [hsub]
  exact h2.trans_eq (by ring)

/-- The estimate `∑ⱼ Li₁(exp (-ε (j + a)) w) = Li₂(w) / ε + (1 / 2 - a) Li₁(w) + O(ε)`, uniformly
in `w ∈ K` and `a ∈ [0, 1]`. -/
private theorem exists_norm_tsum_polylog_one_shift_sub_le (hK : IsCompact K)
    (hKΩ : K ⊆ {z : ℂ | 1 - z ∈ Complex.slitPlane}) :
    ∃ C, ∀ w ∈ K, ∀ a ∈ Icc (0 : ℝ) 1, ∀ ε > (0 : ℝ),
      Summable (fun j : ℕ ↦
        polylog 1 ((Real.exp (-ε * j) : ℂ) * ((Real.exp (-ε * a) : ℂ) * w))) ∧
      ‖∑' j : ℕ, polylog 1 ((Real.exp (-ε * j) : ℂ) * ((Real.exp (-ε * a) : ℂ) * w)) -
        (polylog 2 w / ε + (1 / 2 - a) * polylog 1 w)‖ ≤ C * ε := by
  -- The shifted arguments `exp (-ε a) w` stay in a compact subset of the cut plane.
  obtain ⟨C₁, hC₁⟩ := exists_norm_tsum_polylog_one_sub_le
    (K := (fun p : ℝ × ℂ ↦ (p.1 : ℂ) * p.2) '' (Icc (0 : ℝ) 1 ×ˢ K))
    ((isCompact_Icc.prod hK).image (by fun_prop)) (by
      rintro _ ⟨p, hp, rfl⟩
      exact Complex.one_sub_ofReal_mul_mem_slitPlane (hKΩ hp.2) hp.1)
  obtain ⟨C₂, hC₂⟩ := exists_norm_polylog_exp_neg_mul_sub_le hK hKΩ
  refine ⟨C₁ + C₂ + C₂ / 2, fun w hw a ha ε hε ↦ ?_⟩
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hC₂0 : 0 ≤ C₂ := by simpa using (norm_nonneg _).trans (hC₂ w hw 1 zero_le_one).1
  obtain ⟨hs, hS⟩ := hC₁ _ ⟨(_, w), ⟨exp_neg_mul_mem_Icc hε.le ha.1, hw⟩, rfl⟩ ε hε
  obtain ⟨h1, h2⟩ := hC₂ w hw _ (mul_nonneg hε.le ha.1)
  rw [neg_one_mul, ← neg_mul] at h1 h2
  refine ⟨hs, ?_⟩
  set w' : ℂ := (Real.exp (-ε * a) : ℂ) * w
  set S := ∑' j : ℕ, polylog 1 ((Real.exp (-ε * j) : ℂ) * w')
  have hsplit : S - (polylog 2 w / ε + (1 / 2 - a) * polylog 1 w) =
      (S - (polylog 2 w' / ε + polylog 1 w' / 2)) +
        (polylog 2 w' - polylog 2 w + (ε * a : ℝ) * polylog 1 w) / ε +
        (polylog 1 w' - polylog 1 w) / 2 := by
    push_cast
    field_simp
    ring
  have e2 : ‖(polylog 2 w' - polylog 2 w + (ε * a : ℝ) * polylog 1 w) / ε‖ ≤ C₂ * ε := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le, div_le_iff₀ hε]
    have : a ^ 2 ≤ 1 := pow_le_one₀ ha.1 ha.2
    nlinarith [mul_nonneg hC₂0 (sq_nonneg ε)]
  have e3 : ‖(polylog 1 w' - polylog 1 w) / 2‖ ≤ C₂ / 2 * ε := by
    rw [norm_div, Complex.norm_ofNat]
    linarith [mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hε.le ha.2) hC₂0]
  rw [hsplit]
  calc _ ≤ C₁ * ε + C₂ * ε + C₂ / 2 * ε := norm_add₃_le.trans (add_le_add_three hS e2 e3)
    _ = _ := by ring

/-- **Asymptotics of the infinite q-Pochhammer product as `q → 1`.** For `0 ≤ a ≤ 1`,
`(exp (-ε a) w; exp (-ε))_∞ = exp (-Li₂(w) / ε + (1 / 2 - a) Log (1 - w) + O(ε))`, where the
constant in `O(ε)` is uniform in `a` and in `w` in a compact subset of `ℂ ∖ [1, ∞)`. -/
theorem exists_tprod_one_sub_exp_neg_mul_eq (hK : IsCompact K)
    (hKΩ : K ⊆ {z : ℂ | 1 - z ∈ Complex.slitPlane}) :
    ∃ C, ∀ w ∈ K, ∀ a ∈ Icc (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∃ R : ℂ, ‖R‖ ≤ C * ε ∧
      ∏' k : ℕ, (1 - (Real.exp (-ε * a) : ℂ) * w * (Real.exp (-ε) : ℂ) ^ k) =
        Complex.exp (-(polylog 2 w / ε) + (1 / 2 - a) * Complex.log (1 - w) + R) := by
  obtain ⟨C, hC⟩ := exists_norm_tsum_polylog_one_shift_sub_le hK hKΩ
  refine ⟨C, fun w hw a ha ε hε ↦ ?_⟩
  obtain ⟨hs, hS⟩ := hC w hw a ha ε hε
  refine ⟨_, (norm_sub_rev _ _).trans_le hS, ?_⟩
  have hterm (k : ℕ) : 1 - (Real.exp (-ε * a) : ℂ) * w * (Real.exp (-ε) : ℂ) ^ k =
      Complex.exp (-polylog 1 ((Real.exp (-ε * k) : ℂ) * ((Real.exp (-ε * a) : ℂ) * w))) := by
    rw [polylog_one, neg_neg, Complex.exp_log (Complex.slitPlane_ne_zero
      (one_sub_exp_neg_mul_mem_slitPlane (one_sub_exp_neg_mul_mem_slitPlane (hKΩ hw) hε.le ha.1)
        hε.le k.cast_nonneg)), ← Complex.ofReal_pow, ← Real.exp_natCast_mul,
      mul_comm (k : ℝ), mul_comm (Real.exp (-ε * k) : ℂ)]
  simp_rw [hterm]
  refine hs.neg.hasSum.cexp.tprod_eq.trans ?_
  rw [tsum_neg, polylog_one w]
  congr 1
  ring

/-! ### Roots of unity -/

variable {n : ℕ} {ζ x : ℂ}

private theorem norm_mul_exp_neg_lt_one (hζ : ζ ^ n = 1) (hn : n ≠ 0) (hε : 0 < ε) :
    ‖ζ * (Real.exp (-(ε / n)) : ℂ)‖ < 1 := by
  have : 0 < ε / n := div_pos hε (by positivity)
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one hζ hn, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_lt_one_iff.2 (by linarith)

/-- The factor of `(x; q)_∞` at `q = ζ exp (-ε / n)` formed by the exponents congruent to `r`
modulo `n`, in the form of `exists_tprod_one_sub_exp_neg_mul_eq`. -/
private theorem tprod_one_sub_mul_pow_mul_pow_eq (hζ : ζ ^ n = 1) (hn : n ≠ 0) (r : ℕ) :
    ∏' k : ℕ, (1 - x * (ζ * (Real.exp (-(ε / n)) : ℂ)) ^ r *
        ((ζ * (Real.exp (-(ε / n)) : ℂ)) ^ n) ^ k) =
      ∏' k : ℕ, (1 - (Real.exp (-ε * (r / n : ℝ)) : ℂ) * (ζ ^ r * x) *
        (Real.exp (-ε) : ℂ) ^ k) := by
  have e1 : Real.exp (-ε) = Real.exp (-(ε / n)) ^ n := by
    rw [← Real.exp_natCast_mul]
    field_simp
  have e2 : Real.exp (-ε * (r / n)) = Real.exp (-(ε / n)) ^ r := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  refine tprod_congr fun k ↦ ?_
  rw [mul_pow, mul_pow, hζ, one_mul, e1, e2]
  push_cast
  ring

/-- Where it does not vanish, the cyclic dilogarithm is the exponential of a sum of principal
logarithms: `D_ζ(x) = exp (∑ r ∈ range n, r * Log (1 - ζ ^ r * x))`. -/
theorem cyclicDilog_eq_exp_sum_log (h : cyclicDilog n ζ x ≠ 0) :
    cyclicDilog n ζ x = Complex.exp (∑ r ∈ range n, r * Complex.log (1 - ζ ^ r * x)) := by
  rw [cyclicDilog_eq_prod, prod_ne_zero_iff] at h
  rw [cyclicDilog_eq_prod, Complex.exp_sum]
  refine prod_congr rfl fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rw [Complex.exp_natCast_mul, Complex.exp_log ((pow_ne_zero_iff hr0).1 (h r hr))]

/-- The leading term of the radial asymptotics, times `exp R`, as a single exponential. -/
private theorem cyclicDilog_mul_cpow_mul_exp_mul_exp_eq
    (hD : cyclicDilog n ζ x ≠ 0) (hxn : 1 - x ^ n ≠ 0) (P R : ℂ) :
    cyclicDilog n ζ x * (1 - x ^ n) ^ (-(n / 2) : ℂ) * Complex.exp P * Complex.exp R =
      Complex.exp (∑ r ∈ range n, r * Complex.log (1 - ζ ^ r * x) +
        Complex.log (1 - x ^ n) * -(n / 2) + P + R) := by
  simp only [Complex.exp_add, cyclicDilog_eq_exp_sum_log hD, Complex.cpow_def_of_ne_zero hxn]

/-- **Radial asymptotics of the infinite q-Pochhammer product at a root of unity.** Let `ζ` be a
primitive `n`-th root of unity and `q = ζ exp (-ε / n)`. Then
`(x; q)_∞ ^ (-n) = D_ζ(x) (1 - x ^ n) ^ (-n / 2) exp (Li₂(x ^ n) / ε) exp (O(ε))`, where the
constant in `O(ε)` is uniform for `x` in a compact set on which `x ^ n ∉ [1, ∞)`. -/
theorem _root_.IsPrimitiveRoot.exists_tprod_one_sub_mul_pow_zpow_neg_eq
    (hζ : IsPrimitiveRoot ζ n) (hK : IsCompact K)
    (hKΩ : K ⊆ {x : ℂ | 1 - x ^ n ∈ Complex.slitPlane}) :
    ∃ C, ∀ x ∈ K, ∀ ε > (0 : ℝ), ∃ R : ℂ, ‖R‖ ≤ C * ε ∧
      (∏' k : ℕ, (1 - x * (ζ * (Real.exp (-(ε / n)) : ℂ)) ^ k)) ^ (-n : ℤ) =
        cyclicDilog n ζ x * (1 - x ^ n) ^ (-(n / 2) : ℂ) * Complex.exp (polylog 2 (x ^ n) / ε) *
          Complex.exp R := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨0, fun x hx ↦ absurd (hKΩ hx) (by simp)⟩
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hslit (x) (hx : x ∈ K) :=
    (hζ.one_sub_pow_mem_slitPlane_iff (Nat.pos_of_ne_zero hn)).1 (hKΩ hx)
  -- The rotated arguments `ζ ^ r * x` stay in a compact subset of the cut plane.
  obtain ⟨C, hC⟩ := exists_tprod_one_sub_exp_neg_mul_eq
    (K := ⋃ r ∈ range n, (fun x ↦ ζ ^ r * x) '' K)
    ((range n).isCompact_biUnion fun r _ ↦ hK.image (by fun_prop)) (by
      simp only [Set.iUnion_subset_iff, Set.image_subset_iff]
      exact fun _ hr x hx ↦ hslit x hx _ hr)
  refine ⟨n ^ 2 * C, fun x hx ε hε ↦ ?_⟩
  have hfac (r) (hr : r ∈ range n) := hC _ (Set.mem_biUnion hr ⟨x, hx, rfl⟩) (r / n)
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast (Finset.mem_range.1 hr).le)
      n.cast_nonneg⟩ ε hε
  choose! R hR hprod using hfac
  refine ⟨-(n * ∑ r ∈ range n, R r), ?_, ?_⟩
  · rw [norm_neg, norm_mul, Complex.norm_natCast]
    calc (n : ℝ) * ‖∑ r ∈ range n, R r‖ ≤ n * ∑ _r ∈ range n, C * ε := by
          gcongr
          exact norm_sum_le_of_le _ hR
      _ = n * (n * (C * ε)) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ = n ^ 2 * C * ε := by ring
  have hxn := Complex.slitPlane_ne_zero (hKΩ hx)
  have hlog : Complex.log (1 - x ^ n) = ∑ r ∈ range n, Complex.log (1 - ζ ^ r * x) := by
    simpa using polylog_distribution_of_isPrimitiveRoot 1 hζ hn (.inl (sub_ne_zero.mp hxn).symm)
  have hdil : polylog 2 (x ^ n) = n * ∑ r ∈ range n, polylog 2 (ζ ^ r * x) := by
    simpa using polylog_distribution_of_isPrimitiveRoot 2 hζ hn (.inr le_rfl)
  have hleft : ∏' k : ℕ, (1 - x * (ζ * (Real.exp (-(ε / n)) : ℂ)) ^ k) =
      Complex.exp (∑ r ∈ range n, (-(polylog 2 (ζ ^ r * x) / ε) +
        (1 / 2 - (r / n : ℝ)) * Complex.log (1 - ζ ^ r * x) + R r)) := by
    rw [tprod_one_sub_mul_pow_eq_prod_range (norm_mul_exp_neg_lt_one hζ.pow_eq_one hn hε) x hn,
      Complex.exp_sum]
    exact prod_congr rfl fun r hr ↦
      (tprod_one_sub_mul_pow_mul_pow_eq hζ.pow_eq_one hn r).trans (hprod r hr)
  rw [hleft, ← Complex.exp_intCast_mul, cyclicDilog_mul_cpow_mul_exp_mul_exp_eq
    (cyclicDilog_ne_zero hζ.pow_eq_one (sub_ne_zero.1 hxn).symm) hxn, hlog, hdil]
  congr 1
  push_cast
  simp only [sum_add_distrib, sum_neg_distrib, ← sum_div, sub_mul, sum_sub_distrib,
    ← mul_sum, div_mul_eq_mul_div]
  generalize ∑ r ∈ range n, polylog 2 (ζ ^ r * x) = P
  generalize ∑ r ∈ range n, (r : ℂ) * Complex.log (1 - ζ ^ r * x) = D
  generalize ∑ r ∈ range n, Complex.log (1 - ζ ^ r * x) = L
  field_simp
  ring

private theorem cyclicDilog_mul_cpow_ne_zero (hζ : ζ ^ n = 1) (hx : 1 - x ^ n ≠ 0) :
    cyclicDilog n ζ x * (1 - x ^ n) ^ (-(n / 2) : ℂ) ≠ 0 :=
  mul_ne_zero (cyclicDilog_ne_zero hζ (sub_ne_zero.1 hx).symm)
    (by simp [Complex.cpow_eq_zero_iff, hx])

/-- On a compact set on which `x ^ n ∉ [1, ∞)`, the quotient of `(x; ζ exp (-ε / n))_∞ ^ (-n)` by
its leading term `D_ζ(x) (1 - x ^ n) ^ (-n / 2) exp (Li₂(x ^ n) / ε)` tends uniformly to `1` as
`ε → 0⁺`. -/
theorem _root_.IsPrimitiveRoot.tendstoUniformlyOn_tprod_one_sub_mul_pow_zpow_neg
    (hζ : IsPrimitiveRoot ζ n) (hK : IsCompact K)
    (hKΩ : K ⊆ {x : ℂ | 1 - x ^ n ∈ Complex.slitPlane}) :
    TendstoUniformlyOn (fun (ε : ℝ) (x : ℂ) ↦
      (∏' k : ℕ, (1 - x * (ζ * (Real.exp (-(ε / n)) : ℂ)) ^ k)) ^ (-n : ℤ) /
        (cyclicDilog n ζ x * (1 - x ^ n) ^ (-(n / 2) : ℂ) *
          Complex.exp (polylog 2 (x ^ n) / ε)))
      (fun _ ↦ 1) (𝓝[>] 0) K := by
  obtain ⟨C, hC⟩ := hζ.exists_tprod_one_sub_mul_pow_zpow_neg_eq hK hKΩ
  have hlim : Tendsto (fun ε : ℝ ↦ C * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul C).mono_left nhdsWithin_le_nhds
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin, hlim.eventually_lt_const (half_pos hδ),
    hlim.eventually_le_const one_pos] with ε hε h1 h2 x hx
  obtain ⟨R, hR, h⟩ := hC x hx ε hε
  rw [h, mul_div_cancel_left₀ _ (mul_ne_zero (cyclicDilog_mul_cpow_ne_zero hζ.pow_eq_one
    (Complex.slitPlane_ne_zero (hKΩ hx))) (Complex.exp_ne_zero _)), dist_comm, dist_eq_norm]
  linarith [Complex.norm_exp_sub_one_le (hR.trans h2)]

/-- For a primitive `n`-th root of unity `ζ` and `x ^ n ∉ [1, ∞)`,
`(x; ζ exp (-ε / n))_∞ ^ (-n) / exp (Li₂(x ^ n) / ε)` tends to `D_ζ(x) (1 - x ^ n) ^ (-n / 2)` as
`ε → 0⁺`. -/
theorem _root_.IsPrimitiveRoot.tendsto_tprod_one_sub_mul_pow_zpow_neg
    (hζ : IsPrimitiveRoot ζ n) (hx : 1 - x ^ n ∈ Complex.slitPlane) :
    Tendsto (fun ε : ℝ ↦
      (∏' k : ℕ, (1 - x * (ζ * (Real.exp (-(ε / n)) : ℂ)) ^ k)) ^ (-n : ℤ) /
        Complex.exp (polylog 2 (x ^ n) / ε))
      (𝓝[>] 0) (𝓝 (cyclicDilog n ζ x * (1 - x ^ n) ^ (-(n / 2) : ℂ))) := by
  have h := ((hζ.tendstoUniformlyOn_tprod_one_sub_mul_pow_zpow_neg isCompact_singleton
    (by simpa using hx)).tendsto_at (Set.mem_singleton x)).const_mul
      (cyclicDilog n ζ x * (1 - x ^ n) ^ (-(n / 2) : ℂ))
  rw [mul_one] at h
  refine h.congr fun ε ↦ ?_
  rw [mul_div_assoc', mul_div_mul_left _ _ (cyclicDilog_mul_cpow_ne_zero hζ.pow_eq_one
    (Complex.slitPlane_ne_zero hx))]

end TauCeti
