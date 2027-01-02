/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.NumberField.DirichletDensityBounds
-- `NumberField.Set.HasDirichletDensity` is not exposed and Mathlib exports no lemma unfolding it;
-- its defining limit is needed to compare it with the logarithmic normalization.
import all Mathlib.NumberTheory.NumberField.DirichletDensity
import TauCeti.Analysis.SpecialFunctions.Log.OneDivSub
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Tail
import TauCeti.NumberTheory.ArithmeticDirichletSeries.SummatoryIntegral
import TauCeti.Topology.Algebra.Order.Field

/-!
# The all-prime Dirichlet sum is `log (1 / (s - 1)) + O(1)`

For a number field `K`, write `P(s) = ∑_𝔭 N(𝔭) ^ (-s)` for the sum over all height-one primes of
`𝓞 K`, which is `NumberField.Set.primeIdealZetaSum Set.univ s`. This file proves that
`P(s) = log (1 / (s - 1)) + O(1)` as `s → 1⁺`, and hence that Mathlib's ratio-normalized
`NumberField.Set.HasDirichletDensity` agrees with the logarithmically normalized density.

The proof has two inputs, and neither suffices alone.

* **The Euler product.** For real `s > 1`, `log ζ_K(s)` is the convergent sum
  `∑_𝔭 -log (1 - N(𝔭) ^ (-s))`, by `TauCeti.log_dedekindZeta_re_eq_tsum_neg_log_one_sub`.
  The higher-prime-power tail theorem
  `TauCeti.abs_tsum_neg_log_one_sub_sub_primeIdealZetaSum_le` bounds the difference from `P(s)`
  by `2 [K : ℚ]`, uniformly for `s > 1`.
* **The residue.** Mathlib's class number formula
  `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT` says that `(s - 1) ζ_K(s)` tends to the
  positive residue as `s → 1⁺`, so `log ζ_K(s) - log (1 / (s - 1))` tends to its logarithm.

## Main results

* `TauCeti.primeIdealZetaSum_univ_le_log_dedekindZeta_re` and
  `TauCeti.log_dedekindZeta_re_le_primeIdealZetaSum_univ_add`: the two-sided comparison of
  `log ζ_K(s)` with `P(s)`, with error at most `2 [K : ℚ]`.
* `TauCeti.tendsto_log_dedekindZeta_re_sub_log_one_div_sub_one`: `log ζ_K(s) - log (1 / (s - 1))`
  tends to the logarithm of the residue.
* `TauCeti.primeIdealZetaSum_univ_sub_log_one_div_sub_one_isBigO`:
  `P(s) - log (1 / (s - 1)) = O(1)` as `s → 1⁺`.
* `TauCeti.tendsto_primeIdealZetaSum_univ_atTop`: `P(s) → ∞` as `s → 1⁺`.
* `TauCeti.tendsto_primeIdealZetaSum_univ_div_log_one_div_sub_one`:
  `P(s) / log (1 / (s - 1)) → 1` as `s → 1⁺`.
* `TauCeti.hasSum_absNorm_rpow_primes` and
  `TauCeti.integrableOn_rpow_neg_mul_primeSummatory_inv_absNorm`: for `s > 1`, the series `P(s)`
  converges to the absolutely convergent integral
  `(s - 1) ∫_1^∞ t ^ (-s) (∑_{N𝔭 ≤ t} 1 / N𝔭) dt`, by Abel summation.
* `NumberField.Set.hasDirichletDensity_iff_tendsto_div_log_one_div_sub_one`: a set of primes has
  Dirichlet density `δ` exactly when `P_S(s) / log (1 / (s - 1)) → δ`.
* `NumberField.Set.isLowerDirichletDensityBound_iff_eventually_lt_div_log_one_div_sub_one` and
  `NumberField.Set.isUpperDirichletDensityBound_iff_eventually_div_log_one_div_sub_one_lt`: the
  same comparison for one-sided Dirichlet-density bounds.
* `NumberField.Set.ofReal_primeIdealZetaSum`: `P_S(t)`, cast to `ℂ`, is the complex sum over all
  primes of the indicator of `S` against `N(𝔭) ^ (-t)`, and
  `NumberField.Set.hasSum_indicator_one_div_absNorm_cpow`: this complex series converges for
  `t > 1`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §13.
* J.-P. Serre, *A Course in Arithmetic*, Chapter VI, §4.1.
* P. Lebacque, *Generalised Mertens and Brauer–Siegel theorems*, Acta Arith. 130 (2007), §4.1,
  Proposition 3, for the use of the integral formula for `P(s)`.
* The same argument (Sharifi, *Algebraic Number Theory*, 7.1.12) is formalized in the
  Birkbeck–Brasca Chebotarev density project, <https://github.com/CBirkbeck/chebotarev-density>
  (Apache-2.0), commit `8575c9df1ae0a61120ab5c964c7911414254bec7`, file
  `CebotarevDensity/Density.lean`: `primeIdealZetaSum_univ_tendsto_log` and
  `primeIdealZetaSum_univ_tendsto_atTop`, closed there by the helpers of
  `CebotarevDensity/ForMathlib/LogOneDivSubOne.lean` that `Real.tendsto_log_one_div_sub_atTop`
  and `TauCeti.tendsto_div_nhds_one_of_le_add_const_of_sub_const_le` adapt. This file follows
  its outline (Euler-product logarithm, bounded higher-prime-power contribution, simple pole),
  over `HeightOneSpectrum` rather than the nonzero prime ideals of `𝓞 K`. It derives the
  logarithmic form of the Euler product from
  `TauCeti.MultiplicativeIdealWeight.exp_tsum_neg_log_one_sub_eq_LSeries` and uses the explicit
  higher-prime-power bound from
  `TauCeti.abs_tsum_neg_log_one_sub_sub_primeIdealZetaSum_le`.
-/

public section

open Asymptotics Filter IsDedekindDomain MeasureTheory NumberField
open scoped Topology

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- **The prime sum is at most `log ζ_K(s)`.** For real `s > 1`, the sum of `N(𝔭) ^ (-s)` over all
height-one primes is at most the real logarithm of `ζ_K(s)`. -/
theorem primeIdealZetaSum_univ_le_log_dedekindZeta_re {s : ℝ} (hs : 1 < s) :
    (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s ≤
      Real.log (dedekindZeta K s).re := by
  rw [log_dedekindZeta_re_eq_tsum_neg_log_one_sub hs, Set.primeIdealZetaSum_univ]
  exact (summable_absNorm_rpow_primes_of_one_lt hs).tsum_le_tsum
    (fun P ↦ by
      have hpos : 0 < 1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by
        linarith [P.absNorm_rpow_neg_le_half hs.le]
      linarith [Real.log_le_sub_one_of_pos hpos])
    (summable_neg_log_one_sub_absNorm_rpow hs)

/-- **`log ζ_K(s)` exceeds the prime sum by at most `2 [K : ℚ]`.** For real `s > 1`, the real
logarithm of `ζ_K(s)` is at most the all-prime sum at `s` plus `2 [K : ℚ]`, a constant independent
of `s` that bounds the contribution of the higher prime powers. -/
theorem log_dedekindZeta_re_le_primeIdealZetaSum_univ_add {s : ℝ} (hs : 1 < s) :
    Real.log (dedekindZeta K s).re ≤
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s +
        2 * Module.finrank ℚ K := by
  rw [log_dedekindZeta_re_eq_tsum_neg_log_one_sub hs]
  have h := (abs_le.mp
    (abs_tsum_neg_log_one_sub_sub_primeIdealZetaSum_le (K := K) hs)).2
  linarith

/-! ### The residue and the logarithmic normalization -/

/-- **`log ζ_K(s) = log (1 / (s - 1)) + log κ_K + o(1)`.** As `s → 1⁺`, the difference between the
real logarithm of `ζ_K(s)` and `log (1 / (s - 1))` tends to the logarithm of the residue
`NumberField.dedekindZeta_residue K`. This is the logarithm of Mathlib's class number formula
`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`. -/
theorem tendsto_log_dedekindZeta_re_sub_log_one_div_sub_one :
    Tendsto (fun s : ℝ ↦ Real.log (dedekindZeta K s).re - Real.log (1 / (s - 1))) (𝓝[>] 1)
      (𝓝 (Real.log (dedekindZeta_residue K))) := by
  have hre : Tendsto (fun s : ℝ ↦ (s - 1) * (dedekindZeta K s).re) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K)) := by
    have h := (Complex.continuous_re.tendsto _).comp (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
    refine (Complex.ofReal_re (dedekindZeta_residue K) ▸ h).congr fun s ↦ ?_
    simp only [Function.comp_apply]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.re_ofReal_mul]
  refine (hre.log (dedekindZeta_residue_ne_zero K)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s - 1 := sub_pos.mpr hs
  rw [Real.log_mul hs'.ne' (dedekindZeta_re_pos hs).ne', one_div, Real.log_inv]
  ring

/-- The all-prime sum stays within a bounded distance of `log (1 / (s - 1))` near `1⁺`. -/
private theorem exists_abs_primeIdealZetaSum_univ_sub_log_one_div_sub_one_le :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      |(Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s -
        Real.log (1 / (s - 1))| ≤ C := by
  refine ⟨|Real.log (dedekindZeta_residue K)| + 1 +
    2 * Module.finrank ℚ K, ?_⟩
  have hnear : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      |Real.log (dedekindZeta K s).re - Real.log (1 / (s - 1))| ≤
        |Real.log (dedekindZeta_residue K)| + 1 := by
    refine (tendsto_log_dedekindZeta_re_sub_log_one_div_sub_one (K := K)).abs.eventually
      (ge_mem_nhds ?_)
    linarith
  filter_upwards [hnear, self_mem_nhdsWithin] with s hnear hs
  have h1 := primeIdealZetaSum_univ_le_log_dedekindZeta_re (K := K) hs
  have h2 := log_dedekindZeta_re_le_primeIdealZetaSum_univ_add (K := K) hs
  have h3 : (0 : ℝ) ≤ 2 * Module.finrank ℚ K := by positivity
  rw [abs_le] at hnear ⊢
  constructor <;> linarith [hnear.1, hnear.2]

/-- **The all-prime normalization.** As `s → 1⁺`, the sum of `N(𝔭) ^ (-s)` over all height-one
primes of `𝓞 K` is `log (1 / (s - 1)) + O(1)`. -/
theorem primeIdealZetaSum_univ_sub_log_one_div_sub_one_isBigO :
    (fun s : ℝ ↦ (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s -
      Real.log (1 / (s - 1))) =O[𝓝[>] 1] fun _ ↦ (1 : ℝ) := by
  obtain ⟨C, hC⟩ := exists_abs_primeIdealZetaSum_univ_sub_log_one_div_sub_one_le (K := K)
  exact IsBigO.of_bound C (hC.mono fun s hs ↦ by simpa using hs)

/-- **The all-prime sum diverges at `1`.** The sum of `N(𝔭) ^ (-s)` over all height-one primes of
`𝓞 K` tends to `+∞` as `s → 1⁺`. -/
theorem tendsto_primeIdealZetaSum_univ_atTop :
    Tendsto (fun s : ℝ ↦ (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s)
      (𝓝[>] 1) atTop := by
  obtain ⟨C, hC⟩ := exists_abs_primeIdealZetaSum_univ_sub_log_one_div_sub_one_le (K := K)
  refine tendsto_atTop_mono' _ (hC.mono fun s hs ↦ ?_)
    (tendsto_atTop_add_const_right _ (-C) (Real.tendsto_log_one_div_sub_atTop 1))
  linarith [(abs_le.mp hs).1]

/-- **The all-prime sum is asymptotic to `log (1 / (s - 1))`.** The ratio of the sum of
`N(𝔭) ^ (-s)` over all height-one primes of `𝓞 K` to `log (1 / (s - 1))` tends to `1` as
`s → 1⁺`. -/
theorem tendsto_primeIdealZetaSum_univ_div_log_one_div_sub_one :
    Tendsto (fun s : ℝ ↦ (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s /
      Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 1) := by
  obtain ⟨C, hC⟩ := exists_abs_primeIdealZetaSum_univ_sub_log_one_div_sub_one_le (K := K)
  exact tendsto_div_nhds_one_of_le_add_const_of_sub_const_le
    (Real.tendsto_log_one_div_sub_atTop 1)
    ⟨C, hC.mono fun s hs ↦ by linarith [(abs_le.mp hs).2]⟩
    ⟨C, hC.mono fun s hs ↦ by linarith [(abs_le.mp hs).1]⟩

/-! ### The all-prime sum as an integral -/

/-- Twisting the weight `1 / N𝔭` by `N𝔭 ^ (-(s - 1))` gives `N𝔭 ^ (-s)`. -/
private theorem absNorm_rpow_smul_inv (s : ℝ) (v : HeightOneSpectrum (𝓞 K)) :
    (Ideal.absNorm v.asIdeal : ℝ) ^ (-(s - 1)) • (Ideal.absNorm v.asIdeal : ℝ)⁻¹ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := by
  have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal :=
    zero_lt_two.trans_le (two_le_absNorm_asIdeal_real v)
  rw [smul_eq_mul, ← div_eq_mul_inv, ← Real.rpow_sub_one hN.ne', neg_sub, sub_sub_cancel_left]

private theorem summable_norm_absNorm_rpow_smul_inv {s : ℝ} (hs : 1 < s) :
    Summable fun v : HeightOneSpectrum (𝓞 K) ↦
      ‖(Ideal.absNorm v.asIdeal : ℝ) ^ (-(s - 1)) • (Ideal.absNorm v.asIdeal : ℝ)⁻¹‖ := by
  simpa only [absNorm_rpow_smul_inv] using (summable_absNorm_rpow_primes_of_one_lt hs).norm

/-- For `s > 1`, `t ↦ t ^ (-s) ∑_{N𝔭 ≤ t} 1 / N𝔭` is integrable on `(1, ∞)`. This is
`TauCeti.integrableOn_rpow_smul_summatory` for the weight `1 / N𝔭`. -/
theorem integrableOn_rpow_neg_mul_primeSummatory_inv_absNorm {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun t ↦ t ^ (-s) *
      primeSummatory K (fun v ↦ (Ideal.absNorm v.asIdeal : ℝ)⁻¹) t) (Set.Ioi 1) := by
  have hexp : -1 - (s - 1) = -s := by ring
  simpa only [hexp, smul_eq_mul] using
    integrableOn_rpow_smul_summatory (fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal)
      (sub_pos.mpr hs) (summable_norm_absNorm_rpow_smul_inv hs)

/-- For `s > 1`, the series `∑_𝔭 N𝔭 ^ (-s)` converges to
`(s - 1) ∫_1^∞ t ^ (-s) (∑_{N𝔭 ≤ t} 1 / N𝔭) dt`. This is `TauCeti.hasSum_rpow_neg_smul` for the
weight `1 / N𝔭`. -/
theorem hasSum_absNorm_rpow_primes {s : ℝ} (hs : 1 < s) :
    HasSum (fun v : HeightOneSpectrum (𝓞 K) ↦ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))
      ((s - 1) * ∫ t in Set.Ioi 1,
        t ^ (-s) * primeSummatory K (fun v ↦ (Ideal.absNorm v.asIdeal : ℝ)⁻¹) t) := by
  have key := hasSum_rpow_neg_smul (fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal)
    (fun v hv ↦ by rw [hv, Nat.cast_zero, inv_zero]) (sub_pos.mpr hs)
    (summable_norm_absNorm_rpow_smul_inv hs)
  have hexp : -1 - (s - 1) = -s := by ring
  simp only [absNorm_rpow_smul_inv] at key
  simpa only [mellinWeightIntegral_def, hexp, smul_eq_mul] using key

end TauCeti

namespace NumberField.Set

open TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- **Dirichlet density in logarithmic normalization.** A set `S` of height-one primes of `𝓞 K`
has Dirichlet density `δ`, defined as the limit of `P_S(s) / P(s)` with `P` the all-prime sum,
exactly when `P_S(s) / log (1 / (s - 1))` tends to `δ` as `s → 1⁺`. -/
theorem hasDirichletDensity_iff_tendsto_div_log_one_div_sub_one
    (S : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ) :
    S.HasDirichletDensity δ ↔
      Tendsto (fun s : ℝ ↦ S.primeIdealZetaSum s / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 δ) := by
  have hratio := tendsto_primeIdealZetaSum_univ_div_log_one_div_sub_one (K := K)
  have hP : ∀ᶠ s in 𝓝[>] (1 : ℝ),
      0 < (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s :=
    tendsto_primeIdealZetaSum_univ_atTop.eventually_gt_atTop 0
  have hL : ∀ᶠ s in 𝓝[>] (1 : ℝ), 0 < Real.log (1 / (s - 1)) :=
    (Real.tendsto_log_one_div_sub_atTop 1).eventually_gt_atTop 0
  rw [HasDirichletDensity]
  constructor
  · intro h
    refine (mul_one δ ▸ h.mul hratio).congr' ?_
    filter_upwards [hP] with s hs
    rw [div_mul_div_cancel₀ hs.ne']
  · intro h
    refine (div_one δ ▸ h.div hratio one_ne_zero).congr' ?_
    filter_upwards [hL] with s hs
    rw [Pi.div_apply, div_div_div_cancel_right₀ hs.ne']

/-- The ratio normalization `P_S(s) / P(s)` and the logarithmic normalization
`P_S(s) / log (1 / (s - 1))` of the prime sum over `S` differ by `o(1)` as `s → 1⁺`, since the
first ratio lies in `[0, 1]` and `P(s) / log (1 / (s - 1)) → 1`. -/
private theorem tendsto_div_log_one_div_sub_one_sub_div_univ
    (S : Set (HeightOneSpectrum (𝓞 K))) :
    Tendsto (fun s : ℝ ↦ S.primeIdealZetaSum s / Real.log (1 / (s - 1)) -
      S.primeIdealZetaSum s / (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s)
      (𝓝[>] 1) (𝓝 0) := by
  have hratio := tendsto_primeIdealZetaSum_univ_div_log_one_div_sub_one (K := K)
  have hP : ∀ᶠ s in 𝓝[>] (1 : ℝ),
      0 < (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s :=
    tendsto_primeIdealZetaSum_univ_atTop.eventually_gt_atTop 0
  have hlim : Tendsto (fun s : ℝ ↦
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s / Real.log (1 / (s - 1)) - 1)
      (𝓝[>] 1) (𝓝 0) := by
    simpa using hratio.sub_const 1
  refine squeeze_zero_norm' ?_ (by simpa only [norm_zero] using hlim.norm)
  filter_upwards [hP] with s hs
  -- The difference is the ratio `P_S / P ∈ [0, 1]` times `P / log (1 / (s - 1)) - 1`.
  have heq : S.primeIdealZetaSum s / Real.log (1 / (s - 1)) -
      S.primeIdealZetaSum s / (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s =
      S.primeIdealZetaSum s / (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s *
        ((Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s /
          Real.log (1 / (s - 1)) - 1) := by
    rw [mul_sub, mul_one, div_mul_div_cancel₀ hs.ne']
  rw [heq, norm_mul, Real.norm_of_nonneg (primeIdealZetaSum_div_univ_nonneg S s)]
  exact mul_le_of_le_one_left (norm_nonneg (_ : ℝ)) (primeIdealZetaSum_div_univ_le_one S s)

/-- **Lower Dirichlet-density bounds in logarithmic normalization.** `δ` is a lower
Dirichlet-density bound for `S` exactly when, for every `ε > 0`, eventually as `s → 1⁺`,
`δ - ε < P_S(s) / log (1 / (s - 1))`. -/
theorem isLowerDirichletDensityBound_iff_eventually_lt_div_log_one_div_sub_one
    (S : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ) :
    IsLowerDirichletDensityBound S δ ↔ ∀ ε, 0 < ε → ∀ᶠ s : ℝ in 𝓝[>] 1,
      δ - ε < S.primeIdealZetaSum s / Real.log (1 / (s - 1)) := by
  have hdiff := tendsto_div_log_one_div_sub_one_sub_div_univ S
  rw [isLowerDirichletDensityBound_iff]
  constructor
  · intro h ε hε
    filter_upwards [h (ε / 2) (half_pos hε),
      (tendsto_order.1 hdiff).1 (-(ε / 2)) (by linarith)] with s hs hd
    linarith
  · intro h ε hε
    filter_upwards [h (ε / 2) (half_pos hε),
      (tendsto_order.1 hdiff).2 (ε / 2) (half_pos hε)] with s hs hd
    linarith

/-- **Upper Dirichlet-density bounds in logarithmic normalization.** `δ` is an upper
Dirichlet-density bound for `S` exactly when, for every `ε > 0`, eventually as `s → 1⁺`,
`P_S(s) / log (1 / (s - 1)) < δ + ε`. -/
theorem isUpperDirichletDensityBound_iff_eventually_div_log_one_div_sub_one_lt
    (S : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ) :
    IsUpperDirichletDensityBound S δ ↔ ∀ ε, 0 < ε → ∀ᶠ s : ℝ in 𝓝[>] 1,
      S.primeIdealZetaSum s / Real.log (1 / (s - 1)) < δ + ε := by
  have hdiff := tendsto_div_log_one_div_sub_one_sub_div_univ S
  rw [isUpperDirichletDensityBound_iff]
  constructor
  · intro h ε hε
    filter_upwards [h (ε / 2) (half_pos hε),
      (tendsto_order.1 hdiff).2 (ε / 2) (half_pos hε)] with s hs hd
    linarith
  · intro h ε hε
    filter_upwards [h (ε / 2) (half_pos hε),
      (tendsto_order.1 hdiff).1 (-(ε / 2)) (by linarith)] with s hs hd
    linarith

open scoped Classical in
/-- **The prime-ideal zeta sum as a complex indicator sum.** For real `t`, the sum `P_S(t)` of
`N(𝔭) ^ (-t)` over `S`, cast to `ℂ`, is the sum over all height-one primes of the indicator of `S`
divided by `N(𝔭) ^ t`. -/
theorem ofReal_primeIdealZetaSum (S : Set (HeightOneSpectrum (𝓞 K))) (t : ℝ) :
    (S.primeIdealZetaSum t : ℂ) = ∑' P : HeightOneSpectrum (𝓞 K),
      (if P ∈ S then 1 else 0) / (Ideal.absNorm P.asIdeal : ℂ) ^ (t : ℂ) := by
  rw [Set.primeIdealZetaSum_def,
    tsum_subtype S fun P ↦ (Ideal.absNorm P.asIdeal : ℝ) ^ (-t), Complex.ofReal_tsum]
  refine tsum_congr fun P ↦ ?_
  by_cases h : P ∈ S <;>
    simp [h, Real.rpow_neg (Nat.cast_nonneg _), Complex.ofReal_cpow (Nat.cast_nonneg _)]

/-- **The prime-ideal zeta sum as a convergent complex series.** For real `t > 1`, the series over
all height-one primes of the indicator of `S` divided by `N(𝔭) ^ t` converges to `P_S(t)`, cast
to `ℂ`. -/
theorem hasSum_indicator_one_div_absNorm_cpow (S : Set (HeightOneSpectrum (𝓞 K))) {t : ℝ}
    (ht : 1 < t) :
    HasSum (fun P : HeightOneSpectrum (𝓞 K) ↦
        S.indicator 1 P / (Ideal.absNorm P.asIdeal : ℂ) ^ (t : ℂ))
      (S.primeIdealZetaSum t : ℂ) := by
  have hfun : (fun P : HeightOneSpectrum (𝓞 K) ↦
      S.indicator 1 P / (Ideal.absNorm P.asIdeal : ℂ) ^ (t : ℂ)) =
      fun P ↦ ((S.indicator (fun P ↦ (Ideal.absNorm P.asIdeal : ℝ) ^ (-t)) P : ℝ) : ℂ) := by
    funext P
    by_cases h : P ∈ S <;>
      simp [h, Real.rpow_neg (Nat.cast_nonneg _), Complex.ofReal_cpow (Nat.cast_nonneg _)]
  rw [hfun, Set.primeIdealZetaSum_def,
    tsum_subtype S fun P ↦ (Ideal.absNorm P.asIdeal : ℝ) ^ (-t)]
  exact Complex.hasSum_ofReal.mpr
    ((summable_absNorm_rpow_primes_of_one_lt ht).indicator S).hasSum

end NumberField.Set
