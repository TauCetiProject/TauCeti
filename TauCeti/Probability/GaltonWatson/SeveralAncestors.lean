/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.GaltonWatson.Forest
import TauCeti.Analysis.Bochner.CharFun.Support
import TauCeti.Probability.CentralLimitTheorem.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.LocalLimit.FirstHit
import TauCeti.Probability.LocalLimit.RealLattice

/-!
# The total progeny of Galton–Watson processes with several ancestors

Let `ν` be an offspring law on `ℕ` of span `d`, mean `m` and variance `σ²`, and let `|F_r|` be the
total number of vertices of `r` independent Bienaymé–Galton–Watson (BGW) trees with offspring law
`ν`. By `MeasureTheory.Measure.markovChainLaw_gwKernel_totalProgeny_eq_bgwForestLaw` this is also
the total progeny of the Galton–Watson process started from `r` individuals. This file gives the
asymptotics of `P(|F_r| = n)` as `n → ∞`, uniformly in `r`.

* As `n → ∞`, uniformly over all `r ≡ n (mod d)`,
  `|(√n / d) n P(|F_r| = n) - r g((n - r - n m) / √n)| ≤ ε r`, where `g` is the density of
  `N(0, σ²)`. The error is proportional to `r`, so the estimate is informative both for fixed `r`
  and for `r` of order `√n`.
* If `ν` is critical, then for fixed `r`, `n^(3/2) P(|F_r| = n) → r d / √(2πσ²)` as `n → ∞` along
  `n ≡ r (mod d)`. For `r = 1` this is the asymptotics of the size of one tree.

The asymptotics as `r → ∞`, uniformly in `n`, are in
`TauCeti.Probability.GaltonWatson.LocalLimit.ManyAncestors`.

## Proof

`|F_r|` has the law of the first time at which the walk with steps `x i - 1`, started at `r`, is at
`0`, where the `x i` are independent offspring numbers
(`MeasureTheory.Measure.bgwForestLaw_sum_vertexCount_eq_firstHit`). So a local limit theorem for the
sums of the steps, with any norming, centering and limit function, gives one for `|F_r|`, by the
transfer `ProbabilityTheory.iIndepFun.localLimit_firstHit_of_localLimit` to first passage times.
Gnedenko's theorem for the steps then gives the first statement. When `ν` does not charge `0`, the
steps need not have maximal span `d` on `-1 + dℤ` (for `ν` uniform on `{1, 3}`, `d = 1` but the
steps `0` and `2` have maximal span `2`), but then the trees are infinite and both terms are small.

## Main results

* `MeasureTheory.Measure.localLimit_bgwForestLaw_sum_vertexCount_of_localLimit`: the estimate
  uniform in the number of trees, from a local limit theorem for the walk with an arbitrary norming,
  centering and limit function.
* `MeasureTheory.Measure.localLimit_bgwForestLaw_sum_vertexCount`: this estimate at the scale `√n`,
  for every offspring law.
* `MeasureTheory.Measure.tendsto_mul_sqrt_mul_bgwForestLaw_sum_vertexCount`: the limit for a fixed
  number of trees.

For offspring laws in the domain of attraction of any stable law, the corresponding estimate is
`ProbabilityTheory.iIndepFun.localLimit_bgwForestLaw_sum_vertexCount_of_tendstoInDistribution`.

## References

* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV (2013), Lemma 3 (i), p. 550, for the
  first statement with `r` of the order of the norming constants.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean, module
  `BGW.StableTrees.ForestLocalLimitLocal`, theorem `BGW.StableTrees.forestLocalLimit_uniform`: an
  earlier Lean formalization of a local limit theorem for forests, for critical offspring laws in a
  stable domain of attraction, uniform over `n` of the order of `N` and `r` at most of the order of
  the norming constant at `N`, as `N → ∞`. The statements and proofs here are not adapted from it.
-/

public section

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped Topology

namespace MeasureTheory.Measure

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-! ### Uniform in the number of trees -/

variable {ν} in
/-- **From the local limit theorem for the walk to that for the total progeny.** Let `ν` be an
offspring law of span `d`, let `Sₙ` be the sum of `n` independent steps `x i - 1`, where the `x i`
have law `ν`, and let `F_r` be a forest of `r` independent BGW trees. Suppose that, uniformly over
the integers `j ≡ -n (mod d)`, `(a n / d) P(Sₙ = j) - g((j - b n) / a n) → 0`. Then for every
`ε > 0`, for all large `n` and all `r ≡ n (mod d)`,
`|(a n / d) n P(|F_r| = n) - r g((-r - b n) / a n)| ≤ ε r`. The norming `a`, the centering `b` and
the function `g` are arbitrary. -/
theorem localLimit_bgwForestLaw_sum_vertexCount_of_localLimit {a b : ℕ → ℝ} {g : ℝ → ℝ}
    (hloc : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, (ν.offspringSpan : ℤ) ∣ j + n →
      |a n / ν.offspringSpan * (infinitePi fun _ : ℕ ↦ ν).real
          {x | ∑ i ∈ Finset.range n, ((x i : ℤ) - 1) = j} - g ((j - b n) / a n)| ≤ ε) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≡ r [MOD ν.offspringSpan] →
      |a n / ν.offspringSpan * n *
          (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} -
        r * g ((-r - b n) / a n)| ≤ ε * r := by
  intro ε hε
  have hiid := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    (f := fun k : ℕ ↦ (k : ℤ) - 1) .of_discrete
  filter_upwards [iIndepFun.localLimit_firstHit_of_localLimit (c := -1)
    (Y := fun i (x : ℕ → ℕ) ↦ (x i : ℤ) - 1) hiid.iIndepFun (fun i ↦ hiid.identDistrib i 0)
    (ae_of_all _ fun x ↦ by omega) (by simpa using hloc) ε hε] with n hn r hr
  have h := hn r (by simpa [← sub_eq_add_neg] using Nat.modEq_iff_dvd.1 hr)
  rwa [measureReal_def, bgwForestLaw_sum_vertexCount_eq_firstHit, ← measureReal_def]

variable {ν} in
omit [IsProbabilityMeasure ν] in
/-- When `ν` does not charge `0`, trees are infinite, so for `n ≠ 0` the event `|F_r| = n` has
probability `0`. The estimate `|A · P(|F_r| = n) - r z| ≤ ε r` of the local limit theorems for
`|F_r|` then holds for every factor `A` as soon as the limit term satisfies `|z| ≤ ε`. -/
theorem abs_mul_bgwForestLaw_real_sum_vertexCount_sub_le_of_apply_zero (h0 : ν {0} = 0) {n : ℕ}
    (hn : n ≠ 0) (r : ℕ) (A : ℝ) {z ε : ℝ} (hz : |z| ≤ ε) :
    |A * (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} - r * z| ≤ ε * r := by
  have hzero : bgwForestLaw ν r {F | ∑ i, (F i).vertexCount = n} = 0 := by
    by_cases hν : IsProbabilityMeasure ν
    · exact bgwForestLaw_sum_vertexCount_eq_zero_of_apply_zero_of_ne_zero h0 r hn
    -- Otherwise `bgwLaw ν = 0` by convention, and the forest of no tree has `0` vertices.
    rcases eq_or_ne r 0 with rfl | hr
    · simp [eq_comm (a := (0 : ℕ∞)), hn]
    · refine measure_mono_null (Set.subset_univ _) ?_
      rw [bgwForestLaw_def, bgwLaw_of_not_isProbabilityMeasure hν, pi_univ]
      simp [hr]
  rw [measureReal_def, hzero, ENNReal.toReal_zero, mul_zero, zero_sub, abs_neg, abs_mul,
    Nat.abs_cast, mul_comm ε]
  gcongr

/-- When `ν` does not charge `0`, trees are infinite, and the limit term is small too: either the
variance is `0`, or the central limit theorem holds for sums which are at least `n`. -/
private theorem eventually_gaussianPDFReal_le_of_apply_zero (h0 : ν {0} = 0) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      gaussianPDFReal 0 (Var[fun k : ℕ ↦ (k : ℝ); ν]).toNNReal
        ((n - r - n * ∫ k, (k : ℝ) ∂ν) / √(n : ℝ)) ≤ ε := by
  intro ε hε
  rcases eq_or_ne (Var[fun k : ℕ ↦ (k : ℝ); ν]) 0 with hv | hv
  · exact .of_forall fun n r ↦ by simp [hv, hε.le]
  have hiid := ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have hclt := (memLp_two_of_variance_ne_zero (.of_discrete (μ := ν))
    hv).tendstoInDistribution_sum_comp_eval_infinitePi
  rw [← charFunDensity_gaussianReal]
  filter_upwards [hclt.eventually_forall_le_sub_div_charFunDensity_le
    (fun i ↦ ((hiid.hasLaw i).ae_one_le_of_apply_zero h0).mono fun _ ↦ Nat.one_le_cast.2)
    ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity) hε] with n hn r
  exact hn _ (by gcongr; simp)

/-- **The local limit theorem for the total progeny, uniformly in the number of ancestors.** Let `ν`
be an offspring law of span `d`, mean `m` and variance `σ²`, let `F_r` be a forest of `r`
independent BGW trees, and let `g` be the density of `N(0, σ²)`. Then for every `ε > 0`, for all
large `n` and all `r ≡ n (mod d)`, `|(√n / d) n P(|F_r| = n) - r g((n - r - n m) / √n)| ≤ ε r`. No
moment is assumed: if `ν` has no finite second moment, then `σ² = 0` by the convention of
`variance`, and `g = 0`. For `ν = δ₀`, where `d = 0`, both terms are `0`. -/
theorem localLimit_bgwForestLaw_sum_vertexCount :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≡ r [MOD ν.offspringSpan] →
      |√(n : ℝ) / ν.offspringSpan * n *
          (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} -
        r * gaussianPDFReal 0 (Var[fun k : ℕ ↦ (k : ℝ); ν]).toNNReal
          ((n - r - n * ∫ k, (k : ℝ) ∂ν) / √(n : ℝ))| ≤ ε * r := by
  intro ε hε
  by_cases h0 : ν {0} = 0
  · filter_upwards [eventually_gaussianPDFReal_le_of_apply_zero ν h0 ε hε, eventually_ne_atTop 0]
      with n hn hn0 r _
    exact abs_mul_bgwForestLaw_real_sum_vertexCount_sub_le_of_apply_zero h0 hn0 r _
      ((abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)).trans_le (hn r))
  rcases eq_or_ne ν.offspringSpan 0 with hd | hd
  · have hae : (fun k : ℕ ↦ (k : ℝ)) =ᵐ[ν] 0 := ae_iff_of_countable.2 fun k hk ↦ by
      simpa using offspringSpan_eq_zero_iff.1 hd k hk
    exact .of_forall fun n r _ ↦ by
      simpa [hd, variance_congr hae] using mul_nonneg hε.le r.cast_nonneg
  have hiid := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    (f := fun k : ℕ ↦ (k : ℤ) - 1) .of_discrete
  have hloc := localLimit_lattice_of_hasMaximalSpan (fun i (x : ℕ → ℕ) ↦ (x i : ℤ) - 1)
    hiid.iIndepFun (fun i ↦ hiid.identDistrib i 0)
    (hasMaximalSpan_map_sub_one_eval_infinitePi h0 hd 0)
  rw [variance_sub_one_eval_infinitePi] at hloc
  filter_upwards [localLimit_bgwForestLaw_sum_vertexCount_of_localLimit (ν := ν)
    (a := fun n ↦ √(n : ℝ))
    (b := fun n ↦ n * ∫ x : ℕ → ℕ, (((x 0 : ℤ) - 1 : ℤ) : ℝ) ∂infinitePi fun _ : ℕ ↦ ν)
    (g := gaussianPDFReal 0 (Var[fun k : ℕ ↦ (k : ℝ); ν]).toNNReal) (fun δ hδ ↦ by
      filter_upwards [hloc δ hδ] with n hn j ⟨i, hi⟩
      obtain rfl : j = n * (-1) + ν.offspringSpan * i := by linarith
      simpa using hn i) ε hε] with n hn r hr
  convert hn r hr using 4
  -- The two centerings agree, unless `ν` has no finite mean and the density is `0`.
  by_cases hint : Integrable (fun k : ℕ ↦ (k : ℝ)) ν
  · rw [integral_sub_one_eval_infinitePi hint 0]
    congr 2
    ring
  · have hv : Var[fun k : ℕ ↦ (k : ℝ); ν] = 0 :=
      variance_of_not_memLp .of_discrete fun h ↦ hint (h.integrable one_le_two)
    simp [hv]

/-! ### A fixed number of trees -/

/-- **The size of a critical BGW forest.** For a critical offspring law `ν` of span `d` and variance
`σ²`, the total number of vertices of `r` independent BGW trees satisfies
`n^(3/2) P(|F_r| = n) → r d / √(2πσ²)` as `n → ∞` along `n ≡ r (mod d)`. No second moment is
assumed: when the variance is infinite, or `ν = δ₁`, the real variance is `0` and the limit is `0`.
-/
theorem tendsto_mul_sqrt_mul_bgwForestLaw_sum_vertexCount (hcrit : ν.offspringMean = 1) (r : ℕ) :
    Tendsto (fun n : ℕ ↦ n * √(n : ℝ) *
        (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n})
      (atTop ⊓ 𝓟 {n | n ≡ r [MOD ν.offspringSpan]})
      (𝓝 (r * (ν.offspringSpan / √(2 * Real.pi * Var[fun k : ℕ ↦ (k : ℝ); ν])))) := by
  by_cases h0 : ν {0} = 0
  · -- The offspring law is `δ₁`, and the trees are infinite.
    have hν := eq_dirac_one_of_offspringMean_le_one hcrit.le h0
    have hzero (n : ℕ) : n * √(n : ℝ) *
        (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} = 0 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [measureReal_def,
          bgwForestLaw_sum_vertexCount_eq_zero_of_apply_zero_of_ne_zero h0 r hn]
    simp only [hzero]
    simpa [hν, variance_dirac] using tendsto_const_nhds
  have hd := (offspringSpan_pos_of_offspringMean_ne_zero (ν := ν) (by simp [hcrit])).ne'
  have hmean : ∫ x : ℕ → ℕ, (((x 0 : ℤ) - 1 : ℤ) : ℝ) ∂infinitePi (fun _ : ℕ ↦ ν) = 0 := by
    rw [integral_sub_one_eval_infinitePi (integrable_natCast_of_offspringMean_eq_one hcrit) 0,
      integral_natCast_eq_one_of_offspringMean_eq_one hcrit, sub_self]
  have hiid := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    (f := fun k : ℕ ↦ (k : ℤ) - 1) .of_discrete
  have h := iIndepFun.tendsto_mul_sqrt_mul_measureReal_firstHit
    (Y := fun i (x : ℕ → ℕ) ↦ (x i : ℤ) - 1) hiid.iIndepFun
    (fun i ↦ hiid.identDistrib i 0) (ae_of_all _ fun x ↦ by omega)
    (hasMaximalSpan_map_sub_one_eval_infinitePi h0 hd 0) hmean r
  have hset : {n : ℕ | (ν.offspringSpan : ℤ) ∣ r + n * (-1)} = {n | n ≡ r [MOD ν.offspringSpan]} :=
    Set.ext fun n ↦ by simp [Nat.modEq_iff_dvd, sub_eq_add_neg]
  rw [hset, variance_sub_one_eval_infinitePi, gaussianPDFReal_self,
    Real.coe_toNNReal _ (variance_nonneg _ _), mul_right_comm, mul_comm, ← div_eq_mul_inv] at h
  simpa only [measureReal_def, bgwForestLaw_sum_vertexCount_eq_firstHit] using h

end MeasureTheory.Measure
