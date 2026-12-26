/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Levy.Gaussian
public import TauCeti.Probability.GaltonWatson.Forest
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Analysis.Bochner.CharFun.Support
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Probability.GaltonWatson.TailBounds
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.LocalLimit.FirstHit
import TauCeti.Probability.LocalLimit.RealLattice

/-!
# The total progeny of Galton–Watson processes with several ancestors

Let `ν` be an offspring law on `ℕ` of span `d`, mean `m` and variance `σ²`, and let `|F_r|` be the
total number of vertices of `r` independent Bienaymé–Galton–Watson (BGW) trees with offspring law
`ν`. By `MeasureTheory.Measure.markovChainLaw_gwKernel_totalProgeny_eq_bgwForestLaw` this is also
the total progeny of the Galton–Watson process started from `r` individuals. This file gives the
asymptotics of `P(|F_r| = n)`, uniformly in one of the two parameters.

* As `n → ∞`, uniformly over all `r ≡ n (mod d)`,
  `|(√n / d) n P(|F_r| = n) - r g((n - r - n m) / √n)| ≤ ε r`, where `g` is the density of
  `N(0, σ²)`. The error is proportional to `r`, so the estimate is informative both for fixed `r`
  and for `r` of order `√n`.
* If `ν` is critical, then for fixed `r`, `n^(3/2) P(|F_r| = n) → r d / √(2πσ²)` as `n → ∞` along
  `n ≡ r (mod d)`. For `r = 1` this is the asymptotics of the size of one tree.
* If `ν` is critical of finite variance `σ² > 0`, then as `r → ∞`, uniformly over all
  `n ≡ r (mod d)`, `(r² / d) P(|F_r| = n) - ℓ(n / r²) → 0`, where `ℓ` is the density of the Lévy
  law of location `0` and scale `1 / σ²`. This law is stable of index `1/2`: `|F_r|` is a sum of `r`
  independent copies of the size `|T|` of one tree, and `P(|T| ≥ n)` is of order `n^(-1/2)`.

## Proof

`|F_r|` has the law of the first time at which the walk with steps `x i - 1`, started at `r`, is at
`0`, where the `x i` are independent offspring numbers
(`MeasureTheory.Measure.bgwForestLaw_sum_vertexCount_eq_firstHit`). So a local limit theorem for the
sums of the steps, with any norming, centering and limit function, gives one for `|F_r|`, by the
transfer `ProbabilityTheory.iIndepFun.localLimit_firstHit_of_localLimit` to first passage times.
Gnedenko's theorem for the steps then gives the first statement. When `ν` does not charge `0`, the
steps need not have maximal span `d` on `-1 + dℤ` (for `ν` uniform on `{1, 3}`, `d = 1` but the
steps `0` and `2` have maximal span `2`), but then the trees are infinite and both terms are small.

For the Lévy limit, put `w = r / √n`. Then `ℓ(n / r²) = w³ g(w)`, and the first statement multiplied
by `w³ / r` gives the claim for `w ≤ K`. For `w ≥ K` both terms are small, by the Gaussian bound
`MeasureTheory.Measure.exists_natCast_mul_sqrt_mul_bgwForestLaw_real_sum_vertexCount_le_mul_exp`.

## Main results

* `MeasureTheory.Measure.localLimit_bgwForestLaw_sum_vertexCount_of_localLimit`: the estimate
  uniform in the number of trees, from a local limit theorem for the walk with an arbitrary norming,
  centering and limit function.
* `MeasureTheory.Measure.localLimit_bgwForestLaw_sum_vertexCount`: this estimate at the scale `√n`,
  for every offspring law.
* `MeasureTheory.Measure.tendsto_mul_sqrt_mul_bgwForestLaw_sum_vertexCount`: the limit for a fixed
  number of trees.
* `MeasureTheory.Measure.localLimit_bgwForestLaw_sum_vertexCount_levyPDFReal`: the Lévy limit as the
  number of trees tends to infinity.

For offspring laws in the domain of attraction of any stable law, the corresponding estimate is
`ProbabilityTheory.iIndepFun.localLimit_bgwForestLaw_sum_vertexCount_of_tendstoInDistribution`.

## References

* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV (2013), Lemma 3 (i), p. 550, for the
  first statement with `r` of the order of the norming constants.
* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Theorem 4.2.1, p. 121, for the general local limit theorem in a stable
  domain of attraction, of which the last statement is a case.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean, module
  `BGW.StableTrees.ForestLocalLimitLocal`, theorem `BGW.StableTrees.forestLocalLimit_uniform`: an
  earlier Lean formalization of a local limit theorem for forests, for critical offspring laws in a
  stable domain of attraction, uniform over `n` of the order of `N` and `r` at most of the order of
  the norming constant at `N`, as `N → ∞`. The statements and proofs here are not adapted from it.
-/

public section

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped NNReal Topology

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
/-- If the offspring law `ν` does not charge `0`, a random variable of law `ν` is almost surely at
least `1`. -/
theorem _root_.ProbabilityTheory.HasLaw.ae_one_le_of_apply_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} (hX : HasLaw X ν P) (h0 : ν {0} = 0) : ∀ᵐ ω ∂P, 1 ≤ X ω :=
  (hX.ae_iff .of_discrete).2 (by simpa [ae_iff] using h0)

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
  have hcast := hiid.comp (f := (Nat.cast : ℕ → ℝ)) .of_discrete
  have hvar : Var[fun x : ℕ → ℕ ↦ (x 0 : ℝ); infinitePi fun _ ↦ ν] = Var[fun k : ℕ ↦ (k : ℝ); ν] :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0).variance_fun_comp .of_discrete
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := fun i (x : ℕ → ℕ) ↦ (x i : ℝ)) HasLaw.id
    (memLp_two_of_variance_ne_zero (hcast.hasLaw 0).aemeasurable.aestronglyMeasurable
      (hvar.trans_ne hv)) hcast.iIndepFun fun i ↦ hcast.identDistrib i 0
  simp only [integral_natCast_eval_infinitePi, hvar, ← div_eq_inv_mul] at hclt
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
    rw [integral_sub_one_eval_infinitePi (offspringMean_lt_top_iff.1 (by simp [hcrit])) 0,
      integral_natCast_eq_toReal_lintegral, ← offspringMean_def, hcrit, ENNReal.toReal_one,
      sub_self]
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

/-! ### The Lévy limit as the number of trees tends to infinity -/

/-- The Lévy density of scale `1 / v` at `n / r²`, in terms of `w = r / √n`. -/
private theorem levyPDFReal_div_sq (v : ℝ≥0) (n r : ℕ) :
    levyPDFReal 0 (v : ℝ)⁻¹ (n / r ^ 2) =
      (r / √(n : ℝ)) ^ 3 * gaussianPDFReal 0 v (r / √(n : ℝ)) := by
  have hw : (0 : ℝ) ≤ r / √(n : ℝ) := by positivity
  have hx : (n : ℝ) / r ^ 2 = ((r / √(n : ℝ)) ^ 2)⁻¹ := by
    rw [div_pow, Real.sq_sqrt n.cast_nonneg, inv_div]
  have hpow : (((r / √(n : ℝ)) ^ 2)⁻¹) ^ (-(3 / 2 : ℝ)) = (r / √(n : ℝ)) ^ 3 := by
    rw [Real.rpow_neg_eq_inv_rpow, inv_inv, ← Real.rpow_natCast_mul hw]
    norm_num
  rw [levyPDFReal_zero_inv_eq_rpow_mul_gaussianPDFReal, hx, hpow, Real.sqrt_inv, Real.sqrt_sq hw,
    inv_inv]

/-- For a critical law of finite variance and `w = r / √n` large, both terms of
`localLimit_bgwForestLaw_sum_vertexCount_levyPDFReal` are small, uniformly in `n`. -/
private theorem exists_forall_le_of_le_div_sqrt (hcrit : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n r : ℕ, K ≤ r / √(n : ℝ) →
      r ^ 2 / ν.offspringSpan * (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} ≤ ε ∧
      (r / √(n : ℝ)) ^ 3 * gaussianPDFReal 0 (Var[fun k : ℕ ↦ (k : ℝ); ν]).toNNReal
        (r / √(n : ℝ)) ≤ ε := by
  have hd : (0 : ℝ) < ν.offspringSpan :=
    Nat.cast_pos.2 (offspringSpan_pos_of_offspringMean_ne_zero (by simp [hcrit]))
  obtain ⟨C, c, _hC0, hc, hC⟩ :=
    exists_natCast_mul_sqrt_mul_bgwForestLaw_real_sum_vertexCount_le_mul_exp hcrit.ge hν
  set d := ν.offspringSpan
  set v := (Var[fun k : ℕ ↦ (k : ℝ); ν]).toNNReal
  have hlim : Tendsto (fun w : ℝ ↦ C / d * (|w| ^ (3 : ℝ) * Real.exp (-c * w ^ 2)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hc 3).mono_left
      atTop_le_cocompact).const_mul (C / d : ℝ)
  have hgauss : Tendsto (fun w : ℝ ↦ |w - 0| ^ (3 : ℝ) * gaussianPDFReal 0 v w) atTop (𝓝 0) :=
    (tendsto_rpow_abs_sub_mul_gaussianPDFReal_cocompact 0 v 3).mono_left atTop_le_cocompact
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((hlim.eventually_le_const hε).and (hgauss.eventually_le_const hε))
  refine ⟨max K 1, by positivity, fun n r hr ↦ ?_⟩
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn ↦
    absurd ((le_max_right K 1).trans hr) (by simp [hn])
  obtain ⟨h1, h2⟩ := hK _ ((le_max_left _ _).trans hr)
  have hw : 0 ≤ r / √(n : ℝ) := by positivity
  rw [abs_of_nonneg hw, Real.rpow_ofNat] at h1
  rw [sub_zero, abs_of_nonneg hw, Real.rpow_ofNat] at h2
  refine ⟨le_trans ?_ h1, h2⟩
  set p := (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n}
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n.cast_nonneg
  calc r ^ 2 / d * p = r ^ 2 / (d * (n * √(n : ℝ))) * (n * √(n : ℝ) * p) := by field_simp
    _ ≤ r ^ 2 / (d * (n * √(n : ℝ))) * (C * r * Real.exp (-(c * r ^ 2 / n))) :=
        mul_le_mul_of_nonneg_left (hC n r) (by positivity)
    _ = C / d * ((r / √(n : ℝ)) ^ 3 * Real.exp (-c * (r / √(n : ℝ)) ^ 2)) := by
        rw [div_pow _ _ 2, hsq, div_pow _ _ 3, pow_succ (√(n : ℝ)), hsq, neg_mul, mul_div_assoc c]
        ring

/-- **The local limit theorem for the total progeny of many ancestors.** Let `ν` be a critical
offspring law of span `d` and finite variance `σ²`, and let `F_r` be a forest of `r` independent BGW
trees. Then, uniformly over the `n ≡ r (mod d)`, `(r² / d) P(|F_r| = n) - ℓ(n / r²) → 0` as `r → ∞`,
where `ℓ` is the density of the Lévy law of location `0` and scale `1 / σ²`, a stable law of index
`1/2`. For `ν = δ₁` both terms are `0`. The variance has to be finite: otherwise `|F_r|` is of
smaller order than `r²`. -/
theorem localLimit_bgwForestLaw_sum_vertexCount_levyPDFReal (hcrit : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    ∀ ε > 0, ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, n ≡ r [MOD ν.offspringSpan] →
      |r ^ 2 / ν.offspringSpan *
          (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} -
        levyPDFReal 0 (Var[fun k : ℕ ↦ (k : ℝ); ν])⁻¹ (n / r ^ 2)| ≤ ε := by
  intro ε hε
  obtain ⟨K, hK, hfar⟩ := exists_forall_le_of_le_div_sqrt ν hcrit hν hε
  have hmean : ∫ k, (k : ℝ) ∂ν = 1 := by
    rw [integral_natCast_eq_toReal_lintegral, ← offspringMean_def, hcrit, ENNReal.toReal_one]
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (localLimit_bgwForestLaw_sum_vertexCount ν (ε / K ^ 3) (by positivity))
  have hv := Real.coe_toNNReal _ (variance_nonneg (fun k : ℕ ↦ (k : ℝ)) ν)
  set v := (Var[fun k : ℕ ↦ (k : ℝ); ν]).toNNReal
  rw [← hv]
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ⌈K * √(N : ℝ)⌉₊] with r hr hrN n hnr
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [measureReal_def, bgwForestLaw_sum_vertexCount_eq_zero_of_lt ν hr]
    simpa using hε.le
  rw [levyPDFReal_div_sq]
  have _hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hg := gaussianPDFReal_nonneg 0 v (r / √(n : ℝ))
  rcases le_total K (r / √(n : ℝ)) with hw | hw
  · -- Few vertices for the number of trees: both terms are small.
    obtain ⟨h1, h2⟩ := hfar n r hw
    rw [abs_le]
    constructor <;>
      linarith [show 0 ≤ (r / √(n : ℝ)) ^ 3 * gaussianPDFReal 0 v (r / √(n : ℝ)) by positivity,
        show 0 ≤ r ^ 2 / (ν.offspringSpan : ℝ) *
          (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} by positivity]
  · -- Otherwise `n` is large, and the uniform theorem applies.
    have hNn : N ≤ n := by
      have h1 := (Nat.ceil_le.1 hrN).trans ((div_le_iff₀ (by positivity)).1 hw)
      exact_mod_cast (Real.sqrt_le_sqrt_iff n.cast_nonneg).1 (le_of_mul_le_mul_left h1 hK)
    have h := hN n hNn r hnr
    rw [hmean, mul_one, sub_sub_cancel_left, neg_div, gaussianPDFReal_zero_neg] at h
    set p := (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n}
    set g := gaussianPDFReal 0 v (r / √(n : ℝ))
    set w := r / √(n : ℝ) with hwdef
    have hw0 : 0 < w := by positivity
    have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n.cast_nonneg
    calc |r ^ 2 / ν.offspringSpan * p - w ^ 3 * g|
        = |w ^ 3 / r * (√(n : ℝ) / ν.offspringSpan * n * p - r * g)| := by
          congr 1
          have hkey : w ^ 3 / r * (√(n : ℝ) * n) = r ^ 2 := by
            rw [hwdef, div_pow, pow_succ (√(n : ℝ)), hsq]
            field_simp
          rw [mul_sub, show w ^ 3 / r * (r * g) = w ^ 3 * g by field_simp]
          linear_combination (-(p / ν.offspringSpan)) * hkey
      _ = w ^ 3 / r * |√(n : ℝ) / ν.offspringSpan * n * p - r * g| := by
          rw [abs_mul, abs_of_pos (by positivity)]
      _ ≤ K ^ 3 / r * (ε / K ^ 3 * r) := by gcongr
      _ = ε := by field_simp

end MeasureTheory.Measure
