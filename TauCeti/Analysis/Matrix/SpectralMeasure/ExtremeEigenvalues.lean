/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import Mathlib.MeasureTheory.Measure.Support

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# Extreme eigenvalues and weak spectral limits

The empirical spectral measure of a Hermitian matrix charges a set exactly when some eigenvalue
lies in it (`Matrix.IsHermitian.spectralMeasure_pos_iff`). Consequently, if the empirical spectral
measures of a family of Hermitian matrices converge weakly to a probability measure `μ`, then
every point of the support of `μ` is eventually approximated by eigenvalues. In particular the
largest eigenvalue is eventually larger than any number below a point of the support, and the
smallest eigenvalue is eventually smaller than any number above one.

These are the lower halves of edge limit theorems: weak convergence alone gives
`liminf λ_max ≥ sup (supp μ)` and `limsup λ_min ≤ inf (supp μ)`. The matching upper bounds are
not consequences of weak convergence, since a vanishing proportion of outlying eigenvalues does
not affect the weak limit. The statements are written with eventual strict inequalities rather
than with `liminf` and `limsup`, which on `ℝ` need boundedness side conditions.

The Euclidean operator norm bounds the absolute value of every eigenvalue, so it supplies the
missing upper bounds for both extremes at once: if `x` and `-x` lie in the support and the
operator norms are eventually below every `c > x`, the largest and smallest eigenvalues converge
to `x` and `-x`.

## Main statements

* `Matrix.eventually_exists_eigenvalues₀_mem_of_tendsto_spectralMeasure`: every neighbourhood of
  a point of the support of a weak spectral limit eventually contains an eigenvalue.
* `Matrix.eventually_lt_eigenvalues₀_zero_of_tendsto_spectralMeasure`,
  `Matrix.eventually_eigenvalues₀_card_sub_one_lt_of_tendsto_spectralMeasure`: the largest
  eigenvalue eventually exceeds every `c` below a point of the support, and the smallest is
  eventually below every `c` above one.
* `Filter.Tendsto.card_eigenvalues₀_mem_atTop_of_spectralMeasure`: if the sizes tend to infinity,
  then so does the number of eigenvalues in every neighbourhood of a point of the support. The
  one-sided forms `Filter.Tendsto.card_lt_eigenvalues₀_atTop_of_spectralMeasure` and
  `Filter.Tendsto.card_eigenvalues₀_lt_atTop_of_spectralMeasure` count the eigenvalues above every
  `c` below a point of the support, and below every `c` above one.
* `Matrix.tendsto_eigenvalues₀_zero_iff_of_tendsto_spectralMeasure`,
  `Matrix.tendsto_eigenvalues₀_card_sub_one_iff_of_tendsto_spectralMeasure`: convergence of the
  largest or smallest eigenvalue to a point of the support reduces to a one-sided bound.
* `Matrix.tendsto_eigenvalues₀_zero_and_card_sub_one_of_eventually_l2_opNorm_lt`: if `x` and `-x`
  lie in the support, eventual operator-norm bounds above `x` give convergence of the largest
  and smallest eigenvalues to `x` and `-x`.

## References

* Z. Bai and J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*,
  2nd ed., Springer, 2010, Chapter 5, where the lower bounds for the extreme eigenvalues are
  derived from the global laws.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology Matrix.Norms.L2Operator

namespace Matrix

variable {ι 𝕜 : Type*} {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [∀ i, Nonempty (n i)] [RCLike 𝕜] {l : Filter ι} {A : (i : ι) → Matrix (n i) (n i) 𝕜}
  {hA : ∀ i, (A i).IsHermitian} {μ : ProbabilityMeasure ℝ} {x : ℝ}

/-- If the empirical spectral measures of a family of Hermitian matrices converge weakly to `μ`,
then every neighbourhood of a point of the support of `μ` eventually contains an eigenvalue. -/
theorem eventually_exists_eigenvalues₀_mem_of_tendsto_spectralMeasure
    (h : Tendsto (fun i ↦ (A i).spectralMeasure (hA i)) l (𝓝 μ))
    (hx : x ∈ (μ : Measure ℝ).support) {U : Set ℝ} (hU : U ∈ 𝓝 x) :
    ∀ᶠ i in l, ∃ k, (hA i).eigenvalues₀ k ∈ U := by
  filter_upwards [ProbabilityMeasure.eventually_measure_pos_of_tendsto_of_mem_support h hx hU]
    with i hi
  exact (hA i).spectralMeasure_pos_iff.1 hi

/-- **Lower bound for the largest eigenvalue from a weak spectral limit.** If the empirical
spectral measures converge weakly to `μ` and `x` lies in the support of `μ`, then for every
`c < x` the largest eigenvalue eventually exceeds `c`. -/
theorem eventually_lt_eigenvalues₀_zero_of_tendsto_spectralMeasure
    (h : Tendsto (fun i ↦ (A i).spectralMeasure (hA i)) l (𝓝 μ))
    (hx : x ∈ (μ : Measure ℝ).support) {c : ℝ} (hc : c < x) :
    ∀ᶠ i in l, c < (hA i).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  filter_upwards [eventually_exists_eigenvalues₀_mem_of_tendsto_spectralMeasure h hx
    (Ioi_mem_nhds hc)] with i ⟨k, hk⟩
  exact hk.out.trans_le ((hA i).eigenvalues₀_antitone (Fin.mk_le_mk.2 k.val.zero_le))

/-- **The number of eigenvalues near a point of the limiting spectrum.** If the empirical spectral
measures of Hermitian matrices whose sizes tend to infinity converge weakly to `μ`, then the number
of eigenvalues in every neighbourhood of a point of the support of `μ` tends to infinity. -/
theorem _root_.Filter.Tendsto.card_eigenvalues₀_mem_atTop_of_spectralMeasure
    (h : Tendsto (fun i ↦ (A i).spectralMeasure (hA i)) l (𝓝 μ)) (hx : x ∈ (μ : Measure ℝ).support)
    (hn : Tendsto (fun i ↦ Fintype.card (n i)) l atTop) {U : Set ℝ} [DecidablePred (· ∈ U)]
    (hU : U ∈ 𝓝 x) : Tendsto (fun i ↦ #{j | (hA i).eigenvalues₀ j ∈ U}) l atTop := by
  classical
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
  refine tendsto_atTop_mono (fun i ↦ card_le_card (monotone_filter_right _ fun _ _ hj ↦ hVU hj)) ?_
  -- The proportion of eigenvalues in the open set `V` is eventually bounded below by some `ε > 0`.
  obtain ⟨ε, hε, hεμ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
    ((Measure.mem_support_iff_forall x).1 hx V (hV.mem_nhds hxV))
  have hε : 0 < (ε : ℝ) := by exact_mod_cast hε
  refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' l ?_
    ((tendsto_natCast_atTop_iff (R := ℝ).2 hn).const_mul_atTop hε))
  filter_upwards [eventually_lt_of_lt_liminf
    (hεμ.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hV))] with i hi
  have hcard : (0 : ℝ) < Fintype.card (n i) := by exact_mod_cast Fintype.card_pos
  rw [← le_div_iff₀ hcard, ← (hA i).spectralMeasure_real_apply hV.measurableSet]
  exact ((ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).1
    (by rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)])).le

/-- If the empirical spectral measures of Hermitian matrices whose sizes tend to infinity converge
weakly to `μ`, and `x` lies in the support of `μ`, then for every `c < x` the number of eigenvalues
above `c` tends to infinity. -/
theorem _root_.Filter.Tendsto.card_lt_eigenvalues₀_atTop_of_spectralMeasure
    (h : Tendsto (fun i ↦ (A i).spectralMeasure (hA i)) l (𝓝 μ)) (hx : x ∈ (μ : Measure ℝ).support)
    (hn : Tendsto (fun i ↦ Fintype.card (n i)) l atTop) {c : ℝ} (hc : c < x) :
    Tendsto (fun i ↦ #{j | c < (hA i).eigenvalues₀ j}) l atTop := by
  simpa only [Set.mem_Ioi] using
    h.card_eigenvalues₀_mem_atTop_of_spectralMeasure hx hn (Ioi_mem_nhds hc)

/-- If the empirical spectral measures of Hermitian matrices whose sizes tend to infinity converge
weakly to `μ`, and `x` lies in the support of `μ`, then for every `c > x` the number of eigenvalues
below `c` tends to infinity. -/
theorem _root_.Filter.Tendsto.card_eigenvalues₀_lt_atTop_of_spectralMeasure
    (h : Tendsto (fun i ↦ (A i).spectralMeasure (hA i)) l (𝓝 μ)) (hx : x ∈ (μ : Measure ℝ).support)
    (hn : Tendsto (fun i ↦ Fintype.card (n i)) l atTop) {c : ℝ} (hc : x < c) :
    Tendsto (fun i ↦ #{j | (hA i).eigenvalues₀ j < c}) l atTop := by
  simpa only [Set.mem_Iio] using
    h.card_eigenvalues₀_mem_atTop_of_spectralMeasure hx hn (Iio_mem_nhds hc)

/-- **Upper bound for the smallest eigenvalue from a weak spectral limit.** If the empirical
spectral measures converge weakly to `μ` and `x` lies in the support of `μ`, then for every
`c > x` the smallest eigenvalue is eventually below `c`. -/
theorem eventually_eigenvalues₀_card_sub_one_lt_of_tendsto_spectralMeasure
    (h : Tendsto (fun i ↦ (A i).spectralMeasure (hA i)) l (𝓝 μ))
    (hx : x ∈ (μ : Measure ℝ).support) {c : ℝ} (hc : x < c) :
    ∀ᶠ i in l, (hA i).eigenvalues₀ ⟨Fintype.card (n i) - 1, Nat.sub_one_lt Fintype.card_ne_zero⟩
      < c := by
  filter_upwards [eventually_exists_eigenvalues₀_mem_of_tendsto_spectralMeasure h hx
    (Iio_mem_nhds hc)] with i ⟨k, hk⟩
  exact ((hA i).eigenvalues₀_antitone (Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt k.isLt))).trans_lt hk

/-- **Edge limits reduce to one-sided bounds.** If the empirical spectral measures converge
weakly to `μ` and `x` lies in the support of `μ`, then the largest eigenvalue tends to `x` if and
only if it is eventually below every `c > x`. -/
theorem tendsto_eigenvalues₀_zero_iff_of_tendsto_spectralMeasure
    (h : Tendsto (fun i ↦ (A i).spectralMeasure (hA i)) l (𝓝 μ))
    (hx : x ∈ (μ : Measure ℝ).support) :
    Tendsto (fun i ↦ (hA i).eigenvalues₀ ⟨0, Fintype.card_pos⟩) l (𝓝 x) ↔
      ∀ c > x, ∀ᶠ i in l, (hA i).eigenvalues₀ ⟨0, Fintype.card_pos⟩ < c :=
  tendsto_order.trans (and_iff_right fun _ hc ↦
    eventually_lt_eigenvalues₀_zero_of_tendsto_spectralMeasure h hx hc)

/-- If the empirical spectral measures converge weakly to `μ` and `x` lies in the support of
`μ`, then the smallest eigenvalue tends to `x` if and only if it eventually exceeds every
`c < x`. -/
theorem tendsto_eigenvalues₀_card_sub_one_iff_of_tendsto_spectralMeasure
    (h : Tendsto (fun i ↦ (A i).spectralMeasure (hA i)) l (𝓝 μ))
    (hx : x ∈ (μ : Measure ℝ).support) :
    Tendsto (fun i ↦ (hA i).eigenvalues₀
        ⟨Fintype.card (n i) - 1, Nat.sub_one_lt Fintype.card_ne_zero⟩) l (𝓝 x) ↔
      ∀ c < x, ∀ᶠ i in l, c < (hA i).eigenvalues₀
        ⟨Fintype.card (n i) - 1, Nat.sub_one_lt Fintype.card_ne_zero⟩ :=
  tendsto_order.trans (and_iff_left fun _ hc ↦
    eventually_eigenvalues₀_card_sub_one_lt_of_tendsto_spectralMeasure h hx hc)

/-- **Edge limits from operator-norm bounds.** If the empirical spectral measures converge weakly
to `μ`, both `x` and `-x` lie in the support of `μ`, and the Euclidean operator norms are
eventually below every `c > x`, then the largest eigenvalue tends to `x` and the smallest
eigenvalue tends to `-x`. -/
theorem tendsto_eigenvalues₀_zero_and_card_sub_one_of_eventually_l2_opNorm_lt
    (h : Tendsto (fun i ↦ (A i).spectralMeasure (hA i)) l (𝓝 μ))
    (hx : x ∈ (μ : Measure ℝ).support) (hx' : -x ∈ (μ : Measure ℝ).support)
    (hnorm : ∀ c > x, ∀ᶠ i in l, ‖A i‖ < c) :
    Tendsto (fun i ↦ (hA i).eigenvalues₀ ⟨0, Fintype.card_pos⟩) l (𝓝 x) ∧
      Tendsto (fun i ↦ (hA i).eigenvalues₀
        ⟨Fintype.card (n i) - 1, Nat.sub_one_lt Fintype.card_ne_zero⟩) l (𝓝 (-x)) := by
  refine ⟨(tendsto_eigenvalues₀_zero_iff_of_tendsto_spectralMeasure h hx).2 fun c hc ↦
      (hnorm c hc).mono fun i hi ↦ (Real.le_norm_self _).trans_lt
        (((hA i).norm_eigenvalues₀_le_l2_opNorm _).trans_lt hi),
    (tendsto_eigenvalues₀_card_sub_one_iff_of_tendsto_spectralMeasure h hx').2 fun c hc ↦
      (hnorm (-c) (by linarith)).mono fun i hi ↦ ?_⟩
  have h' := ((hA i).norm_eigenvalues₀_le_l2_opNorm
    ⟨Fintype.card (n i) - 1, Nat.sub_one_lt Fintype.card_ne_zero⟩).trans_lt hi
  simpa only [neg_neg, Real.norm_eq_abs] using (neg_lt_neg h').trans_le (neg_abs_le _)

end Matrix
