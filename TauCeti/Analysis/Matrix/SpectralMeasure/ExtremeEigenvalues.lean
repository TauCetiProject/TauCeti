/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Topology.Separation.Hausdorff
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
* `Matrix.eventually_lt_card_eigenvalues₀_mem_of_tendsto_spectralMeasure`: an open set that contains
  more than `r` points of the support eventually contains more than `r` eigenvalues.
* `Matrix.eventually_lt_eigenvalues₀_zero_of_tendsto_spectralMeasure`,
  `Matrix.eventually_eigenvalues₀_card_sub_one_lt_of_tendsto_spectralMeasure`: the largest
  eigenvalue eventually exceeds every `c` below a point of the support, and the smallest is
  eventually below every `c` above one.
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

open Filter MeasureTheory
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

/-- **Counting eigenvalues from a weak spectral limit.** If the empirical spectral measures of a
family of Hermitian matrices converge weakly to `μ`, then an open set that contains more than `r`
points of the support of `μ` eventually contains more than `r` eigenvalues, counted with
multiplicity. -/
theorem eventually_lt_card_eigenvalues₀_mem_of_tendsto_spectralMeasure
    (h : Tendsto (fun i ↦ (A i).spectralMeasure (hA i)) l (𝓝 μ)) {V : Set ℝ}
    [DecidablePred (· ∈ V)] (hV : IsOpen V) {r : ℕ}
    (hr : (r : ℕ∞) < (V ∩ (μ : Measure ℝ).support).encard) :
    ∀ᶠ i in l, r < Finset.card {k | (hA i).eigenvalues₀ k ∈ V} := by
  -- Choose `r + 1` points of the support in `V`, with disjoint open neighbourhoods `W`.
  obtain ⟨T, hTV, hT⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hr)
  lift T to Finset ℝ using Set.finite_of_encard_eq_coe (k := r + 1) (by exact_mod_cast hT)
  rw [Set.encard_coe_eq_coe_finsetCard] at hT
  replace hT : T.card = r + 1 := by exact_mod_cast hT
  obtain ⟨W, hW, hWT⟩ := T.finite_toSet.t2_separation
  have hev : ∀ᶠ i in l, ∀ y ∈ T, ∃ k, (hA i).eigenvalues₀ k ∈ W y ∩ V :=
    (Finset.eventually_all T).2 fun y hy ↦
      eventually_exists_eigenvalues₀_mem_of_tendsto_spectralMeasure h (hTV hy).2
        (((hW y).2.inter hV).mem_nhds ⟨(hW y).1, (hTV hy).1⟩)
  filter_upwards [hev] with i hi
  choose! k hk using hi
  rw [← Nat.add_one_le_iff, ← hT]
  refine Finset.card_le_card_of_injOn k (fun y hy ↦ (Finset.mem_filter_univ _).2 (hk y hy).2)
    fun y hy y' hy' hyy' ↦ ?_
  by_contra hne
  exact Set.disjoint_left.1 (hWT hy hy' hne) (hk y hy).1 (hyy' ▸ (hk y' hy').1)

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
