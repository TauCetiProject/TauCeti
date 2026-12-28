/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Majorization
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.StochasticOrder.Lorenz
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.Convex.HardyLittlewoodPolya
import TauCeti.Statistics.Samples.EmpiricalCdf

/-!
# The convex and Lorenz orders of empirical laws and majorization

The empirical law of a finite family `x : κ → ℝ` is the measure `(card κ)⁻¹ ∑ᵢ δ_{x i}`
(`TauCeti.Probability.empiricalFiniteMeasure`). For nonempty `κ` it is the uniform probability
measure on the values of `x`, counted with multiplicity; for an empty family it is the zero
measure. Every function is integrable against it and integrates to the average
`(card κ)⁻¹ ∑ᵢ φ (x i)`, so the convex order between two empirical laws compares averages of convex
functions over the two families (`TauCeti.convexOrderLE_empiricalFiniteMeasure_iff`). The families
may have different index types, and so different sizes.

On a common index type the averages carry the same factor, and the comparison of sums of convex
functions is majorization by the Hardy–Littlewood–Pólya theorem in Karamata's form
(`TauCeti.majorizes_iff_forall_convexOn`). So `x ≺ y` exactly when the empirical law of `x` is
below that of `y` in the convex order (`TauCeti.majorizes_iff_convexOrderLE`). This places finite
majorization inside the convex order of laws on `ℝ`, so results about the convex order apply to
real vectors through their empirical laws. For instance its stop-loss characterisation
`TauCeti.convexOrderLE_iff_stopLoss`, which is stated for probability measures, applies to vectors
indexed by a nonempty type.

For vectors with the same positive total, majorization is also the Lorenz order of the empirical
laws (`TauCeti.majorizes_iff_lorenzOrderLE`): `x ≺ y` exactly when incomes `y` are distributed more
unequally than incomes `x`. The Lorenz order ignores scale, so for arbitrary positive totals it is
majorization of the vectors of shares `x i / ∑ j, x j`. The Lorenz curve of the empirical law of `n`
numbers is the classical discrete one: it is piecewise linear, and at `k / n` it is the share of the
total held by the `k` smallest numbers.

## Main results

* `TauCeti.convexOrderLE_empiricalFiniteMeasure_iff`: the convex order between empirical laws
  compares averages of convex functions.
* `TauCeti.majorizes_iff_convexOrderLE`: majorization is the convex order of the empirical laws.
* `TauCeti.majorizes_iff_lorenzOrderLE`: for vectors with the same positive total, majorization is
  the Lorenz order of the empirical laws.
* `TauCeti.lorenzOrderLE_empiricalFiniteMeasure_iff`: the Lorenz order of empirical laws is
  majorization of the vectors of shares.
* `TauCeti.lorenzCurve_empiricalFiniteMeasure_div` and
  `TauCeti.lorenzCurve_empiricalFiniteMeasure_eq_add_div`: the Lorenz curve of an empirical law at
  the points `k / n` and between them.

## References

* A. W. Marshall, I. Olkin and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2011, 4.B.1, p. 156, 4.B.3–4.B.4, p. 158, and § 17.C,
  pp. 713–718.
* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, (3.A.1), p. 109.
-/

public section

open MeasureTheory Finset
open TauCeti.Probability

namespace TauCeti

variable {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']

/-- **The convex order of empirical laws.** The empirical law of `x : κ → ℝ` is below that of
`y : κ' → ℝ` in the convex order exactly when every convex `φ` has a smaller average over `x`
than over `y`: `(card κ)⁻¹ ∑ᵢ φ (x i) ≤ (card κ')⁻¹ ∑ⱼ φ (y j)`. -/
theorem convexOrderLE_empiricalFiniteMeasure_iff (x : κ → ℝ) (y : κ' → ℝ) :
    ConvexOrderLE (empiricalFiniteMeasure x : Measure ℝ) (empiricalFiniteMeasure y : Measure ℝ) ↔
      ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ →
        (Fintype.card κ : ℝ)⁻¹ * ∑ i, φ (x i) ≤ (Fintype.card κ' : ℝ)⁻¹ * ∑ j, φ (y j) := by
  simp only [convexOrderLE_def, integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    integrable_empiricalFiniteMeasure, smul_eq_mul, true_and, forall_const]

/-- **Majorization is the convex order of the empirical laws.** A real vector `x` is majorized
by `y` exactly when the empirical law of `x` is below that of `y` in the convex order. -/
theorem majorizes_iff_convexOrderLE (x y : ι → ℝ) :
    Majorizes x y ↔
      ConvexOrderLE (empiricalFiniteMeasure x : Measure ℝ)
        (empiricalFiniteMeasure y : Measure ℝ) := by
  rw [convexOrderLE_empiricalFiniteMeasure_iff, majorizes_iff_forall_convexOn]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hcard : 0 < (Fintype.card ι : ℝ)⁻¹ := by positivity
    exact forall₂_congr fun φ _ ↦ (mul_le_mul_iff_of_pos_left hcard).symm

/-! ### The Lorenz order of empirical laws -/

/-- **Majorization is the Lorenz order of the empirical laws.** Let `x` and `y` be real vectors
with the same positive total. Then `x` is majorized by `y` exactly when the Lorenz curve of the
empirical law of `y` lies below that of `x` (Marshall–Olkin–Arnold, § 17.C, p. 718). -/
theorem majorizes_iff_lorenzOrderLE (x y : ι → ℝ) (hsum : ∑ i, x i = ∑ i, y i)
    (hpos : 0 < ∑ i, y i) :
    Majorizes x y ↔
      LorenzOrderLE (empiricalFiniteMeasure x : Measure ℝ)
        (empiricalFiniteMeasure y : Measure ℝ) := by
  have : Nonempty ι := univ_nonempty_iff.1 (nonempty_of_sum_ne_zero hpos.ne')
  rw [majorizes_iff_convexOrderLE, lorenzOrderLE_iff_convexOrderLE_of_integral_eq] <;>
    simp only [integral_empiricalFiniteMeasure_of_measurableSingletonClass, hsum, smul_eq_mul]
  positivity

/-- **The Lorenz order of empirical laws.** For real vectors with positive totals, the Lorenz order
of the empirical laws is majorization of the vectors of shares `x i / ∑ j, x j`. -/
theorem lorenzOrderLE_empiricalFiniteMeasure_iff (x y : ι → ℝ) (hx : 0 < ∑ i, x i)
    (hy : 0 < ∑ i, y i) :
    LorenzOrderLE (empiricalFiniteMeasure x : Measure ℝ) (empiricalFiniteMeasure y : Measure ℝ) ↔
      Majorizes (fun i ↦ x i / ∑ j, x j) fun i ↦ y i / ∑ j, y j := by
  have : Nonempty ι := univ_nonempty_iff.1 (nonempty_of_sum_ne_zero hy.ne')
  have hmap (z : ι → ℝ) : (empiricalFiniteMeasure (fun i ↦ z i / ∑ j, z j) : Measure ℝ) =
      (empiricalFiniteMeasure z : Measure ℝ).map ((∑ j, z j)⁻¹ * ·) := by
    rw [← FiniteMeasure.toMeasure_map, map_empiricalFiniteMeasure (by fun_prop)]
    simp only [Function.comp_def, div_eq_inv_mul]
  have hone {z : ι → ℝ} (hz : 0 < ∑ i, z i) : ∑ i, z i / ∑ j, z j = 1 := by
    rw [← sum_div, div_self hz.ne']
  rw [majorizes_iff_lorenzOrderLE _ _ ((hone hx).trans (hone hy).symm) ((hone hy).symm ▸ one_pos),
    hmap, hmap, lorenzOrderLE_map_const_mul_left (inv_pos.2 hx),
    lorenzOrderLE_map_const_mul_right (inv_pos.2 hy)]

/-- For `u` between `k / n` and `(k + 1) / n`, the integral over `(0, u]` of the quantile function
of the empirical law of `x : Fin n → ℝ` grows linearly in `u`, with slope the order statistic of `x`
in position `k`. -/
private theorem setIntegral_quantile_empiricalFiniteMeasure_eq_add {n : ℕ} (x : Fin n → ℝ)
    (k : Fin n) {u : ℝ} (hu : u ∈ Set.Icc ((k : ℝ) / n) ((k + 1 : ℝ) / n)) :
    ∫ v in Set.Ioc 0 u, (empiricalFiniteMeasure x : Measure ℝ).quantile v =
      (∫ v in Set.Ioc (0 : ℝ) (k / n), (empiricalFiniteMeasure x : Measure ℝ).quantile v) +
        (u - k / n) * orderStatistic k x := by
  have : NeZero n := ⟨k.pos.ne'⟩
  have h0 : (0 : ℝ) ≤ k / n := by positivity
  have hu1 : u ≤ 1 := hu.2.trans <|
    (div_le_one (Nat.cast_pos.2 k.pos)).2 (mod_cast Nat.succ_le_of_lt k.is_lt)
  have hint := Measure.integrableOn_quantile_Icc (empiricalFiniteMeasure x : Measure ℝ)
    (integrable_empiricalFiniteMeasure (x := x) id)
  rw [← Set.Ioc_union_Ioc_eq_Ioc h0 hu.1,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint.mono_set fun v hv ↦ ⟨hv.1.le, hv.2.trans (hu.1.trans hu1)⟩)
      (hint.mono_set fun v hv ↦ ⟨h0.trans hv.1.le, hv.2.trans hu1⟩),
    setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ (sampleQuantile_eq_quantile x v).symm.trans
      (sampleQuantile_eq_orderStatistic_of_mem_Ioc x k ⟨hv.1, hv.2.trans hu.2⟩),
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hu.1]

/-- The integral of the quantile function of the empirical law of `x : Fin n → ℝ` over `(0, k / n]`
is `n⁻¹` times the sum of the `k` smallest entries of `x`. -/
private theorem setIntegral_quantile_empiricalFiniteMeasure {n : ℕ} (x : Fin n → ℝ) {k : ℕ}
    (hk : k ≤ n) :
    ∫ v in Set.Ioc (0 : ℝ) (k / n), (empiricalFiniteMeasure x : Measure ℝ).quantile v =
      (n : ℝ)⁻¹ * ∑ i : Fin n with i.val < k, orderStatistic i x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : (k : ℝ) / n ≤ (k + 1) / n := by gcongr; linarith
    push_cast
    rw [setIntegral_quantile_empiricalFiniteMeasure_eq_add x ⟨k, hk⟩ ⟨hle, le_rfl⟩,
      ih (Nat.le_of_succ_le hk), Fin.sum_filter_val_lt_succ _ hk]
    ring

/-- **The discrete Lorenz curve** (Marshall–Olkin–Arnold, 17.C.1). At `k / n` the Lorenz curve of
the empirical law of `x : Fin n → ℝ` is the share of the total held by the `k` smallest entries. For
`k ≥ n` both sides are the share of all entries. -/
theorem lorenzCurve_empiricalFiniteMeasure_div {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    lorenzCurve (empiricalFiniteMeasure x : Measure ℝ) (k / n) =
      (∑ i : Fin n with i.val < k, orderStatistic i x) / ∑ i, x i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  -- Beyond `n` neither side changes.
  wlog hk : k ≤ n generalizing k
  · have hnk : n ≤ k := (not_le.1 hk).le
    rw [lorenzCurve_of_one_le _ ((one_le_div (Nat.cast_pos.2 hn)).2 (Nat.cast_le.2 hnk)),
      ← div_self hn', this n le_rfl, filter_true_of_mem fun i _ ↦ i.is_lt,
      filter_true_of_mem fun i _ ↦ i.is_lt.trans_le hnk]
  rw [lorenzCurve_def, setIntegral_quantile_empiricalFiniteMeasure x hk,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass, smul_eq_mul, Fintype.card_fin]
  field_simp

/-- **The Lorenz curve of an empirical law is piecewise linear.** For `x : Fin n → ℝ` it
interpolates linearly between the values at the points `k / n`, which
`TauCeti.lorenzCurve_empiricalFiniteMeasure_div` computes. On `[k / n, (k + 1) / n]` its slope is
`n` times the share of the order statistic of `x` in position `k`, counted from `0`. -/
theorem lorenzCurve_empiricalFiniteMeasure_eq_add_div {n : ℕ} (x : Fin n → ℝ) (k : Fin n) {u : ℝ}
    (hu : u ∈ Set.Icc ((k : ℝ) / n) ((k + 1 : ℝ) / n)) :
    lorenzCurve (empiricalFiniteMeasure x : Measure ℝ) u =
      ((∑ i with i < k, orderStatistic i x) + (n * u - k) * orderStatistic k x) / ∑ i, x i := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
  rw [lorenzCurve_def, setIntegral_quantile_empiricalFiniteMeasure_eq_add x k hu,
    setIntegral_quantile_empiricalFiniteMeasure x k.is_lt.le,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass, smul_eq_mul, Fintype.card_fin]
  simp only [Fin.lt_def]
  field_simp

end TauCeti
