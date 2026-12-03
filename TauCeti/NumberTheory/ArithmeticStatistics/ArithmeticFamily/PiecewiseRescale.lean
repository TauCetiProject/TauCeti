/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticStatistics.ArithmeticFamily.Density
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Comparing two heights that agree up to a constant on each piece

Let `F` and `G` be two arithmetic families on the same objects, and let `T j` be finitely many
pairwise disjoint subfamilies on each of which the height of `G` is a positive multiple
`c j` of the height of `F`. If the `F`-counts of the pieces grow like `a j * X ^ κ` for a
common exponent `κ`, then the `G`-count of their union grows like
`(∑ j, c j ^ (-κ) * a j) * X ^ κ`, and a subfamily of relative density `d j` in each piece for
`F` has relative density `(∑ j, c j ^ (-κ) * a j * d j) / ∑ j, c j ^ (-κ) * a j` in the union
for `G`. This is how a density computed for one ordering of a family is transferred to another
ordering of the same objects: for instance, quadratic twists ordered by the absolute value of
the fundamental discriminant against twists ordered by the squarefree part, where the two
heights differ by a factor `1` or `4` on residue classes.

## Main results

* `ArithmeticFamily.tendsto_count_div_rpow_of_eqOn`: multiplying a height by `c` on a piece
  multiplies the constant in an `X ^ κ` asymptotic for its count by `c ^ (-κ)`.
* `ArithmeticFamily.tendsto_count_iUnion_div_rpow`: the asymptotic constant of the count of a
  finite disjoint union of pieces is the sum of the rescaled constants of the pieces.
* `ArithmeticFamily.hasDensity_iUnion_of_eqOn`: the relative density in the union for the
  piecewise rescaled height is the weighted average of the relative densities in the pieces.
* `ArithmeticFamily.hasDensity_iUnion_one_of_eqOn`: density one in every piece gives density
  one in the union.

## References

* A. Burungale, Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier, Kolyvagin and
  Rubin*, Ann. of Math. 203 (2026), §1.0.2.
-/

public section

namespace TauCeti

namespace ArithmeticFamily

open Filter Topology Function

variable {ι J : Type*} (F G : ArithmeticFamily ι)

/-- If the height of `G` is `c > 0` times the height of `F` on `S`, and the `F`-count of `S`
is asymptotic to `a * X ^ κ`, then the `G`-count of `S` is asymptotic to `c ^ (-κ) * a * X ^ κ`. -/
theorem tendsto_count_div_rpow_of_eqOn {S : Set ι} {c κ a : ℝ} (hc : 0 < c)
    (hGF : Set.EqOn G.height (fun i ↦ c * F.height i) S)
    (hF : Tendsto (fun X ↦ (F.count S X : ℝ) / X ^ κ) atTop (𝓝 a)) :
    Tendsto (fun X ↦ (G.count S X : ℝ) / X ^ κ) atTop (𝓝 (c ^ (-κ) * a)) := by
  rw [mul_comm]
  refine ((hF.comp (tendsto_id.atTop_div_const hc)).mul_const _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  simp only [comp_apply, id_eq, F.count_eq_count_div_of_eqOn G hc hGF,
    Real.div_rpow hX.le hc.le, Real.rpow_neg hc.le]
  field_simp

/-- Let the height of `G` be `c j > 0` times the height of `F` on each of finitely many pairwise
disjoint pieces `S j`. If the `F`-count of `S j` is asymptotic to `b j * X ^ κ` for every `j`,
then the `G`-count of the union is asymptotic to `(∑ j, c j ^ (-κ) * b j) * X ^ κ`. -/
theorem tendsto_count_iUnion_div_rpow [Fintype J] {S : J → Set ι}
    (hS : Pairwise (Disjoint on S)) {c b : J → ℝ} {κ : ℝ} (hc : ∀ j, 0 < c j)
    (hGF : ∀ j, Set.EqOn G.height (fun i ↦ c j * F.height i) (S j))
    (hF : ∀ j, Tendsto (fun X ↦ (F.count (S j) X : ℝ) / X ^ κ) atTop (𝓝 (b j))) :
    Tendsto (fun X ↦ (G.count (⋃ j, S j) X : ℝ) / X ^ κ) atTop
      (𝓝 (∑ j, c j ^ (-κ) * b j)) := by
  simp only [G.count_iUnion hS, Nat.cast_sum, Finset.sum_div]
  exact tendsto_finsetSum _ fun j _ ↦ F.tendsto_count_div_rpow_of_eqOn G (hc j) (hGF j) (hF j)

/-- If the `F`-counts of the pieces are asymptotic to `a j * X ^ κ` with some `a j` positive, the
asymptotic constant of the `G`-count of their union is positive. -/
private theorem sum_rpow_neg_mul_pos [Fintype J] {T : J → Set ι} {c a : J → ℝ} {κ : ℝ}
    (hc : ∀ j, 0 < c j)
    (hF : ∀ j, Tendsto (fun X ↦ (F.count (T j) X : ℝ) / X ^ κ) atTop (𝓝 (a j)))
    (ha : ∃ j, 0 < a j) : 0 < ∑ j, c j ^ (-κ) * a j := by
  obtain ⟨j₀, hj₀⟩ := ha
  have ha₀ (j : J) : 0 ≤ a j :=
    ge_of_tendsto (hF j) ((eventually_gt_atTop 0).mono fun X hX ↦ by positivity)
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (Real.rpow_pos_of_pos (hc j) _).le (ha₀ j))
    ⟨j₀, Finset.mem_univ _, mul_pos (Real.rpow_pos_of_pos (hc j₀) _) hj₀⟩

/-- **Piecewise rescaling of a height.** Let the height of `G` be `c j > 0` times the height of
`F` on each of finitely many pairwise disjoint pieces `T j`, let the `F`-count of `T j` be
asymptotic to `a j * X ^ κ`, with some `a j` positive, and let `A` have relative density `d j`
in `T j` for `F`. Then `A` has relative density
`(∑ j, c j ^ (-κ) * a j * d j) / ∑ j, c j ^ (-κ) * a j` in the union of the pieces for `G`. -/
theorem hasDensity_iUnion_of_eqOn [Fintype J] {T : J → Set ι}
    (hT : Pairwise (Disjoint on T)) {c a d : J → ℝ} {κ : ℝ} (hc : ∀ j, 0 < c j)
    (hGF : ∀ j, Set.EqOn G.height (fun i ↦ c j * F.height i) (T j))
    (hF : ∀ j, Tendsto (fun X ↦ (F.count (T j) X : ℝ) / X ^ κ) atTop (𝓝 (a j)))
    (ha : ∃ j, 0 < a j) {A : Set ι} (hA : ∀ j, F.HasDensity A (T j) (d j)) :
    G.HasDensity A (⋃ j, T j)
      ((∑ j, c j ^ (-κ) * a j * d j) / ∑ j, c j ^ (-κ) * a j) := by
  -- the `F`-count of `A ∩ T j` is asymptotic to `a j * d j * X ^ κ`
  have hAF (j : J) : Tendsto (fun X ↦ (F.count (A ∩ T j) X : ℝ) / X ^ κ) atTop
      (𝓝 (a j * d j)) := by
    refine ((hF j).mul (hA j).tendsto).congr fun X ↦ ?_
    rw [← F.ratio_mul_count, div_mul_eq_mul_div, mul_comm]
  have hnum := F.tendsto_count_iUnion_div_rpow G
    (fun j k hjk ↦ (hT hjk).mono Set.inter_subset_right Set.inter_subset_right) hc
    (fun j ↦ (hGF j).mono Set.inter_subset_right) hAF
  have hden := F.tendsto_count_iUnion_div_rpow G hT hc hGF hF
  simp only [← mul_assoc, ← Set.inter_iUnion] at hnum
  rw [hasDensity_iff_tendsto_ratio]
  refine (hnum.div hden (F.sum_rpow_neg_mul_pos hc hF ha).ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  rw [Pi.div_apply, ratio_apply, div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hX κ).ne']

/-- Density one in every piece gives density one in the union of the pieces for the
piecewise rescaled height. -/
theorem hasDensity_iUnion_one_of_eqOn [Finite J] {T : J → Set ι}
    (hT : Pairwise (Disjoint on T)) {c a : J → ℝ} {κ : ℝ} (hc : ∀ j, 0 < c j)
    (hGF : ∀ j, Set.EqOn G.height (fun i ↦ c j * F.height i) (T j))
    (hF : ∀ j, Tendsto (fun X ↦ (F.count (T j) X : ℝ) / X ^ κ) atTop (𝓝 (a j)))
    (ha : ∃ j, 0 < a j) {A : Set ι} (hA : ∀ j, F.HasDensity A (T j) 1) :
    G.HasDensity A (⋃ j, T j) 1 := by
  have := Fintype.ofFinite J
  have h := F.hasDensity_iUnion_of_eqOn G hT hc hGF hF ha hA
  simp only [mul_one] at h
  rwa [div_self (F.sum_rpow_neg_mul_pos hc hF ha).ne'] at h

end ArithmeticFamily

end TauCeti
