/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.CoordinateSimplex
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convex.RogersShephard
import TauCeti.MeasureTheory.Measure.Lebesgue.Weighted.Orthant

/-!
# Checks for the Rogers–Shephard inequality

* The constant is sharp in every dimension: for the coordinate simplex
  `T = {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}` with `n = card ι`, the volume of `T - T` is
  exactly `C(2n, n)` times the volume of `T` (`volume_coordinateSimplex_sub_coordinateSimplex`).
* Negative control: convexity cannot be dropped. The set `[0, 1] ∪ [10, 11]` in `ℝ` has length `2`,
  its difference set has length at least `6`, and the inequality would give at most
  `C(2, 1) · 2 = 4` (`two_mul_volume_lt_volume_sub`).
-/

public section

open MeasureTheory Set Module
open scoped ENNReal Pointwise

namespace TauCeti.Examples.RogersShephard

variable {ι : Type*} [Fintype ι]

/-- The coordinate simplex has volume `1 / n!`. -/
private theorem volume_coordinateSimplex (ι : Type*) [Fintype ι] :
    volume (coordinateSimplex ι) = ((Fintype.card ι).factorial : ℝ≥0∞)⁻¹ := by
  have h := volume_setOf_forall_nonneg_and_sum_mul_le (ι := ι) (a := fun _ ↦ 1)
    (fun _ ↦ one_pos) zero_le_one
  simp only [one_mul, Finset.prod_const_one, mul_one, one_pow, one_div, ← mem_coordinateSimplex,
    ofPred_mem_eq] at h
  rw [h, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]

open Classical in
/-- The points whose coordinates in `S` lie in the open coordinate simplex, and whose other
coordinates lie in the reflected coordinate simplex. -/
private noncomputable def orthantPiece (S : Finset ι) : Set (ι → ℝ) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (· ∈ S) ⁻¹'
    (interior (coordinateSimplex {i // i ∈ S}) ×ˢ (-coordinateSimplex {i // i ∉ S}))

open Classical in
private theorem mem_orthantPiece {S : Finset ι} {x : ι → ℝ} :
    x ∈ orthantPiece S ↔ ((∀ i ∈ S, 0 < x i) ∧ ∑ i ∈ S, x i < 1) ∧
      (∀ i ∉ S, x i ≤ 0) ∧ ∑ i with i ∉ S, -x i ≤ 1 := by
  rw [← Finset.sum_coe_sort S, ← Finset.sum_subtype_eq_sum_filter]
  simp [orthantPiece, interior_coordinateSimplex, MeasurableEquiv.piEquivPiSubtypeProd,
    Equiv.piEquivPiSubtypeProd]

open Classical in
private theorem measurableSet_orthantPiece (S : Finset ι) : MeasurableSet (orthantPiece S) :=
  (MeasurableEquiv.measurable _) (isOpen_interior.measurableSet.prod
    (isClosed_coordinateSimplex _).measurableSet.neg)

open Classical in
/-- An orthant piece is a product of two simplices, in complementary sets of coordinates. -/
private theorem volume_orthantPiece (S : Finset ι) :
    volume (orthantPiece S) =
      (S.card.factorial : ℝ≥0∞)⁻¹ * ((Fintype.card ι - S.card).factorial : ℝ≥0∞)⁻¹ := by
  rw [orthantPiece,
    (volume_preserving_piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (· ∈ S)).measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, Measure.measure_neg, volume_coordinateSimplex,
    Fintype.card_subtype_compl, Fintype.card_coe]
  congr 1
  convert (measure_interior_of_null_frontier
    ((convex_coordinateSimplex S).addHaar_frontier volume)).trans (volume_coordinateSimplex S)
  simp

private theorem disjoint_orthantPiece {S S' : Finset ι} (h : S ≠ S') :
    Disjoint (orthantPiece S) (orthantPiece S') := by
  refine disjoint_left.2 fun x hx hx' ↦ h (Finset.ext fun i ↦ ?_)
  rw [mem_orthantPiece] at hx hx'
  exact ⟨fun hi ↦ by_contra fun hi' ↦ (hx.1.1 i hi).not_ge (hx'.2.1 i hi'),
    fun hi ↦ by_contra fun hi' ↦ (hx'.1.1 i hi).not_ge (hx.2.1 i hi')⟩

open Classical in
private theorem orthantPiece_subset (S : Finset ι) :
    orthantPiece S ⊆ coordinateSimplex ι - coordinateSimplex ι := by
  intro x hx
  obtain ⟨⟨hpos, hle⟩, hneg, hge⟩ := mem_orthantPiece.1 hx
  -- Split `x` into its positive and negative parts.
  refine mem_sub.2 ⟨fun i ↦ if i ∈ S then x i else 0,
    (mem_coordinateSimplex ..).2 ⟨fun i ↦ ?_, by simpa using hle.le⟩,
    fun i ↦ if i ∉ S then -x i else 0,
    (mem_coordinateSimplex ..).2 ⟨fun i ↦ ?_, by rwa [← Finset.sum_filter]⟩, ?_⟩
  · split_ifs with hi
    exacts [(hpos i hi).le, le_rfl]
  · split_ifs with hi
    exacts [le_rfl, neg_nonneg.2 (hneg i hi)]
  · ext i
    by_cases hi : i ∈ S <;> simp [hi]

/-- Vandermonde's identity, as the sum of the volumes of the orthant pieces. -/
private theorem sum_inv_factorial_mul_inv_factorial (ι : Type*) [Fintype ι] :
    ∑ S : Finset ι, ((S.card.factorial : ℝ≥0∞)⁻¹ *
        ((Fintype.card ι - S.card).factorial : ℝ≥0∞)⁻¹) =
      (2 * Fintype.card ι).choose (Fintype.card ι) * ((Fintype.card ι).factorial : ℝ≥0∞)⁻¹ := by
  set n := Fintype.card ι
  have hterm (k : ℕ) (hk : k ≤ n) : (k.factorial : ℝ≥0∞)⁻¹ * ((n - k).factorial : ℝ≥0∞)⁻¹ =
      n.choose k * (n.factorial : ℝ≥0∞)⁻¹ := by
    have hc : (n.choose k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    rw [← ENNReal.mul_inv (by simp) (by simp), ← Nat.choose_mul_factorial_mul_factorial hk]
    push_cast
    rw [mul_assoc, ENNReal.mul_inv (.inl hc) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel hc (by simp), one_mul]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card
    (fun k ↦ (k.factorial : ℝ≥0∞)⁻¹ * ((n - k).factorial : ℝ≥0∞)⁻¹), Finset.card_univ,
    ← Nat.sum_range_choose_sq, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hterm k (Finset.mem_range_succ_iff.1 hk), nsmul_eq_mul, ← mul_assoc, sq, Nat.cast_mul]

/-- **The Rogers–Shephard constant is sharp.** For the coordinate simplex
`T = {x ∈ [0, ∞)^ι | ∑ i, x i ≤ 1}` in dimension `n = card ι`, the difference body `T - T` has
volume exactly `C(2n, n)` times the volume of `T`. -/
theorem volume_coordinateSimplex_sub_coordinateSimplex :
    volume (coordinateSimplex ι - coordinateSimplex ι) =
      (2 * Fintype.card ι).choose (Fintype.card ι) * volume (coordinateSimplex ι) := by
  refine le_antisymm (by simpa using (convex_coordinateSimplex ι).addHaar_sub_le volume) ?_
  -- The `2 ^ n` orthant pieces are disjoint, and Vandermonde's identity adds up their volumes.
  rw [volume_coordinateSimplex, ← sum_inv_factorial_mul_inv_factorial]
  simp_rw [← volume_orthantPiece]
  rw [← measure_biUnion_finset (fun S _ S' _ h ↦ disjoint_orthantPiece h)
    fun S _ ↦ measurableSet_orthantPiece S]
  exact measure_mono (iUnion₂_subset fun S _ ↦ orthantPiece_subset S)

/-- **Convexity cannot be dropped.** For `K = [0, 1] ∪ [10, 11]` in `ℝ`, the difference set `K - K`
is longer than `C(2, 1) = 2` times the length of `K`. -/
theorem two_mul_volume_lt_volume_sub :
    (2 * finrank ℝ ℝ).choose (finrank ℝ ℝ) * volume (Icc (0 : ℝ) 1 ∪ Icc 10 11) <
      volume ((Icc (0 : ℝ) 1 ∪ Icc 10 11) - (Icc (0 : ℝ) 1 ∪ Icc 10 11)) := by
  have hsub : Icc (-11 : ℝ) (-9) ∪ (Icc (-1) 1 ∪ Icc 9 11) ⊆
      (Icc (0 : ℝ) 1 ∪ Icc 10 11) - (Icc (0 : ℝ) 1 ∪ Icc 10 11) := by
    rintro x (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨(x + 11) / 2, .inl ⟨by linarith, by linarith⟩, (11 - x) / 2,
        .inr ⟨by linarith, by linarith⟩, by ring⟩
    · exact ⟨(x + 1) / 2, .inl ⟨by linarith, by linarith⟩, (1 - x) / 2,
        .inl ⟨by linarith, by linarith⟩, by ring⟩
    · exact ⟨(x + 11) / 2, .inr ⟨by linarith, by linarith⟩, (11 - x) / 2,
        .inl ⟨by linarith, by linarith⟩, by ring⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [measure_union (disjoint_left.2 fun x hx hx' ↦ by grind) (by measurability),
    measure_union (disjoint_left.2 fun x hx hx' ↦ by grind) (by measurability),
    measure_union (disjoint_left.2 fun x hx hx' ↦ by grind) (by measurability)]
  simp only [Real.volume_Icc, finrank_self]
  norm_num

end TauCeti.Examples.RogersShephard
