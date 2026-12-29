/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Algebra.GroupWithZero.Indicator
import Mathlib.Data.Rat.Cast.Order
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.Convex.Polyhedron.LinearProgram
import TauCeti.Geometry.Convex.Cone.Farkas
import TauCeti.Geometry.Convex.LinearProgramming.Duality

/-!
# Fractional covers of finite set systems

A fractional cover assigns a nonnegative weight to each member of an indexed family of finite
sets. Every element in the union must receive total weight at least one. An ordinary cover
gives a fractional cover of the same cost by taking its indicator.

Weak duality bounds the total price of the elements by the cost of any fractional cover,
provided the prices are nonnegative and the elements of each set cost at most its budget.
This is the price bound used in the analysis of greedy set cover. For nonnegative costs the
bound is sharp: some fractional cover and some prices have the same value (strong duality).

Let every element lie in at most `f` sets and let the costs be nonnegative. Then the sets `i`
with `1 ≤ f * x i` form a cover whose cost is at most `f` times the cost of the fractional
cover `x` (Hochbaum). For prices as in weak duality, call a set tight when its elements cost
exactly its budget. If every element lies in at most `f` tight sets, then the tight sets have
total cost at most `f` times the total price, and thus at most `f` times the cost of every
fractional cover (Bar-Yehuda and Even).

For nonnegative rational costs some fractional cover with rational weights has the least cost
among all fractional covers with real weights.

## Main statements

* `TauCeti.IsFractionalCover.sum_le_sum_mul`: weak duality.
* `TauCeti.exists_one_le_mul_and_mem`: an element that lies in at least one and at most `f`
  sets, with total weight at least one on these sets, lies in a set `i` with `1 ≤ f * x i`.
* `TauCeti.IsFractionalCover.covers_and_finsum_cost_le_mul_of_card_le`: rounding by frequency,
  for nonnegative costs.
* `TauCeti.finsum_tight_cost_le_mul_sum`: the tight sets of a pricing cost at most `f` times the
  total price.
* `TauCeti.IsFractionalCover.finsum_tight_cost_le_mul`: the tight sets of a pricing cost at most
  `f` times the cost of a fractional cover.
* `TauCeti.exists_isFractionalCover_sum_eq_sum_mul`: strong duality, for nonnegative costs.
* `TauCeti.exists_isFractionalCover_ratCast_sum_mul_le`: for nonnegative rational costs, the
  least cost of a fractional cover is attained, at rational weights.

## References

* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, §1.3 to §1.5,
  pp. 19 to 24 (rounding by frequency: Lemma 1.5 and Theorem 1.6; weak duality: §1.4, p. 21;
  the pricing bound: proof of Theorem 1.8, p. 22).
-/

public section

namespace TauCeti

open Finset
open scoped Matrix

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- Nonnegative weights on the sets of `S` form a fractional cover if the weights of the sets
containing each element of the system sum to at least one. -/
@[mk_iff]
structure IsFractionalCover (S : ι → Finset α) (x : ι → ℝ) : Prop where
  /-- Each set has nonnegative weight, including an empty set. -/
  nonneg (i : ι) : 0 ≤ x i
  /-- Every element in a member of the family receives total weight at least one. -/
  one_le_sum (j : ι) (e : α) (he : e ∈ S j) : 1 ≤ ∑ i with e ∈ S i, x i

variable {S : ι → Finset α} {x c : ι → ℝ}

/-- When all sets are empty, the fractional covers are exactly the nonnegative weights. -/
@[simp] theorem isFractionalCover_empty_iff :
    IsFractionalCover (fun _ : ι ↦ (∅ : Finset α)) x ↔ ∀ i, 0 ≤ x i := by
  simp [isFractionalCover_iff]

/-- The indicator of a set of indices is a fractional cover exactly when the selected sets
cover every element of the system. -/
@[simp] theorem isFractionalCover_indicator_one_iff {J : Set ι} :
    IsFractionalCover S (J.indicator 1) ↔ ∀ j, ∀ e ∈ S j, ∃ i ∈ J, e ∈ S i := by
  classical
  have hnonneg (i : ι) : 0 ≤ J.indicator (1 : ι → ℝ) i :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) i
  rw [isFractionalCover_iff, and_iff_right hnonneg]
  simp [Set.indicator_apply, Nat.one_le_cast, Finset.Nonempty, and_comm]

/-- Every cover has a fractional cover of the same cost. Thus a bound valid for every
fractional cover applies to every ordinary cover, even for signed set costs. -/
theorem exists_isFractionalCover_sum_mul_eq {J : Set ι}
    (hJ : ∀ j, ∀ e ∈ S j, ∃ i ∈ J, e ∈ S i) (c : ι → ℝ) :
    ∃ x, IsFractionalCover S x ∧ ∑ i, c i * x i = ∑ᶠ i ∈ J, c i := by
  refine ⟨J.indicator 1, isFractionalCover_indicator_one_iff.mpr hJ, ?_⟩
  rw [finsum_mem_def, finsum_eq_sum_of_fintype]
  simp only [← Set.indicator_mul_right, Pi.one_apply, mul_one]

/-- Weak duality for set cover. If the prices on the union are nonnegative and each set's
total price is within its budget, their sum is at most the cost of any fractional cover. -/
theorem IsFractionalCover.sum_le_sum_mul (hx : IsFractionalCover S x) {y : α → ℝ}
    (hy : ∀ e ∈ univ.biUnion S, 0 ≤ y e) (hc : ∀ i, ∑ e ∈ S i, y e ≤ c i) :
    ∑ e ∈ univ.biUnion S, y e ≤ ∑ i, c i * x i := by
  calc
    _ ≤ ∑ e ∈ univ.biUnion S, y e * (∑ i with e ∈ S i, x i) := by
      refine sum_le_sum fun e he ↦ ?_
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
      exact le_mul_of_one_le_right (hy e he) (hx.one_le_sum j e hj)
    _ = ∑ i, (∑ e ∈ S i, y e) * x i := by
      simp_rw [mul_sum, sum_mul]
      apply sum_comm'
      intro e i
      simp only [mem_filter, mem_univ, true_and, and_true]
      exact and_iff_right_of_imp fun he ↦ subset_biUnion_of_mem S (mem_univ i) he
    _ ≤ _ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc i) (hx.nonneg i)

/-- Rounding by frequency, for one element. If `e` lies in at most `f` sets of the system and
the sets that contain `e` have total weight at least one, then one of them has weight at least
`1 / f`, that is, `1 ≤ f * x i`. -/
theorem exists_one_le_mul_and_mem {f : ℕ} {e : α} (hx : 1 ≤ ∑ i with e ∈ S i, x i)
    (hf : #{i | e ∈ S i} ≤ f) :
    ∃ i, 1 ≤ f * x i ∧ e ∈ S i := by
  have hne : ({i | e ∈ S i} : Finset ι).Nonempty :=
    nonempty_of_sum_ne_zero (zero_lt_one.trans_le hx).ne'
  obtain ⟨i, hi, h⟩ := exists_le_of_sum_le (f := fun _ ↦ (1 : ℝ)) (g := fun i ↦ f * x i) hne
    (calc ∑ _ ∈ {i | e ∈ S i}, (1 : ℝ) = #{i | e ∈ S i} := by simp
      _ ≤ f * 1 := by rw [mul_one]; exact_mod_cast hf
      _ ≤ f * ∑ i with e ∈ S i, x i := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg f)
      _ = ∑ i with e ∈ S i, f * x i := mul_sum ..)
  exact ⟨i, h, by simpa using hi⟩

/-- Rounding by frequency (Hochbaum). Let every element lie in at most `f` sets of the system
and let the costs be nonnegative. Then the sets `i` of a fractional cover `x` with
`1 ≤ f * x i` cover every element of the system, and their total cost is at most `f` times the
cost of `x`. -/
theorem IsFractionalCover.covers_and_finsum_cost_le_mul_of_card_le (hx : IsFractionalCover S x)
    (hc : ∀ i, 0 ≤ c i) {f : ℕ} (hf : ∀ e, #{i | e ∈ S i} ≤ f) :
    (∀ j, ∀ e ∈ S j, ∃ i, 1 ≤ f * x i ∧ e ∈ S i) ∧
      ∑ᶠ i ∈ {i | 1 ≤ f * x i}, c i ≤ f * ∑ i, c i * x i := by
  refine ⟨fun j e he ↦ exists_one_le_mul_and_mem (hx.one_le_sum j e he) (hf e), ?_⟩
  rw [← coe_filter_univ, finsum_mem_coe_finset, mul_sum]
  exact (sum_filter_one_le_le_sum_mul univ (fun i _ ↦ hc i)
    fun i _ ↦ mul_nonneg f.cast_nonneg (hx.nonneg i)).trans_eq
      (sum_congr rfl fun i _ ↦ mul_left_comm _ _ _)

/-- Pricing, the double counting step. Let `y` be nonnegative prices on the union, and call a
set tight when its elements cost exactly its budget. If every element lies in at most `f` tight
sets, then the tight sets have total cost at most `f` times the total price. -/
theorem finsum_tight_cost_le_mul_sum {f : ℕ} {y : α → ℝ}
    (hf : ∀ e, #{i | ∑ a ∈ S i, y a = c i ∧ e ∈ S i} ≤ f)
    (hy₀ : ∀ e ∈ univ.biUnion S, 0 ≤ y e) :
    ∑ᶠ i ∈ {i | ∑ e ∈ S i, y e = c i}, c i ≤ f * ∑ e ∈ univ.biUnion S, y e := by
  rw [← coe_filter_univ, finsum_mem_coe_finset, mul_sum]
  calc ∑ i with ∑ e ∈ S i, y e = c i, c i
        = ∑ i with ∑ e ∈ S i, y e = c i, ∑ e ∈ univ.biUnion S with e ∈ S i, y e := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [filter_mem_eq_of_subset (subset_biUnion_of_mem S (mem_univ i)), (mem_filter.mp hi).2]
    _ = ∑ e ∈ univ.biUnion S, #{i ∈ ({i | ∑ e ∈ S i, y e = c i} : Finset ι) | e ∈ S i} • y e :=
        sum_sum_filter_eq_sum_card_nsmul _ _ y fun e i ↦ e ∈ S i
    _ ≤ ∑ e ∈ univ.biUnion S, f * y e := by
        refine sum_le_sum fun e he ↦ ?_
        rw [nsmul_eq_mul, filter_filter]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf e) (hy₀ e he)

/-- Pricing (Bar-Yehuda and Even). Let `y` be nonnegative prices on the union under which the
elements of each set cost at most its budget, and call a set tight when its elements cost
exactly its budget. If every element lies in at most `f` tight sets, then the tight sets have
total cost at most `f` times the cost of any fractional cover. -/
theorem IsFractionalCover.finsum_tight_cost_le_mul (hx : IsFractionalCover S x) {f : ℕ}
    {y : α → ℝ} (hf : ∀ e, #{i | ∑ a ∈ S i, y a = c i ∧ e ∈ S i} ≤ f)
    (hy₀ : ∀ e ∈ univ.biUnion S, 0 ≤ y e) (hy : ∀ i, ∑ e ∈ S i, y e ≤ c i) :
    ∑ᶠ i ∈ {i | ∑ e ∈ S i, y e = c i}, c i ≤ f * ∑ i, c i * x i :=
  (finsum_tight_cost_le_mul_sum hf hy₀).trans
    (mul_le_mul_of_nonneg_left (hx.sum_le_sum_mul hy₀ hy) (Nat.cast_nonneg f))

/-- The least of the weights of a fractional cover and `1` again form a fractional cover. -/
theorem IsFractionalCover.min_one (hx : IsFractionalCover S x) :
    IsFractionalCover S fun i ↦ min (x i) 1 where
  nonneg i := le_min (hx.nonneg i) zero_le_one
  one_le_sum j e he := by
    by_cases h : ∃ i, e ∈ S i ∧ 1 ≤ x i
    · obtain ⟨i, hi, h1⟩ := h
      calc (1 : ℝ) = min (x i) 1 := (min_eq_right h1).symm
        _ ≤ _ := single_le_sum (f := fun i ↦ min (x i) 1)
          (fun i _ ↦ le_min (hx.nonneg i) zero_le_one) (mem_filter.2 ⟨mem_univ i, hi⟩)
    · push Not at h
      refine (hx.one_le_sum j e he).trans_eq (sum_congr rfl fun i hi ↦ ?_)
      exact (min_eq_left (h i (mem_filter.1 hi).2).le).symm

section LinearProgram

variable (S) (𝕜 : Type*) [Ring 𝕜]

/-- The constraint matrix of the linear program of the fractional covers with weights at most
`1`: the negated incidence matrix of the elements of the union, then the rows of `-1` and `1`. -/
private def coverMatrix [DecidableEq ι] :
    Matrix (univ.biUnion S ⊕ ι ⊕ ι) ι 𝕜 :=
  .fromRows (-.of fun e i ↦ if (e : α) ∈ S i then 1 else 0) (.fromRows (-1) 1)

/-- The right-hand side of the linear program of `TauCeti.coverMatrix`. -/
private def coverBound : univ.biUnion S ⊕ ι ⊕ ι → 𝕜 :=
  Sum.elim (-1) (Sum.elim 0 1)

variable {𝕜}

/-- The product of the constraint matrix with `z` lists the negated total weights at the elements
of the union, then `-z` and `z`. -/
private theorem coverMatrix_mulVec [DecidableEq ι] (z : ι → 𝕜) :
    (coverMatrix S 𝕜).mulVec z =
      Sum.elim (fun e : univ.biUnion S ↦ -∑ i with (e : α) ∈ S i, z i) (Sum.elim (-z) z) := by
  rw [coverMatrix, Matrix.fromRows_mulVec, Matrix.fromRows_mulVec, Matrix.neg_mulVec,
    Matrix.neg_mulVec, Matrix.one_mulVec]
  congr 1
  ext e
  simp [Matrix.mulVec, dotProduct, sum_filter]

/-- The points of the linear program of `TauCeti.coverMatrix` are the weights in `[0, 1]` that
give every element of the union total weight at least `1`. -/
private theorem coverMatrix_mulVec_le_iff [DecidableEq ι] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] {z : ι → 𝕜} :
    (coverMatrix S 𝕜).mulVec z ≤ coverBound S 𝕜 ↔
      (∀ j, ∀ e ∈ S j, 1 ≤ ∑ i with e ∈ S i, z i) ∧ (∀ i, 0 ≤ z i) ∧ ∀ i, z i ≤ 1 := by
  simp [coverMatrix_mulVec, coverBound, Pi.le_def, forall_comm (α := ι)]

end LinearProgram

/-- **Strong duality for set cover.** For nonnegative costs, some fractional cover `x` and some
nonnegative prices `y`, under which the elements of each set cost at most its budget, have the
same value: the total price is the cost of `x`. By weak duality
(`TauCeti.IsFractionalCover.sum_le_sum_mul`) both are optimal. -/
theorem exists_isFractionalCover_sum_eq_sum_mul (S : ι → Finset α) (hc : ∀ i, 0 ≤ c i) :
    ∃ (x : ι → ℝ) (y : α → ℝ), IsFractionalCover S x ∧ (∀ e, 0 ≤ y e) ∧
      (∀ i, ∑ e ∈ S i, y e ≤ c i) ∧ ∑ e ∈ univ.biUnion S, y e = ∑ i, c i * x i := by
  -- The standard form has a variable for each set and a surplus for each element of the union.
  let M : Matrix (univ.biUnion S) ι ℝ := .of fun e i ↦ if (e : α) ∈ S i then 1 else 0
  let A : Matrix (univ.biUnion S) (ι ⊕ univ.biUnion S) ℝ := .fromCols M (-1)
  have hA (x : ι → ℝ) (z : univ.biUnion S → ℝ) (e : univ.biUnion S) :
      (A *ᵥ Sum.elim x z) e = ∑ i with (e : α) ∈ S i, x i - z e := by
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.neg_mulVec, Matrix.one_mulVec]
    simp [M, Matrix.mulVec, dotProduct, sum_filter, sub_eq_add_neg]
  have hAt (y : univ.biUnion S → ℝ) :
      Aᵀ *ᵥ y = Sum.elim (fun i ↦ ∑ e : univ.biUnion S, if (e : α) ∈ S i then y e else 0) (-y) := by
    rw [Matrix.transpose_fromCols, Matrix.fromRows_mulVec, Matrix.transpose_neg,
      Matrix.transpose_one, Matrix.neg_mulVec, Matrix.one_mulVec]
    exact congrArg (Sum.elim · _) (funext fun i ↦ by simp [M, Matrix.mulVec, dotProduct])
  have hc' : 0 ≤ (Sum.elim c 0 : ι ⊕ univ.biUnion S → ℝ) := by
    rintro (i | e)
    exacts [hc i, le_rfl]
  have hfeas : 0 ≤ (Sum.elim 1 fun e ↦ ∑ i with (e : α) ∈ S i, (1 : ℝ) - 1 :
      ι ⊕ univ.biUnion S → ℝ) := by
    rintro (i | e)
    · exact zero_le_one
    · obtain ⟨j, -, hj⟩ := mem_biUnion.1 e.property
      simpa [Nat.one_le_cast, Finset.Nonempty] using ⟨j, hj⟩
  obtain ⟨⟨x, y, hx, hAx, hy, heq, -⟩, -⟩ := A.linearProgramming_duality 1 (Sum.elim c 0)
    ⟨_, hfeas, funext fun e ↦ by simp [hA]⟩
    ⟨0, fun x hx _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (hc' j) (hx j)⟩
  rw [hAt] at hy
  obtain ⟨x, z, rfl⟩ : ∃ x' z, x = Sum.elim x' z := ⟨_, _, (Sum.elim_comp_inl_inr x).symm⟩
  -- Extend the prices by zero off the union.
  let y' (e : α) : ℝ := if h : e ∈ univ.biUnion S then y ⟨e, h⟩ else 0
  have hy' (e : univ.biUnion S) : y' e = y e := dite_eq_left e.property
  refine ⟨x, y', ⟨fun i ↦ hx (.inl i), fun j e he ↦ ?_⟩, fun e ↦ ?_, fun i ↦ ?_, ?_⟩
  · have h := (hA x z ⟨e, mem_biUnion.2 ⟨j, mem_univ j, he⟩⟩).symm.trans (congrFun hAx _)
    have hz : 0 ≤ z ⟨e, mem_biUnion.2 ⟨j, mem_univ j, he⟩⟩ := hx (.inr _)
    rw [Pi.one_apply] at h
    linarith
  · by_cases h : e ∈ univ.biUnion S
    · exact (neg_nonpos.1 (hy (.inr ⟨e, h⟩))).trans_eq (hy' ⟨e, h⟩).symm
    · simp only [y', dite_eq_right h, le_refl]
  · calc
      _ = ∑ e ∈ univ.biUnion S, if e ∈ S i then y' e else 0 := by
        rw [sum_ite_mem, inter_eq_right.2 (subset_biUnion_of_mem S (mem_univ i))]
      _ = ∑ e : univ.biUnion S, if (e : α) ∈ S i then y e else 0 := by
        rw [← sum_coe_sort]
        exact sum_congr rfl fun e _ ↦ by rw [hy']
      _ ≤ c i := hy (.inl i)
  · calc
      _ = ∑ e : univ.biUnion S, y e := by
        rw [← sum_coe_sort]
        exact sum_congr rfl fun e _ ↦ hy' e
      _ = _ := by simpa [dotProduct] using heq.symm

/-- **Rational optimal fractional covers.** For nonnegative rational costs, the least cost of a
fractional cover is attained, and it is attained at rational weights. -/
theorem exists_isFractionalCover_ratCast_sum_mul_le (S : ι → Finset α) {c : ι → ℚ}
    (hc : ∀ i, 0 ≤ c i) :
    ∃ x : ι → ℚ, IsFractionalCover S (fun i ↦ (x i : ℝ)) ∧
      ∀ y, IsFractionalCover S y → ∑ i, (c i * x i : ℝ) ≤ ∑ i, c i * y i := by
  classical
  -- Maximise `-c ⬝ᵥ x` over the covers with weights at most `1`, which form a bounded set.
  obtain ⟨x, hx, hmax⟩ := Matrix.exists_isMaxOn (M := coverMatrix S ℚ) (r := coverBound S ℚ)
    (fun u hu ↦ by
      rw [coverMatrix_mulVec] at hu
      exact funext fun i ↦ le_antisymm (hu (.inr (.inr i))) (neg_nonpos.1 (hu (.inr (.inl i)))))
    (-c) ⟨1, (coverMatrix_mulVec_le_iff S).2 ⟨fun j e he ↦ by
      simpa [Finset.Nonempty] using ⟨j, he⟩, fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩⟩
  have hx' := (coverMatrix_mulVec_le_iff S).1 hx
  refine ⟨x, ⟨fun i ↦ by exact_mod_cast hx'.2.1 i, fun j e he ↦ by exact_mod_cast hx'.1 j e he⟩,
    fun y hy ↦ ?_⟩
  have hM : (coverMatrix S ℚ).map (Rat.castHom ℝ) = coverMatrix S ℝ := by
    ext (e | i | i) j <;> simp [coverMatrix, Matrix.one_apply, apply_ite]
  have hb : Rat.castHom ℝ ∘ coverBound S ℚ = coverBound S ℝ := by
    ext (e | i | i) <;> simp [coverBound]
  -- The rational optimum is optimal among the real points, by extension of scalars.
  have hle := (Matrix.forall_dotProduct_le_map_iff (Rat.castHom ℝ) Rat.cast_mono (coverMatrix S ℚ)
    (coverBound S ℚ) (0 : Matrix (Fin 0) ι ℚ) 0 (-c) (-c ⬝ᵥ x)).2
      (fun u hu _ ↦ isMaxOn_iff.1 hmax u hu) (fun i ↦ min (y i) 1)
      (hM ▸ hb ▸ (coverMatrix_mulVec_le_iff S).2
        ⟨hy.min_one.one_le_sum, hy.min_one.nonneg, fun i ↦ min_le_right _ _⟩)
      (Subsingleton.elim _ _)
  have hle' : ∑ i, (c i * x i : ℝ) ≤ ∑ i, c i * min (y i) 1 := by
    simpa [dotProduct] using hle
  exact hle'.trans (sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by exact_mod_cast hc i))

end TauCeti
