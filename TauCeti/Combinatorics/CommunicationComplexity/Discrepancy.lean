/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import Mathlib.Data.Fintype.Powerset
public import TauCeti.Combinatorics.CommunicationComplexity.Rectangle
public import TauCeti.Data.Bool.Sign
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import TauCeti.Order.Partition.Finpartition

/-!
# Discrepancy bounds for communication protocols

The discrepancy of a Boolean function measures the largest absolute imbalance of the
two outputs in a combinatorial rectangle. A depth-`d` protocol partitions its inputs into
at most `2 ^ d` rectangles, so its correlation with the function is at most `2 ^ d` times
the discrepancy. This argument allows signed input weights of total one.

For a public-coin protocol the same bound follows by averaging over the random choice of
a deterministic protocol. Here the input weights must be nonnegative to average the
pointwise error bounds.

## References

* Troy Lee and Adi Shraibman, *Lower Bounds in Communication Complexity*, Foundations and Trends
  in Theoretical Computer Science 3(4), 2009, Theorem 4.9, pp. 56–57.
* Mark Bun, *Lecture Notes 5: Discrepancy*, CAS CS 591 B, Boston University, Fall 2019,
  Theorems 2 and 8.
-/

public section

namespace TauCeti.CommunicationComplexity

open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The largest absolute signed weight of a rectangle of inputs. The weighting `μ` may
itself be signed and need not have total weight one. -/
noncomputable def discrepancy (μ : X × Y → ℝ) (f : X → Y → Bool) : ℝ :=
  univ.sup' univ_nonempty fun p : Finset X × Finset Y =>
    |∑ q ∈ p.1 ×ˢ p.2, μ q * boolSign (f q.1 q.2)|

/-- An upper bound on discrepancy is equivalent to the same bound on every rectangle. -/
theorem discrepancy_le_iff {μ : X × Y → ℝ} {f : X → Y → Bool} {r : ℝ} :
    discrepancy μ f ≤ r ↔ ∀ (A : Finset X) (B : Finset Y),
      |∑ q ∈ A ×ˢ B, μ q * boolSign (f q.1 q.2)| ≤ r := by
  simp [discrepancy, sup'_le_iff]

/-- Discrepancy bounds the absolute signed weight of any particular rectangle. -/
theorem abs_sum_le_discrepancy (μ : X × Y → ℝ) (f : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    |∑ q ∈ A ×ˢ B, μ q * boolSign (f q.1 q.2)| ≤ discrepancy μ f :=
  discrepancy_le_iff.mp le_rfl A B

/-- Discrepancy is nonnegative, including when one of the input types is empty. -/
theorem discrepancy_nonneg (μ : X × Y → ℝ) (f : X → Y → Bool) : 0 ≤ discrepancy μ f :=
  (abs_nonneg _).trans (abs_sum_le_discrepancy μ f ∅ ∅)

/-- For nonnegative weights the discrepancy is at most their total mass. -/
theorem discrepancy_le_sum {μ : X × Y → ℝ} (hμ : ∀ q, 0 ≤ μ q) (f : X → Y → Bool) :
    discrepancy μ f ≤ ∑ q, μ q := by
  refine discrepancy_le_iff.mpr fun A B => (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, abs_boolSign, abs_of_nonneg (hμ _), mul_one]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ => hμ q

/-- A constant function attains the total mass bound on the whole input space. -/
theorem discrepancy_const {μ : X × Y → ℝ} (hμ : ∀ q, 0 ≤ μ q) (b : Bool) :
    discrepancy μ (fun _ _ => b) = ∑ q, μ q := by
  refine le_antisymm (discrepancy_le_sum hμ _) ?_
  have h := abs_sum_le_discrepancy μ (fun _ _ => b) univ univ
  rw [univ_product_univ, ← sum_mul, abs_mul, abs_boolSign, mul_one] at h
  exact (le_abs_self _).trans h

/-- The output on each part contributes at most one discrepancy to the correlation. -/
private theorem sum_mul_boolSign_le (μ : X × Y → ℝ) (f g : X → Y → Bool)
    {R : Finset (X × Y)} (hR : IsMonoRectangle g R) :
    ∑ q ∈ R, μ q * boolSign (f q.1 q.2) * boolSign (g q.1 q.2) ≤ discrepancy μ f := by
  obtain ⟨⟨A, B, rfl⟩, b, hb⟩ := isMonoRectangle_iff.mp hR
  refine (le_abs_self _).trans ?_
  rw [sum_congr rfl fun q hq => by rw [hb q hq], ← sum_mul, abs_mul, abs_boolSign, mul_one]
  exact abs_sum_le_discrepancy μ f A B

/-- The distributional discrepancy bound for a deterministic protocol. It suffices that
the input weights sum to one, even when some weights are negative. -/
theorem one_sub_two_mul_le_two_pow_depth_mul_discrepancy {μ : X × Y → ℝ}
    (hμ : ∑ q, μ q = 1) {f : X → Y → Bool} (p : Protocol X Y Bool) {ε : ℝ}
    (hε : ∑ q : X × Y with p.eval q.1 q.2 ≠ f q.1 q.2, μ q ≤ ε) :
    1 - 2 * ε ≤ 2 ^ p.depth * discrepancy μ f := by
  classical
  obtain ⟨P, hcard, hP⟩ := p.exists_finpartition_isMonoRectangle
  calc
    _ ≤ ∑ q, μ q * boolSign (f q.1 q.2) * boolSign (p.eval q.1 q.2) := by
      refine (sub_le_sub_left (mul_le_mul_of_nonneg_left hε (by norm_num : (0 : ℝ) ≤ 2)) 1).trans ?_
      rw [← hμ, sum_filter, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun q _ => ?_
      cases f q.1 q.2 <;> cases p.eval q.1 q.2 <;> simp <;> linarith
    _ ≤ ∑ _ ∈ P.parts, discrepancy μ f := by
      rw [← P.sum_sum_parts]
      exact sum_le_sum fun R hR => sum_mul_boolSign_le μ f p.eval (hP R hR)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (discrepancy_nonneg μ f)

/-- The public-coin discrepancy bound. A random protocol of depth at most `d` with error
probability at most `ε` at every input satisfies this bound for every input distribution. -/
theorem one_sub_two_mul_le_two_pow_mul_discrepancy_of_publicCoin {ι : Type*} [Fintype ι]
    (ps : ι → Protocol X Y Bool) {w : ι → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    {d : ℕ} (hd : ∀ i, (ps i).depth ≤ d) {f : X → Y → Bool} {ε : ℝ}
    (hε : ∀ x y, ∑ i with (ps i).eval x y ≠ f x y, w i ≤ ε)
    {μ : X × Y → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q) (hμ : ∑ q, μ q = 1) :
    1 - 2 * ε ≤ 2 ^ d * discrepancy μ f := by
  let err (i : ι) := ∑ q : X × Y with (ps i).eval q.1 q.2 ≠ f q.1 q.2, μ q
  have he : ∑ i, w i * err i ≤ ε := by
    calc
      _ = ∑ q, (∑ i with (ps i).eval q.1 q.2 ≠ f q.1 q.2, w i) * μ q := by
        simp only [err, sum_filter, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
        rw [sum_comm]
      _ ≤ ∑ q, ε * μ q := sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hε _ _) (hμ₀ q)
      _ = ε := by rw [← mul_sum, hμ, mul_one]
  calc
    _ ≤ ∑ i, w i * (1 - 2 * err i) := by
      simp only [mul_sub, mul_one, mul_left_comm (w _) (2 : ℝ), sum_sub_distrib, ← mul_sum, hw]
      linarith
    _ ≤ ∑ i, w i * (2 ^ d * discrepancy μ f) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw₀ i)
      refine (one_sub_two_mul_le_two_pow_depth_mul_discrepancy hμ (f := f) (ps i) le_rfl).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hd i))
        (discrepancy_nonneg μ f)
    _ = _ := by rw [← sum_mul, hw, one_mul]

end TauCeti.CommunicationComplexity
