/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CommunicationComplexity.PartitionNumber
public import TauCeti.Data.Bool.Sign

/-!
# Discrepancy and public-coin protocols

The discrepancy of `f : X → Y → Bool` for real weights `μ` on `X × Y` is the largest absolute
value, over all rectangles `A × B`, of the `μ`-weighted sum of the signs `±1` of `f` over `A × B`.
It is small when `f` is balanced on every large rectangle.

A protocol of depth `d` cuts `X × Y` into at most `2 ^ d` rectangles with constant output. On each
of them the correlation of the output with `f` is at most the discrepancy, so the correlation on
`X × Y` is at most `2 ^ d` times the discrepancy. This bounds the depth from below, also for a
protocol that errs on a set of inputs of small weight. A public-coin protocol is a probability
distribution on a finite family of deterministic protocols. If it errs with probability at most
`ε` on every input, then averaging over the family gives the same bound for it.

## Main definitions

* `TauCeti.CommunicationComplexity.discrepancy μ f`: the discrepancy of `f` for the weights `μ`.

## Main statements

* `TauCeti.CommunicationComplexity.discrepancy_le_iff` and
  `TauCeti.CommunicationComplexity.exists_abs_sum_eq_discrepancy`: the discrepancy is the
  maximum over the rectangles.
* `Finpartition.abs_sum_mul_boolSign_mul_boolSign_le`: if `g` is constant on each of the `k` parts
  of a partition into rectangles, then the correlation of `g` with `f` is at most `k` times the
  discrepancy of `f`.
* `TauCeti.CommunicationComplexity.sum_le_partitionNumber_mul_discrepancy`: for weights of total
  `1`, `1 ≤ χ(f) · disc(f)`.
* `TauCeti.CommunicationComplexity.one_sub_two_mul_le_two_pow_depth_mul_discrepancy`: a protocol
  that errs on a set of weight at most `ε` satisfies `1 - 2 ε ≤ 2 ^ depth · disc(f)`.
* `TauCeti.CommunicationComplexity.one_sub_two_mul_le_two_pow_mul_discrepancy_of_publicCoin`: the
  same bound for public-coin protocols that err with probability at most `ε` on every input.

## References

* Troy Lee and Adi Shraibman, *Lower Bounds in Communication Complexity*, Foundations and Trends
  in Theoretical Computer Science 3(4), 2009, pp. 41–42 (public-coin protocols) and pp. 56–57
  (discrepancy and Theorem 4.9).
* Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, draft of January
  2007, Lemma 12.11.
* Mark Bun, *Lecture Notes 5: Discrepancy*, CAS CS 591 B (Communication Complexity), Boston
  University, Fall 2019, Definition 1, Theorem 2 and Theorem 8.
-/

public section

open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y]

namespace TauCeti.CommunicationComplexity

/-- The discrepancy of `f` for real weights `μ` on `X × Y`: the largest value, over all rectangles
`A × B`, of `|∑ x ∈ A, ∑ y ∈ B, μ (x, y) * boolSign (f x y)|`. -/
noncomputable def discrepancy (μ : X × Y → ℝ) (f : X → Y → Bool) : ℝ :=
  (univ : Finset (Finset X × Finset Y)).sup' univ_nonempty fun R =>
    |∑ x ∈ R.1, ∑ y ∈ R.2, μ (x, y) * boolSign (f x y)|

variable (μ : X × Y → ℝ) (f : X → Y → Bool)

/-- The weighted sum of the signs of `f` over a rectangle is at most the discrepancy in absolute
value. -/
theorem abs_sum_le_discrepancy (A : Finset X) (B : Finset Y) :
    |∑ x ∈ A, ∑ y ∈ B, μ (x, y) * boolSign (f x y)| ≤ discrepancy μ f :=
  le_sup' (fun R : Finset X × Finset Y => |∑ x ∈ R.1, ∑ y ∈ R.2, μ (x, y) * boolSign (f x y)|)
    (mem_univ (A, B))

/-- The discrepancy is the least upper bound of the absolute weighted sums over rectangles. -/
theorem discrepancy_le_iff {μ : X × Y → ℝ} {f : X → Y → Bool} {c : ℝ} :
    discrepancy μ f ≤ c ↔
      ∀ A B, |∑ x ∈ A, ∑ y ∈ B, μ (x, y) * boolSign (f x y)| ≤ c := by
  simp [discrepancy, sup'_le_iff]

/-- The discrepancy is attained at some rectangle. -/
theorem exists_abs_sum_eq_discrepancy :
    ∃ A B, |∑ x ∈ A, ∑ y ∈ B, μ (x, y) * boolSign (f x y)| = discrepancy μ f := by
  obtain ⟨R, -, hR⟩ := exists_mem_eq_sup' (univ_nonempty (α := Finset X × Finset Y))
    fun R => |∑ x ∈ R.1, ∑ y ∈ R.2, μ (x, y) * boolSign (f x y)|
  exact ⟨R.1, R.2, hR.symm⟩

/-- The discrepancy is nonnegative: the empty rectangle has sum `0`. -/
theorem discrepancy_nonneg : 0 ≤ discrepancy μ f := by
  simpa using abs_sum_le_discrepancy μ f ∅ ∅

/-- The discrepancy is at most the total absolute weight. In particular it is at most `1` for a
probability distribution. -/
theorem discrepancy_le_sum_abs : discrepancy μ f ≤ ∑ q, |μ q| := by
  refine discrepancy_le_iff.2 fun A B => ?_
  rw [← sum_product']
  calc |∑ q ∈ A ×ˢ B, μ (q.1, q.2) * boolSign (f q.1 q.2)|
      ≤ ∑ q ∈ A ×ˢ B, |μ q| := (abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
    _ ≤ ∑ q, |μ q| := sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _

/-- The discrepancy does not change when the two output bits are exchanged. -/
@[simp]
theorem discrepancy_not : discrepancy μ (fun x y => !f x y) = discrepancy μ f := by
  simp [discrepancy]

/-- For nonnegative weights a constant function has the largest possible discrepancy, the total
weight. In particular its discrepancy is `1` for a probability distribution. -/
theorem discrepancy_const {μ : X × Y → ℝ} (hμ : ∀ q, 0 ≤ μ q) (b : Bool) :
    discrepancy μ (fun _ _ => b) = ∑ q, μ q := by
  refine le_antisymm ((discrepancy_le_sum_abs μ _).trans_eq (by simp [abs_of_nonneg, hμ])) ?_
  have h := abs_sum_le_discrepancy μ (fun _ _ => b) univ univ
  rwa [← sum_product', univ_product_univ, ← sum_mul, abs_mul, abs_boolSign, mul_one,
    abs_of_nonneg (sum_nonneg fun q _ => hμ q)] at h

end TauCeti.CommunicationComplexity

namespace Finpartition

open TauCeti TauCeti.CommunicationComplexity

/-- If `g` is constant on each part of a partition of `X × Y` into rectangles, then the weighted
correlation of `g` with `f` is at most the number of parts times the discrepancy of `f`. -/
theorem abs_sum_mul_boolSign_mul_boolSign_le [DecidableEq X] [DecidableEq Y]
    (P : Finpartition (univ : Finset (X × Y))) {g : X → Y → Bool}
    (hP : ∀ R ∈ P.parts, IsMonoRectangle g R) (μ : X × Y → ℝ) (f : X → Y → Bool) :
    |∑ q, μ q * boolSign (g q.1 q.2) * boolSign (f q.1 q.2)| ≤
      #P.parts * discrepancy μ f := by
  calc |∑ q, μ q * boolSign (g q.1 q.2) * boolSign (f q.1 q.2)|
      = |∑ R ∈ P.parts, ∑ q ∈ R, μ q * boolSign (g q.1 q.2) * boolSign (f q.1 q.2)| := by
        conv_lhs => rw [← P.biUnion_parts, sum_biUnion P.disjoint]
        simp only [id_eq]
    _ ≤ ∑ R ∈ P.parts, |∑ q ∈ R, μ q * boolSign (g q.1 q.2) * boolSign (f q.1 q.2)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ #P.parts * discrepancy μ f := by
        rw [← nsmul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun R hR => ?_
        obtain ⟨⟨A, B, rfl⟩, b, hb⟩ := isMonoRectangle_iff.1 (hP R hR)
        -- on the part `A ×ˢ B` the sign of `g` is the constant `boolSign b`
        have h : ∑ q ∈ A ×ˢ B, μ q * boolSign (g q.1 q.2) * boolSign (f q.1 q.2) =
            boolSign b * ∑ x ∈ A, ∑ y ∈ B, μ (x, y) * boolSign (f x y) := by
          rw [← sum_product', mul_sum]
          exact sum_congr rfl fun q hq => by rw [hb q hq]; ring
        rw [h, abs_mul, abs_boolSign, one_mul]
        exact abs_sum_le_discrepancy μ f A B

end Finpartition

namespace TauCeti.CommunicationComplexity

/-- The total weight is at most the partition number times the discrepancy. For weights of total
`1` this is the lower bound `1 ≤ χ(f) · disc(f)` for the partition number. -/
theorem sum_le_partitionNumber_mul_discrepancy [DecidableEq X] [DecidableEq Y] (μ : X × Y → ℝ)
    (f : X → Y → Bool) : ∑ q, μ q ≤ partitionNumber f * discrepancy μ f := by
  obtain ⟨P, hcard, hP⟩ := exists_finpartition_card_eq_partitionNumber f
  have h := P.abs_sum_mul_boolSign_mul_boolSign_le hP μ f
  simp only [mul_assoc, boolSign_mul_self, mul_one, hcard] at h
  exact (le_abs_self _).trans h

/-- The correlation of `g` with `f` is the total weight minus twice the weight of the inputs where
they differ. -/
private theorem sum_mul_boolSign_mul_boolSign (μ : X × Y → ℝ) (g f : X → Y → Bool) :
    ∑ q, μ q * boolSign (g q.1 q.2) * boolSign (f q.1 q.2) =
      ∑ q, μ q - 2 * ∑ q with g q.1 q.2 ≠ f q.1 q.2, μ q := by
  rw [sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  cases g q.1 q.2 <;> cases f q.1 q.2 <;> norm_num <;> ring

/-- The discrepancy bound for arbitrary weights: the total weight minus twice the weight of the
inputs where the output of `p` differs from `f` is at most `2 ^ depth p` times the discrepancy. -/
theorem sum_sub_two_mul_sum_eval_ne_le_two_pow_depth_mul_discrepancy (μ : X × Y → ℝ)
    (f : X → Y → Bool) (p : Protocol X Y Bool) :
    ∑ q, μ q - 2 * ∑ q with p.eval q.1 q.2 ≠ f q.1 q.2, μ q ≤
      2 ^ p.depth * discrepancy μ f := by
  classical
  obtain ⟨P, hcard, hP⟩ := p.exists_finpartition_isMonoRectangle
  rw [← sum_mul_boolSign_mul_boolSign μ p.eval f]
  refine (le_abs_self _).trans ((P.abs_sum_mul_boolSign_mul_boolSign_le hP μ f).trans ?_)
  exact mul_le_mul_of_nonneg_right (mod_cast hcard) (discrepancy_nonneg μ f)

/-- The **distributional discrepancy bound**: for weights `μ` of total `1` and a protocol whose
output differs from `f` on a set of inputs of weight at most `ε`,
`1 - 2 ε ≤ 2 ^ depth · disc(f)`. The weights may be negative. -/
theorem one_sub_two_mul_le_two_pow_depth_mul_discrepancy {μ : X × Y → ℝ} (hμ : ∑ q, μ q = 1)
    {f : X → Y → Bool} (p : Protocol X Y Bool) {ε : ℝ}
    (hε : ∑ q with p.eval q.1 q.2 ≠ f q.1 q.2, μ q ≤ ε) :
    1 - 2 * ε ≤ 2 ^ p.depth * discrepancy μ f := by
  have h := sum_sub_two_mul_sum_eval_ne_le_two_pow_depth_mul_discrepancy μ f p
  linarith

/-- The **discrepancy bound for public-coin protocols**: if a probability distribution `w` on a
finite family of protocols of depth at most `d` errs with probability at most `ε` on every input,
then `1 - 2 ε ≤ 2 ^ d · disc(f)` for every probability distribution `μ` on `X × Y`. -/
theorem one_sub_two_mul_le_two_pow_mul_discrepancy_of_publicCoin {ι : Type*} [Fintype ι]
    (ps : ι → Protocol X Y Bool) {w : ι → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    {d : ℕ} (hd : ∀ i, (ps i).depth ≤ d) {f : X → Y → Bool} {ε : ℝ}
    (hε : ∀ x y, ∑ i with (ps i).eval x y ≠ f x y, w i ≤ ε)
    {μ : X × Y → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q) (hμ : ∑ q, μ q = 1) :
    1 - 2 * ε ≤ 2 ^ d * discrepancy μ f := by
  -- `e i` is the weight of the inputs where `ps i` errs
  let e : ι → ℝ := fun i => ∑ q with (ps i).eval q.1 q.2 ≠ f q.1 q.2, μ q
  have he (i : ι) : 1 - 2 * e i ≤ 2 ^ d * discrepancy μ f :=
    (one_sub_two_mul_le_two_pow_depth_mul_discrepancy hμ (ps i) le_rfl).trans <|
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (hd i)) (discrepancy_nonneg μ f)
  -- the average error weight is the `μ`-average of the error probabilities, so at most `ε`
  have havg : ∑ i, w i * e i ≤ ε := by
    calc ∑ i, w i * e i = ∑ q, μ q * ∑ i with (ps i).eval q.1 q.2 ≠ f q.1 q.2, w i := by
          simp only [e, sum_filter, mul_sum]
          rw [sum_comm]
          simp only [mul_ite, mul_zero, mul_comm]
      _ ≤ ∑ q, μ q * ε := sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hε _ _) (hμ₀ q)
      _ = ε := by rw [← sum_mul, hμ, one_mul]
  calc 1 - 2 * ε ≤ 1 - 2 * ∑ i, w i * e i := by linarith
    _ = ∑ i, w i * (1 - 2 * e i) := by
        simp only [mul_sub, mul_one, sum_sub_distrib, hw, mul_sum, mul_left_comm]
    _ ≤ ∑ i, w i * (2 ^ d * discrepancy μ f) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (hw₀ i)
    _ = 2 ^ d * discrepancy μ f := by rw [← sum_mul, hw, one_mul]

end TauCeti.CommunicationComplexity
