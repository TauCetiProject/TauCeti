/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Order.Monotone.Monovary

/-!
# Rearrangement inequalities for ordered semirings

Similarly ordered functions satisfy the binary rearrangement inequality on any set.
Oppositely ordered functions satisfy its reverse. These subtraction-free forms extend
Mathlib's ordered-ring statements to ordered semirings and supply the pairwise comparisons
used in weighted Chebyshev inequalities.

## Main results

* `MonovaryOn.mul_add_mul_le_mul_add_mul_of_existsAddOfLE`: the cross sum is bounded by
  the diagonal sum, with `Monovary.mul_add_mul_le_mul_add_mul_of_existsAddOfLE` on the whole type.
* `AntivaryOn.mul_add_mul_le_mul_add_mul_of_existsAddOfLE`: the diagonal sum is bounded by
  the cross sum, with `Antivary.mul_add_mul_le_mul_add_mul_of_existsAddOfLE` on the whole type.
-/

public section

variable {ι R : Type*} [Semiring R] [LinearOrder R] [ExistsAddOfLE R]
  [MulPosMono R] [AddLeftMono R]

private theorem mul_add_mul_le_of_le {a₁ a₂ b₁ b₂ : R} (hb : b₁ ≤ b₂)
    (ha : b₁ < b₂ → a₁ ≤ a₂) :
    a₁ * b₂ + a₂ * b₁ ≤ a₁ * b₁ + a₂ * b₂ := by
  rcases hb.eq_or_lt with hb | hb
  · simp [hb]
  have ha := ha hb
  obtain ⟨c, hc⟩ := exists_add_of_le hb.le
  have hc0 : 0 ≤ c := by
    by_contra hn
    have hle := add_le_add (le_refl b₁) (le_of_not_ge hn)
    rw [← hc, add_zero] at hle
    exact hb.not_ge hle
  have h := add_le_add (le_refl (a₁ * b₁ + a₂ * b₁))
    (mul_le_mul_of_nonneg_right ha hc0)
  simpa only [hc, mul_add, add_assoc, add_left_comm, add_comm] using h

/-- Binary rearrangement for similarly ordered functions on a set, over an ordered semiring. -/
theorem MonovaryOn.mul_add_mul_le_mul_add_mul_of_existsAddOfLE {s : Set ι} {a b : ι → R}
    (hab : MonovaryOn a b s) ⦃i : ι⦄ (hi : i ∈ s) ⦃j : ι⦄ (hj : j ∈ s) :
    a i * b j + a j * b i ≤ a i * b i + a j * b j := by
  rcases lt_trichotomy (b i) (b j) with h | h | h
  · exact mul_add_mul_le_of_le h.le (hab hi hj)
  · simp [h]
  · simpa only [add_comm] using mul_add_mul_le_of_le h.le (hab hj hi)

/-- Binary rearrangement for oppositely ordered functions on a set, over an ordered semiring. -/
theorem AntivaryOn.mul_add_mul_le_mul_add_mul_of_existsAddOfLE {s : Set ι} {a b : ι → R}
    (hab : AntivaryOn a b s) ⦃i : ι⦄ (hi : i ∈ s) ⦃j : ι⦄ (hj : j ∈ s) :
    a i * b i + a j * b j ≤ a i * b j + a j * b i := by
  rcases lt_trichotomy (b i) (b j) with h | h | h
  · simpa only [add_comm] using mul_add_mul_le_of_le h.le (hab hi hj)
  · simp [h]
  · exact mul_add_mul_le_of_le h.le (hab hj hi)

/-- Binary rearrangement for similarly ordered functions on the whole type, over an
ordered semiring. -/
theorem Monovary.mul_add_mul_le_mul_add_mul_of_existsAddOfLE {a b : ι → R}
    (hab : Monovary a b) (i j : ι) :
    a i * b j + a j * b i ≤ a i * b i + a j * b j :=
  (hab.monovaryOn Set.univ).mul_add_mul_le_mul_add_mul_of_existsAddOfLE (Set.mem_univ i)
    (Set.mem_univ j)

/-- Binary rearrangement for oppositely ordered functions on the whole type, over an
ordered semiring. -/
theorem Antivary.mul_add_mul_le_mul_add_mul_of_existsAddOfLE {a b : ι → R}
    (hab : Antivary a b) (i j : ι) :
    a i * b i + a j * b j ≤ a i * b j + a j * b i :=
  (hab.antivaryOn Set.univ).mul_add_mul_le_mul_add_mul_of_existsAddOfLE (Set.mem_univ i)
    (Set.mem_univ j)
