/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Equation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Parameters
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The fibres of the Legendre `j`-invariant

The Legendre curve `y² = x (x - 1) (x - λ)` has `j`-invariant
`j(λ) = 256 (λ² - λ + 1)³ / (λ² (1 - λ)²)`. Two admissible parameters `λ, μ ≠ 0, 1` have the same
`j`-invariant exactly when `μ` is one of the six values
`λ, 1 / λ, 1 - λ, 1 / (1 - λ), λ / (λ - 1), (λ - 1) / λ`, because
`(μ² - μ + 1)³ λ² (1 - λ)² - (λ² - λ + 1)³ μ² (1 - μ)²` is the product of the six differences
between `μ` and these values, up to a unit.

The six values are pairwise distinct for general `λ`. In characteristic different from `2` and `3`
they collapse in two cases:

* `j(λ) = 0`, equivalently `λ² - λ + 1 = 0`, where only `λ` and `1 - λ` remain;
* `j(λ) = 1728`, equivalently `(λ + 1) (λ - 2) (2 λ - 1) = 0`, where only `-1`, `2` and `1 / 2`
  remain.

So `λ ↦ j(λ)` is six-to-one, except that it is two-to-one above `0` and three-to-one above `1728`.

## Main results

* `TauCeti.legendre_j_eq_iff_mem_range_legendreParameters`: the fibre of `j` through `λ`.
* `TauCeti.legendre_j_eq_zero_iff` and `TauCeti.legendre_j_eq_1728_iff`: the parameters above `0`
  and `1728`.
* `TauCeti.ncard_setOf_legendre_j_eq`: the number of parameters in a fibre.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1.7(c).
-/

public section

namespace TauCeti

variable {K : Type*} [Field K] {l m : K}

/-- If the Legendre curve with parameter `l` is elliptic, then `2 ≠ 0` and `l ≠ 0, 1`. -/
private theorem ne_zero_and_ne_one_of_isElliptic_legendre (l : K) [(legendre l).IsElliptic] :
    (2 : K) ≠ 0 ∧ l ≠ 0 ∧ l ≠ 1 := by
  simpa [sub_eq_zero, and_assoc] using (isElliptic_legendre_iff l).mp ‹_›

/-- The Legendre `j`-invariant vanishes exactly at the roots of `λ² - λ + 1`. -/
theorem legendre_j_eq_zero_iff [(legendre l).IsElliptic] :
    (legendre l).j = 0 ↔ l ^ 2 - l + 1 = 0 := by
  obtain ⟨h2, h₀, h₁⟩ := ne_zero_and_ne_one_of_isElliptic_legendre l
  have h256 : (256 : K) ≠ 0 := by
    rw [show (256 : K) = 2 ^ 8 by norm_num]
    exact pow_ne_zero _ h2
  simp [h₀, sub_ne_zero.mpr h₁.symm, h256]

/-- The Legendre `j`-invariant is `1728` exactly at the parameters `-1`, `2` and `1 / 2`. -/
theorem legendre_j_eq_1728_iff [(legendre l).IsElliptic] :
    (legendre l).j = 1728 ↔ l = -1 ∨ l = 2 ∨ l = 2⁻¹ := by
  obtain ⟨h2, h₀, h₁⟩ := ne_zero_and_ne_one_of_isElliptic_legendre l
  have h₁' : 1 - l ≠ 0 := sub_ne_zero.mpr h₁.symm
  have h64 : (64 : K) ≠ 0 := by
    rw [show (64 : K) = 2 ^ 6 by norm_num]
    exact pow_ne_zero _ h2
  -- `256 (l² - l + 1)³ - 1728 l² (1 - l)² = 64 ((l + 1) (l - 2) (2 l - 1))²`
  rw [legendre_j, div_eq_iff (mul_ne_zero (pow_ne_zero 2 h₀) (pow_ne_zero 2 h₁')), ← sub_eq_zero,
    show 256 * (l ^ 2 - l + 1) ^ 3 - 1728 * (l ^ 2 * (1 - l) ^ 2) =
      64 * ((l + 1) * ((l - 2) * (2 * l - 1))) ^ 2 by ring, mul_eq_zero, or_iff_right h64,
    sq_eq_zero_iff, mul_eq_zero, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero, sub_eq_zero,
    mul_comm, mul_eq_one_iff_eq_inv₀ h2]

/-- **The fibres of the Legendre `j`-invariant.** Two elliptic Legendre curves, with parameters `l`
and `m`, have the same `j`-invariant exactly when `m` is one of the six Legendre parameters attached
to `l`. -/
theorem legendre_j_eq_iff_mem_range_legendreParameters [(legendre l).IsElliptic]
    [(legendre m).IsElliptic] :
    (legendre m).j = (legendre l).j ↔ m ∈ Set.range (legendreParameters l) := by
  obtain ⟨h2, hl₀, hl₁⟩ := ne_zero_and_ne_one_of_isElliptic_legendre l
  obtain ⟨-, hm₀, hm₁⟩ := ne_zero_and_ne_one_of_isElliptic_legendre m
  have hl₁' : 1 - l ≠ 0 := sub_ne_zero.mpr hl₁.symm
  have hl₁'' : l - 1 ≠ 0 := sub_ne_zero.mpr hl₁
  have hm₁' : 1 - m ≠ 0 := sub_ne_zero.mpr hm₁.symm
  have h256 : (256 : K) ≠ 0 := by
    rw [show (256 : K) = 2 ^ 8 by norm_num]
    exact pow_ne_zero _ h2
  -- the difference of the two sides, after clearing denominators, splits into six factors
  have hfactor : 256 * (m ^ 2 - m + 1) ^ 3 * (l ^ 2 * (1 - l) ^ 2) -
      256 * (l ^ 2 - l + 1) ^ 3 * (m ^ 2 * (1 - m) ^ 2) =
      256 * ((l - m) * ((m * l - 1) * ((m - (1 - l)) * ((m * (1 - l) - 1) *
        ((m * (l - 1) - l) * (m * l - (l - 1))))))) := by
    ring
  rw [legendre_j, legendre_j, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hm₀) (pow_ne_zero 2 hm₁'))
    (mul_ne_zero (pow_ne_zero 2 hl₀) (pow_ne_zero 2 hl₁')), ← sub_eq_zero, hfactor]
  simp only [mul_eq_zero, h256, false_or, sub_eq_zero, Set.mem_range, Fin.exists_fin_succ,
    legendreParameters_def]
  simp [eq_comm (b := m), mul_eq_one_iff_eq_inv₀ hl₀, mul_eq_one_iff_eq_inv₀ hl₁',
    eq_div_iff hl₁'', eq_div_iff hl₀]

/-- At a root of `l² - l + 1` the six Legendre parameters are `l` and `1 - l`. -/
theorem range_legendreParameters_of_sq_sub_self_add_one_eq_zero (hl : l ^ 2 - l + 1 = 0) :
    Set.range (legendreParameters l) = {l, 1 - l} := by
  have h₀ : l ≠ 0 := by rintro rfl; simp at hl
  have h₁ : l - 1 ≠ 0 := fun h ↦ one_ne_zero (α := K) (by linear_combination hl - l * h)
  have h₁' : 1 - l ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp h₁).symm
  have e₁ : l⁻¹ = 1 - l := by rw [← mul_eq_one_iff_inv_eq₀ h₀]; linear_combination -hl
  have e₃ : (1 - l)⁻¹ = l := by rw [← mul_eq_one_iff_inv_eq₀ h₁']; linear_combination -hl
  have e₄ : l / (l - 1) = 1 - l := by rw [div_eq_iff h₁]; linear_combination hl
  have e₅ : (l - 1) / l = l := by rw [div_eq_iff h₀]; linear_combination -hl
  ext m
  simp only [legendreParameters_def, e₁, e₃, e₄, e₅, Matrix.range_cons, Matrix.range_empty,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
  tauto

/-- The six Legendre parameters attached to `-1`, `2` or `1 / 2` are `-1`, `2` and `1 / 2`. -/
theorem range_legendreParameters_of_eq_neg_one_or (h2 : (2 : K) ≠ 0)
    (hl : l = -1 ∨ l = 2 ∨ l = 2⁻¹) :
    Set.range (legendreParameters l) = {-1, 2, 2⁻¹} := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp <;> grind
  · -- the labels at which `-1`, `2` and `1 / 2` occur
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    rcases hl with rfl | rfl | rfl
    · exact ⟨⟨0, by simp⟩, ⟨2, by simp; norm_num⟩, ⟨3, by simp; norm_num⟩⟩
    · exact ⟨⟨2, by simp; norm_num⟩, ⟨0, by simp⟩, ⟨1, by simp⟩⟩
    · exact ⟨⟨5, by simp; grind⟩, ⟨1, by simp⟩, ⟨0, by simp⟩⟩

/-- Away from the parameters above `0` and `1728`, the six Legendre parameters are distinct. -/
theorem legendreParameters_injective (h₀ : l ≠ 0) (h₁ : l ≠ 1) (hl : l ^ 2 - l + 1 ≠ 0)
    (hl' : ¬(l = -1 ∨ l = 2 ∨ l = 2⁻¹)) : Function.Injective (legendreParameters l) := by
  refine .of_lt_imp_ne fun i j hij h ↦ ?_
  -- the numerator of each of the fifteen differences is, up to sign, a product of the nonzero
  -- factors `l`, `l - 1`, `l + 1`, `l - 2`, `2 l - 1` and `l ^ 2 - l + 1`
  fin_cases i <;> fin_cases j <;> simp at hij h <;> grind

/-- **The Legendre `j`-invariant is six-to-one, except above `0` and `1728`.** In characteristic
different from `2` and `3`, the number of parameters `m` whose Legendre curve is elliptic with the
same `j`-invariant `j` as that of `l` is `2` when `j = 0`, `3` when `j = 1728`, and `6` otherwise.
Characteristic `2` is excluded by the ellipticity of the curve at `l`. -/
theorem ncard_setOf_legendre_j_eq [DecidableEq K] (h3 : (3 : K) ≠ 0) [(legendre l).IsElliptic]
    {j : K} (hj : (legendre l).j = j) :
    {m : K | ∃ _ : (legendre m).IsElliptic, (legendre m).j = j}.ncard =
      if j = 0 then 2 else if j = 1728 then 3 else 6 := by
  obtain ⟨h2, h₀, h₁⟩ := ne_zero_and_ne_one_of_isElliptic_legendre l
  have hset : {m : K | ∃ _ : (legendre m).IsElliptic, (legendre m).j = j} =
      Set.range (legendreParameters l) := by
    ext m
    constructor
    · rintro ⟨_, hm⟩
      exact legendre_j_eq_iff_mem_range_legendreParameters.mp (hm.trans hj.symm)
    · intro hm
      obtain ⟨i, rfl⟩ := id hm
      have : (legendre (legendreParameters l i)).IsElliptic :=
        (isElliptic_legendre_iff_ne_zero _ h2).mpr
          ⟨legendreParameters_ne_zero h₀ h₁ i, legendreParameters_ne_one h₀ h₁ i⟩
      exact ⟨this, (legendre_j_eq_iff_mem_range_legendreParameters.mpr hm).trans hj⟩
  rw [hset]
  split_ifs with hj₀ hj₁
  · -- above `0`
    have hl := legendre_j_eq_zero_iff.mp (hj.trans hj₀)
    rw [range_legendreParameters_of_sq_sub_self_add_one_eq_zero hl, Set.ncard_pair]
    exact fun h ↦ h3 (by linear_combination 4 * hl - (2 * l - 1) * h)
  · -- above `1728`
    have hl := legendre_j_eq_1728_iff.mp (hj.trans hj₁)
    rw [range_legendreParameters_of_eq_neg_one_or h2 hl, Set.ncard_eq_three]
    refine ⟨-1, 2, 2⁻¹, fun h ↦ h3 (by linear_combination -h), fun h ↦ h3 ?_, fun h ↦ h3 ?_, rfl⟩
    · rw [← mul_eq_one_iff_eq_inv₀ h2] at h
      linear_combination -h
    · rw [← mul_eq_one_iff_eq_inv₀ h2] at h
      linear_combination h
  · -- the general fibre
    rw [Set.ncard_range_of_injective (legendreParameters_injective h₀ h₁
      (fun h ↦ hj₀ (hj.symm.trans (legendre_j_eq_zero_iff.mpr h)))
      (fun h ↦ hj₁ (hj.symm.trans (legendre_j_eq_1728_iff.mpr h)))), Nat.card_fin]

end TauCeti
