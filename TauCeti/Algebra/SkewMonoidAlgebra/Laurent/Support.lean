/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.SkewMonoidAlgebra.Support

/-!
# Support bounds and integer-indexed monomial coefficients for skew Laurent operators

This file provides integer-indexed monomial multiplication coefficient formulas
(`SkewMonoidAlgebra.coeff_single_mul_ofAdd` and `SkewMonoidAlgebra.coeff_mul_single_ofAdd`) and
a product support bound (`SkewMonoidAlgebra.coeff_mul_eq_zero_outside`) for skew Laurent operators.
-/

public section

open Multiplicative

namespace SkewMonoidAlgebra

variable {R : Type*} [Semiring R] [MulSemiringAction (Multiplicative ℤ) R]

/-- The integer-indexed coefficient of a left monomial product `single a c * P`. -/
theorem coeff_single_mul_ofAdd (a : Multiplicative ℤ) (c : R)
    (P : SkewMonoidAlgebra R (Multiplicative ℤ)) (i : ℤ) :
    (single a c * P).coeff (ofAdd i) = c * (a • P.coeff (ofAdd (i - a.toAdd))) := by
  rw [coeff_single_mul, inv_mul_eq_div, ofAdd_sub, ofAdd_toAdd]

/-- The integer-indexed coefficient of a right monomial product `P * single a c`. -/
theorem coeff_mul_single_ofAdd (P : SkewMonoidAlgebra R (Multiplicative ℤ))
    (a : Multiplicative ℤ) (c : R) (i : ℤ) :
    (P * single a c).coeff (ofAdd i) =
      P.coeff (ofAdd (i - a.toAdd)) * (ofAdd (i - a.toAdd) • c) := by
  rw [coeff_mul_single, ← div_eq_mul_inv, ofAdd_sub, ofAdd_toAdd]

/-- If `f` vanishes outside `[a₁, b₁]` and `g` vanishes outside `[a₂, b₂]`, then `f * g`
vanishes outside `[a₁ + a₂, b₁ + b₂]`. -/
theorem coeff_mul_eq_zero_outside
    {f g : SkewMonoidAlgebra R (Multiplicative ℤ)} {a₁ b₁ a₂ b₂ : ℤ}
    (hf : ∀ i : ℤ, i < a₁ ∨ b₁ < i → f.coeff (ofAdd i) = 0)
    (hg : ∀ i : ℤ, i < a₂ ∨ b₂ < i → g.coeff (ofAdd i) = 0)
    {i : ℤ} (hi : i < a₁ + a₂ ∨ b₁ + b₂ < i) : (f * g).coeff (ofAdd i) = 0 := by
  classical
  by_contra h0
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_mul.mp (support_mul f g (mem_support_iff.mpr h0))
  have hx' : a₁ ≤ x.toAdd ∧ x.toAdd ≤ b₁ :=
    by_contra fun h ↦ mem_support_iff.mp hx (hf x.toAdd (by omega))
  have hy' : a₂ ≤ y.toAdd ∧ y.toAdd ≤ b₂ :=
    by_contra fun h ↦ mem_support_iff.mp hy (hg y.toAdd (by omega))
  have hsum : x.toAdd + y.toAdd = i := by
    simpa [toAdd_mul] using congrArg toAdd hxy
  omega

section Extremal

variable {K : Type*} [Ring K]

local notation "D" => SkewMonoidAlgebra K (Multiplicative ℤ)

/-- A nonzero skew Laurent operator has a nonempty set of exponents. -/
public theorem image_toAdd_nonempty {P : D} (hP : P ≠ 0) : (P.support.image toAdd).Nonempty :=
  by_contra fun he ↦ hP (support_eq_empty.mp
    (Finset.image_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp he)))

/-- A nonzero skew Laurent operator has a greatest exponent. -/
public theorem exists_isGreatest_support {P : D} (hP : P ≠ 0) :
    ∃ u : ℤ, P.coeff (ofAdd u) ≠ 0 ∧ ∀ i : ℤ, u < i → P.coeff (ofAdd i) = 0 := by
  have hne := image_toAdd_nonempty hP
  refine ⟨(P.support.image toAdd).max' hne, ?_, fun i hi ↦ by_contra fun h0 ↦ ?_⟩
  · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
    rw [← hxe, ofAdd_toAdd]; exact mem_support_iff.mp hx
  · have := Finset.le_max' _ i
      (Finset.mem_image.mpr ⟨ofAdd i, mem_support_iff.mpr h0, toAdd_ofAdd i⟩); omega

/-- A nonzero skew Laurent operator has a least exponent. -/
public theorem exists_isLeast_support {P : D} (hP : P ≠ 0) :
    ∃ l : ℤ, P.coeff (ofAdd l) ≠ 0 ∧ ∀ i : ℤ, i < l → P.coeff (ofAdd i) = 0 := by
  have hne := image_toAdd_nonempty hP
  refine ⟨(P.support.image toAdd).min' hne, ?_, fun i hi ↦ by_contra fun h0 ↦ ?_⟩
  · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
    rw [← hxe, ofAdd_toAdd]; exact mem_support_iff.mp hx
  · have := Finset.min'_le _ i
      (Finset.mem_image.mpr ⟨ofAdd i, mem_support_iff.mpr h0, toAdd_ofAdd i⟩); omega

variable [MulSemiringAction (Multiplicative ℤ) K]

/-- Compute a coefficient when only one exponent pair can contribute. -/
public theorem coeff_mul_eq_of_unique {P Q : D} {a b : ℤ}
    (huniq : ∀ x ∈ P.coeff.support, x ≠ ofAdd a → Q.coeff (x⁻¹ * ofAdd (a + b)) = 0) :
    (P * Q).coeff (ofAdd (a + b)) = P.coeff (ofAdd a) * (ofAdd a • Q.coeff (ofAdd b)) := by
  classical
  rw [coeff_mul_left, Finsupp.sum]
  by_cases hmem : ofAdd a ∈ P.coeff.support
  · rw [Finset.sum_eq_single (ofAdd a)
      (fun x hx hne ↦ by rw [huniq x hx hne, smul_zero, mul_zero]) (fun h ↦ absurd hmem h),
      ← ofAdd_neg, ← ofAdd_add, neg_add_cancel_left]
  · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul, Finset.sum_eq_zero]
    exact fun x hx ↦ by rw [huniq x hx fun h ↦ hmem (h ▸ hx), smul_zero, mul_zero]

/-- The coefficient at the sum of two upper support bounds is a twisted product. -/
public theorem coeff_mul_eq_top {P Q : D} {a b : ℤ}
    (hP : ∀ i : ℤ, a < i → P.coeff (ofAdd i) = 0)
    (hQ : ∀ i : ℤ, b < i → Q.coeff (ofAdd i) = 0) :
    (P * Q).coeff (ofAdd (a + b)) = P.coeff (ofAdd a) * (ofAdd a • Q.coeff (ofAdd b)) :=
  coeff_mul_eq_of_unique fun x hx hne ↦ by
    have hxa : x.toAdd ≤ a :=
      not_lt.mp fun h ↦ Finsupp.mem_support_iff.mp hx (by simpa using hP _ h)
    have hlt : x.toAdd < a := lt_of_le_of_ne hxa fun h ↦ hne (toAdd.injective (by simpa using h))
    rw [← ofAdd_toAdd x, ← ofAdd_neg, ← ofAdd_add]; exact hQ _ (by omega)

/-- The coefficient at the sum of two lower support bounds is a twisted product. -/
public theorem coeff_mul_eq_bot {P Q : D} {a b : ℤ}
    (hP : ∀ i : ℤ, i < a → P.coeff (ofAdd i) = 0) (hQ : ∀ i : ℤ, i < b → Q.coeff (ofAdd i) = 0) :
    (P * Q).coeff (ofAdd (a + b)) = P.coeff (ofAdd a) * (ofAdd a • Q.coeff (ofAdd b)) :=
  coeff_mul_eq_of_unique fun x hx hne ↦ by
    have hxa : a ≤ x.toAdd :=
      not_lt.mp fun h ↦ Finsupp.mem_support_iff.mp hx (by simpa using hP _ h)
    have hgt : a < x.toAdd :=
      lt_of_le_of_ne hxa fun h ↦ hne (toAdd.injective (by simpa using h.symm))
    rw [← ofAdd_toAdd x, ← ofAdd_neg, ← ofAdd_add]; exact hQ _ (by omega)

/-- Skew Laurent operators over a ring without zero divisors have no zero divisors. -/
public instance instNoZeroDivisors [NoZeroDivisors K] : NoZeroDivisors D where
  eq_zero_or_eq_zero_of_mul_eq_zero {P Q} hPQ := by
    by_contra h; push Not at h
    obtain ⟨uP, hPu, hPtop⟩ := exists_isGreatest_support h.left
    obtain ⟨uQ, hQu, hQtop⟩ := exists_isGreatest_support h.right
    have hc := coeff_mul_eq_top hPtop hQtop; rw [hPQ, coeff_zero] at hc
    exact mul_ne_zero hPu ((smul_ne_zero_iff_ne (ofAdd uP)).mpr hQu) hc.symm

end Extremal

end SkewMonoidAlgebra
