/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Finite.Prod
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Cauchy products and shifts of finitely supported families

Let `F` and `G` be finitely supported families indexed by an additive monoid `A` with finite
antidiagonals, with values in a semiring `E`, which need not be associative or have a unit. The
product of their sums is the sum of their Cauchy products `∑_(a + b = c) F a * G b`. If `A` is a
canonically ordered cancellative commutative monoid, for instance `ι →₀ ℕ`, this file also treats
the shifts `ν ↦ F (ν - κ)`.

`finsum_mul_sum_eq_sum_mul_finsum` turns an intertwining relation that holds in each degree `ν` into
a relation for the sum `∑ᶠ ν, F ν`. This is how the coproduct relations of the quasi-R-matrix of a
quantum group pass from its components to their sum.

## Main results

* `TauCeti.finite_support_sum_mul_antidiagonal`: the Cauchy products form a finitely supported
  family.
* `TauCeti.finsum_sum_mul_antidiagonal_eq_finsum_mul_finsum`: their sum is the product of the sums
  of `F` and `G`.
* `TauCeti.finsum_ite_le_tsub`: the sum of `F (ν - κ)` over the `ν ≥ κ` is the sum of `F`.
* `TauCeti.finsum_mul_sum_eq_sum_mul_finsum`: the intertwining relation for the sum.
-/

public section

open Finset

namespace TauCeti

variable {A E : Type*}

/-- The Cauchy products of two finitely supported families are finitely supported. -/
theorem finite_support_sum_mul_antidiagonal [AddMonoid A] [HasAntidiagonal A]
    [NonUnitalNonAssocSemiring E] {F G : A → E}
    (hF : (Function.support F).Finite) (hG : (Function.support G).Finite) :
    (Function.support fun ν => ∑ r ∈ antidiagonal ν, F r.1 * G r.2).Finite := by
  refine (Set.Finite.image2 (· + ·) hF hG).subset fun ν hν => ?_
  obtain ⟨r, hr, h0⟩ := exists_ne_zero_of_sum_ne_zero hν
  exact ⟨r.1, left_ne_zero_of_mul h0, r.2, right_ne_zero_of_mul h0, mem_antidiagonal.1 hr⟩

/-- The product of the sums of two finitely supported families is the sum of their Cauchy
products. -/
theorem finsum_sum_mul_antidiagonal_eq_finsum_mul_finsum [AddMonoid A] [HasAntidiagonal A]
    [NonUnitalNonAssocSemiring E] {F G : A → E}
    (hF : (Function.support F).Finite) (hG : (Function.support G).Finite) :
    ∑ᶠ ν, ∑ r ∈ antidiagonal ν, F r.1 * G r.2 = (∑ᶠ ν, F ν) * ∑ᶠ ν, G ν := by
  classical
  let s := hF.toFinset ×ˢ hG.toFinset
  have h (ν : A) : ∑ r ∈ antidiagonal ν, F r.1 * G r.2 =
      ∑ r ∈ s with r.1 + r.2 = ν, F r.1 * G r.2 := by
    refine (sum_subset (fun r hr => mem_antidiagonal.2 (mem_filter.1 hr).2) fun r hr hr' => ?_).symm
    by_contra h0
    refine hr' (mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, mem_antidiagonal.1 hr⟩)
    · exact hF.mem_toFinset.2 (left_ne_zero_of_mul h0)
    · exact hG.mem_toFinset.2 (right_ne_zero_of_mul h0)
  rw [finsum_congr h, finsum_eq_sum_of_support_subset _ (s := s.image fun r => r.1 + r.2),
    sum_fiberwise_of_maps_to (g := fun r : A × A => r.1 + r.2)
      fun r hr => mem_image_of_mem _ hr, finsum_eq_sum F hF,
    finsum_eq_sum G hG, sum_mul_sum, sum_product]
  intro ν hν
  obtain ⟨r, hr, -⟩ := exists_ne_zero_of_sum_ne_zero hν
  exact mem_coe.2 (mem_image.2 ⟨r, (mem_filter.1 hr).1, (mem_filter.1 hr).2⟩)

section Shift

variable [AddCommMonoid A] [PartialOrder A] [IsOrderedCancelAddMonoid A] [CanonicallyOrderedAdd A]
  [Sub A] [OrderedSub A] [DecidableLE A]

/-- Shifting the index by `κ` does not change the sum of a family. -/
theorem finsum_ite_le_tsub [AddCommMonoid E] (F : A → E) (κ : A) :
    ∑ᶠ ν, (if κ ≤ ν then F (ν - κ) else 0) = ∑ᶠ ν, F ν := by
  rw [← finsum_comp_eq_of_injective (add_left_injective κ) (fun ν => if κ ≤ ν then F (ν - κ) else 0)
    fun ν hν => ite_eq_right fun h => hν ⟨ν - κ, tsub_add_cancel_of_le h⟩]
  exact finsum_congr fun ν => by simp only [le_add_self, ite_true, add_tsub_cancel_right]

/-- If `F ν` satisfies `∑ⱼ F (ν - κ j) x j = ∑ⱼ y j F (ν - κ j)` for every `ν`, where `j` runs over
the indices with `κ j ≤ ν`, then the sum of `F` intertwines `∑ⱼ x j` and `∑ⱼ y j`. No condition on
the support of `F` is needed, since `∑ᶠ ν, F ν = 0` when it is infinite. -/
theorem finsum_mul_sum_eq_sum_mul_finsum {σ : Type*} [NonUnitalNonAssocSemiring E] {F : A → E}
    (s : Finset σ) (κ : σ → A) (x y : σ → E)
    (h : ∀ ν, ∑ j ∈ s, (if κ j ≤ ν then F (ν - κ j) * x j else 0) =
      ∑ j ∈ s, (if κ j ≤ ν then y j * F (ν - κ j) else 0)) :
    (∑ᶠ ν, F ν) * ∑ j ∈ s, x j = (∑ j ∈ s, y j) * ∑ᶠ ν, F ν := by
  -- If the support of `F` is infinite, then both sides are zero.
  by_cases hF : (Function.support F).Finite
  swap
  · rw [finsum_of_infinite_support (f := F) hF, zero_mul, mul_zero]
  have hfin (f : A → E) (hf : Function.support f ⊆ Function.support F) (j : σ) :
      (Function.support fun ν => if κ j ≤ ν then f (ν - κ j) else 0).Finite := by
    refine (hF.image (· + κ j)).subset fun ν hν => ?_
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hν
    obtain ⟨hj, hν⟩ := hν
    exact ⟨_, hf hν, tsub_add_cancel_of_le hj⟩
  have h' := finsum_congr h
  rw [finsum_sum_comm _ _ fun j _ => hfin (fun ν => F ν * x j)
      (fun ν hν => left_ne_zero_of_mul hν) j,
    finsum_sum_comm _ _ fun j _ => hfin (fun ν => y j * F ν)
      (fun ν hν => right_ne_zero_of_mul hν) j] at h'
  rw [mul_sum, sum_mul]
  refine (sum_congr rfl fun j _ => ?_).trans (h'.trans (sum_congr rfl fun j _ => ?_))
  · rw [finsum_ite_le_tsub (fun ν => F ν * x j), finsum_mul' _ _ hF]
  · rw [finsum_ite_le_tsub (fun ν => y j * F ν), mul_finsum' _ _ hF]

end Shift

end TauCeti
