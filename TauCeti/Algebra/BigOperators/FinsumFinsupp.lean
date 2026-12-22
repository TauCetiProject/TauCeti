/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Finsupp.Order
import Mathlib.Basic.Finite.Prod

/-!
# Cauchy products and shifts of finitely supported families

Let `F` and `G` be finitely supported families with values in a ring `E`, indexed by an additive
monoid `A` with finite antidiagonals. The product of their sums is the sum of their Cauchy products
`∑_(a + b = c) F a * G b`. For `A = ι →₀ ℕ` this file also treats the shifts by `j εᵢ`, the
functions with value `j` at `i` and `0` elsewhere.

`finsum_mul_sum_eq_sum_mul_finsum` turns an intertwining relation that holds in each degree `ν` into
a relation for the sum `∑ᵥ F ν`. This is how the coproduct relations of the quasi-R-matrix of a
quantum group pass from its components to their sum.

## Main results

* `TauCeti.finite_support_antidiagonal_mul`: the Cauchy products form a finitely supported family.
* `TauCeti.finsum_antidiagonal_mul`: their sum is the product of the sums of `F` and `G`.
* `TauCeti.finsum_tsub_single`: the sum of `F (ν - j εᵢ)` over the `ν` with `j ≤ ν i` is the sum of
  `F`.
* `TauCeti.finsum_mul_sum_eq_sum_mul_finsum`: the intertwining relation for the sum.
-/

public section

open Finset

namespace TauCeti

variable {ι A E : Type*}

/-- Shifting the index by `j εᵢ` does not change a finite sum over `ι →₀ ℕ`. -/
theorem finsum_tsub_single [AddCommMonoid E] (F : (ι →₀ ℕ) → E) (i : ι) (j : ℕ) :
    ∑ᶠ ν, (if j ≤ ν i then F (ν - Finsupp.single i j) else 0) = ∑ᶠ ν, F ν := by
  classical
  have hinj : Function.Injective fun ν : ι →₀ ℕ => ν + Finsupp.single i j :=
    add_left_injective _
  have h (ν : ι →₀ ℕ) : (if j ≤ ν i then F (ν - Finsupp.single i j) else 0) =
      ∑ᶠ _ : ν ∈ Set.range fun ν : ι →₀ ℕ => ν + Finsupp.single i j,
        F (ν - Finsupp.single i j) := by
    have hν : ν ∈ Set.range (fun ν : ι →₀ ℕ => ν + Finsupp.single i j) ↔ j ≤ ν i := by
      refine ⟨?_, fun h => ⟨ν - Finsupp.single i j, tsub_add_cancel_of_le ?_⟩⟩
      · rintro ⟨κ, rfl⟩
        simp
      · simpa using h
    rw [finsum_eq_if, ite_congr (propext hν) (fun _ => rfl) fun _ => rfl]
  rw [finsum_congr h, finsum_mem_range hinj]
  simp only [add_tsub_cancel_right]

/-- The Cauchy products of two finitely supported families are finitely supported. -/
theorem finite_support_antidiagonal_mul [AddMonoid A] [HasAntidiagonal A]
    [NonUnitalNonAssocSemiring E] {F G : A → E}
    (hF : (Function.support F).Finite) (hG : (Function.support G).Finite) :
    (Function.support fun ν => ∑ r ∈ antidiagonal ν, F r.1 * G r.2).Finite := by
  refine (Set.Finite.image2 (· + ·) hF hG).subset fun ν hν => ?_
  obtain ⟨r, hr, h0⟩ := exists_ne_zero_of_sum_ne_zero hν
  exact ⟨r.1, left_ne_zero_of_mul h0, r.2, right_ne_zero_of_mul h0, mem_antidiagonal.1 hr⟩

/-- The product of the sums of two finitely supported families is the sum of their Cauchy
products. -/
theorem finsum_antidiagonal_mul [AddMonoid A] [HasAntidiagonal A] [NonUnitalNonAssocSemiring E]
    {F G : A → E}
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

/-- If `F ν` satisfies `∑ⱼ F (ν - j εᵢ) xⱼ = ∑ⱼ yⱼ F (ν - j εᵢ)` for every `ν`, then the sum of `F`
intertwines `∑ⱼ xⱼ` and `∑ⱼ yⱼ`. No condition on the support of `F` is needed, since `∑ᶠ ν, F ν = 0`
when it is infinite. -/
theorem finsum_mul_sum_eq_sum_mul_finsum [NonUnitalNonAssocSemiring E] {F : (ι →₀ ℕ) → E}
    (i : ι) (s : Finset ℕ) (x y : ℕ → E)
    (h : ∀ ν : ι →₀ ℕ, ∑ j ∈ s, (if j ≤ ν i then F (ν - Finsupp.single i j) * x j else 0) =
      ∑ j ∈ s, (if j ≤ ν i then y j * F (ν - Finsupp.single i j) else 0)) :
    (∑ᶠ ν, F ν) * ∑ j ∈ s, x j = (∑ j ∈ s, y j) * ∑ᶠ ν, F ν := by
  -- If the support of `F` is infinite, then both sides are zero.
  by_cases hF : (Function.support F).Finite
  swap
  · rw [finsum_of_infinite_support (f := F) hF, zero_mul, mul_zero]
  have hfin (f : (ι →₀ ℕ) → E) (hf : Function.support f ⊆ Function.support F) (j : ℕ) :
      (Function.support fun ν : ι →₀ ℕ =>
        if j ≤ ν i then f (ν - Finsupp.single i j) else 0).Finite := by
    refine (hF.image fun ν => ν + Finsupp.single i j).subset fun ν hν => ?_
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hν
    obtain ⟨hj, hν⟩ := hν
    exact ⟨_, hf hν, tsub_add_cancel_of_le (by simpa using hj)⟩
  have h' := finsum_congr h
  rw [finsum_sum_comm _ _ fun j _ => hfin (fun ν => F ν * x j)
      (fun ν hν => left_ne_zero_of_mul hν) j,
    finsum_sum_comm _ _ fun j _ => hfin (fun ν => y j * F ν)
      (fun ν hν => right_ne_zero_of_mul hν) j] at h'
  rw [mul_sum, sum_mul]
  refine (sum_congr rfl fun j _ => ?_).trans (h'.trans (sum_congr rfl fun j _ => ?_))
  · rw [finsum_tsub_single (fun ν => F ν * x j) i j, finsum_mul' _ _ hF]
  · rw [finsum_tsub_single (fun ν => y j * F ν) i j, mul_finsum' _ _ hF]

end TauCeti
