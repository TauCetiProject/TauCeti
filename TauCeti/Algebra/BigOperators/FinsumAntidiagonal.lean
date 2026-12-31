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

Let `F` and `G` be finitely supported families indexed by a type `A` with an addition and finite
antidiagonals, with values in a semiring `E`, which need not be associative or have a unit. The
product of their sums is the sum of their Cauchy products `∑_(a + b = c) F a * G b`. The addition
of `A` need not be associative or have a zero. If `A` is a canonically ordered cancellative
commutative monoid, for instance `ι →₀ ℕ`, this file also treats the shifts `ν ↦ F (ν - κ)`.

`finsum_mul_sum_eq_sum_mul_finsum` turns an intertwining relation that holds in each degree `ν` into
a relation for the sum `∑ᶠ ν, F ν`. This is how the coproduct relations of the quasi-R-matrix of a
quantum group pass from its components to their sum.

## Main results

* `Function.HasFiniteSupport.sum_mul_antidiagonal`: the Cauchy products form a finitely supported
  family.
* `Function.HasFiniteSupport.finsum_mul_finsum_eq_finsum_sum_antidiagonal`: the product of the sums
  of `F` and `G` is the sum of their Cauchy products.
* `TauCeti.finsum_ite_le_tsub`: the sum of `F (ν - κ)` over the `ν ≥ κ` is the sum of `F`.
* `Function.HasFiniteSupport.ite_le_tsub`: the shift by `κ` of a finitely supported family is
  finitely supported.
* `TauCeti.finsum_eq_of_telescope`: if `a ν` is `b ν - b (ν - κ) + c (ν - κ)` for a finitely
  supported `b`, where the terms at `ν - κ` are omitted unless `κ ≤ ν`, then `a` and `c` have the
  same sum. No condition on the supports of `a` and `c` is needed.
* `Finset.finsum_mul_sum_eq_sum_mul_finsum`: the intertwining relation for the sum.
-/

public section

open Finset

variable {A E : Type*}

namespace Function.HasFiniteSupport

variable [Add A] [HasAntidiagonal A] [NonUnitalNonAssocSemiring E] {F G : A → E}

/-- The Cauchy products of two finitely supported families are finitely supported. -/
@[fun_prop]
theorem sum_mul_antidiagonal (hF : F.HasFiniteSupport) (hG : G.HasFiniteSupport) :
    (fun ν => ∑ r ∈ antidiagonal ν, F r.1 * G r.2).HasFiniteSupport := by
  refine (Set.Finite.image2 (· + ·) hF hG).subset fun ν hν => ?_
  obtain ⟨r, hr, h0⟩ := exists_ne_zero_of_sum_ne_zero hν
  exact ⟨r.1, left_ne_zero_of_mul h0, r.2, right_ne_zero_of_mul h0, mem_antidiagonal.1 hr⟩

/-- The product of the sums of two finitely supported families is the sum of their Cauchy
products. -/
theorem finsum_mul_finsum_eq_finsum_sum_antidiagonal (hF : F.HasFiniteSupport)
    (hG : G.HasFiniteSupport) :
    (∑ᶠ ν, F ν) * ∑ᶠ ν, G ν = ∑ᶠ ν, ∑ r ∈ antidiagonal ν, F r.1 * G r.2 := by
  classical
  let s := hF.toFinset ×ˢ hG.toFinset
  have h (ν : A) : ∑ r ∈ antidiagonal ν, F r.1 * G r.2 =
      ∑ r ∈ s with r.1 + r.2 = ν, F r.1 * G r.2 := by
    refine (sum_subset (fun r hr => mem_antidiagonal.2 (mem_filter.1 hr).2) fun r hr hr' => ?_).symm
    by_contra h0
    refine hr' (mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, mem_antidiagonal.1 hr⟩)
    · exact hF.mem_toFinset.2 (left_ne_zero_of_mul h0)
    · exact hG.mem_toFinset.2 (right_ne_zero_of_mul h0)
  symm
  rw [finsum_congr h, finsum_sum_filter (fun r : A × A => r.1 + r.2) s, finsum_eq_sum F hF,
    finsum_eq_sum G hG, sum_mul_sum, sum_product]

end Function.HasFiniteSupport

section Shift

variable [AddCommMonoid A] [PartialOrder A] [IsOrderedCancelAddMonoid A] [CanonicallyOrderedAdd A]
  [Sub A] [OrderedSub A] [DecidableLE A]

/-- Shifting the index by `κ` does not change the sum of a family. -/
theorem TauCeti.finsum_ite_le_tsub [AddCommMonoid E] (F : A → E) (κ : A) :
    ∑ᶠ ν, (if κ ≤ ν then F (ν - κ) else 0) = ∑ᶠ ν, F ν := by
  rw [← finsum_comp_eq_of_injective (add_left_injective κ) (fun ν => if κ ≤ ν then F (ν - κ) else 0)
    fun ν hν => ite_eq_right fun h => hν ⟨ν - κ, tsub_add_cancel_of_le h⟩]
  exact finsum_congr fun ν => by simp only [le_add_self, ite_true, add_tsub_cancel_right]

/-- The shift by `κ` of a finitely supported family is finitely supported. -/
theorem Function.HasFiniteSupport.ite_le_tsub [Zero E] {F : A → E} (hF : F.HasFiniteSupport)
    (κ : A) : (fun ν => if κ ≤ ν then F (ν - κ) else 0).HasFiniteSupport := by
  refine (Set.Finite.image (· + κ) hF).subset fun ν hν => ?_
  rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hν
  obtain ⟨hκ, hν⟩ := hν
  exact ⟨_, hν, tsub_add_cancel_of_le hκ⟩

omit [DecidableLE A] in
/-- Let `b` be finitely supported. If `a ν = b ν` unless `κ ≤ ν`, and
`a (ν + κ) = b (ν + κ) - b ν + c ν` for every `ν`, then `a` and `c` have the same sum. -/
theorem TauCeti.finsum_eq_of_telescope [AddCommGroup E] {a b c : A → E} (κ : A)
    (hb : b.HasFiniteSupport) (h₀ : ∀ ν, ¬ κ ≤ ν → a ν = b ν)
    (h₁ : ∀ ν, a (ν + κ) = b (ν + κ) - b ν + c ν) : ∑ᶠ ν, a ν = ∑ᶠ ν, c ν := by
  classical
  -- If the support of `c` is infinite, then so is that of `a`, and both sums are zero.
  by_cases hc : c.HasFiniteSupport
  swap
  · have ha : ¬ a.HasFiniteSupport := fun ha => hc <|
      (((ha.union hb).preimage (add_left_injective κ).injOn).union hb).subset fun ν hν => by
        by_contra h
        simp only [Set.mem_union, Set.mem_preimage, Function.mem_support, not_or, not_not] at h
        exact hν (by simpa [h.1.1, h.1.2, h.2] using (h₁ ν).symm)
    rw [finsum_of_not_hasFiniteSupport ha, finsum_of_not_hasFiniteSupport hc]
  have hab (ν : A) : a ν =
      b ν - (if κ ≤ ν then b (ν - κ) else 0) + if κ ≤ ν then c (ν - κ) else 0 := by
    split_ifs with h
    · simpa only [tsub_add_cancel_of_le h] using h₁ (ν - κ)
    · rw [h₀ ν h, sub_zero, add_zero]
  rw [finsum_congr hab, finsum_add_distrib ((hb.union (hb.ite_le_tsub κ)).subset
      (Function.support_sub _ _)) (hc.ite_le_tsub κ), finsum_sub_distrib hb (hb.ite_le_tsub κ),
    finsum_ite_le_tsub, finsum_ite_le_tsub, sub_self, zero_add]

/-- If `F ν` satisfies `∑ⱼ F (ν - κ j) x j = ∑ⱼ y j F (ν - κ j)` for every `ν`, where `j` runs over
the indices with `κ j ≤ ν`, then the sum of `F` intertwines `∑ⱼ x j` and `∑ⱼ y j`. No condition on
the support of `F` is needed, since `∑ᶠ ν, F ν = 0` when it is infinite. -/
theorem Finset.finsum_mul_sum_eq_sum_mul_finsum {σ : Type*} [NonUnitalNonAssocSemiring E]
    {F : A → E} (s : Finset σ) (κ : σ → A) (x y : σ → E)
    (h : ∀ ν, ∑ j ∈ s, (if κ j ≤ ν then F (ν - κ j) * x j else 0) =
      ∑ j ∈ s, (if κ j ≤ ν then y j * F (ν - κ j) else 0)) :
    (∑ᶠ ν, F ν) * ∑ j ∈ s, x j = (∑ j ∈ s, y j) * ∑ᶠ ν, F ν := by
  -- If the support of `F` is infinite, then both sides are zero.
  by_cases hF : F.HasFiniteSupport
  swap
  · rw [finsum_of_not_hasFiniteSupport hF, zero_mul, mul_zero]
  have hfin (f : A → E) (hf : Function.support f ⊆ Function.support F) (j : σ) :
      (fun ν => if κ j ≤ ν then f (ν - κ j) else 0).HasFiniteSupport :=
    Function.HasFiniteSupport.ite_le_tsub (hF.subset hf) (κ j)
  have h' := finsum_congr h
  rw [finsum_sum_comm _ _ fun j _ => hfin (fun ν => F ν * x j)
      (fun ν hν => left_ne_zero_of_mul hν) j,
    finsum_sum_comm _ _ fun j _ => hfin (fun ν => y j * F ν)
      (fun ν hν => right_ne_zero_of_mul hν) j] at h'
  rw [mul_sum, sum_mul]
  refine (sum_congr rfl fun j _ => ?_).trans (h'.trans (sum_congr rfl fun j _ => ?_))
  · rw [TauCeti.finsum_ite_le_tsub (fun ν => F ν * x j), finsum_mul' _ _ hF]
  · rw [TauCeti.finsum_ite_le_tsub (fun ν => y j * F ν), mul_finsum' _ _ hF]

end Shift
