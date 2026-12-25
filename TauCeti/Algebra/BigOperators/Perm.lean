/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Products and sums over all permutations

For `f : α → M` with `α` finite, the product `∏ σ : Perm α, f (σ a)` over all permutations does
not depend on the point `a` (`Equiv.Perm.prod_apply_eq_prod_apply`), and the product of these
products over all points `a` is `(∏ a, f a) ^ |Perm α|` (`Equiv.Perm.prod_prod_apply`). The
additive versions say that the coordinates of the symmetrization `∑ σ, f ∘ σ` are all equal, with
sum `|Perm α| • ∑ a, f a`.

A product over all maps `α → α` whose factors are `1` at the maps that are not bijective is the
product over the permutations of `α` (`Fintype.prod_eq_prod_perm`).

## Main results

* `Equiv.Perm.prod_apply_eq_prod_apply`, `Equiv.Perm.sum_apply_eq_sum_apply`:
  `∏ σ, f (σ a) = ∏ σ, f (σ b)`.
* `Equiv.Perm.prod_prod_apply`, `Equiv.Perm.sum_sum_apply`:
  `∏ a, ∏ σ, f (σ a) = (∏ a, f a) ^ |Perm α|`.
* `Equiv.Perm.eq_of_forall_apply_mul_eq`, `Equiv.Perm.eq_of_forall_apply_add_eq`: if
  `f (σ a) + f a = c` and `f (τ a) + f a = d` for all `a`, then `c = d`, in a codomain with
  unique roots (`HasUniqueRoots`) or unique division (`HasUniqueDiv`).
* `Fintype.prod_eq_prod_perm`, `Fintype.sum_eq_sum_perm`: `∏ g : α → α, F g = ∏ σ : Perm α, F σ`
  if `F g = 1` for every `g` that is not bijective, and the additive version with `F g = 0`.
-/

public section

namespace Equiv.Perm

variable {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M]

omit [DecidableEq α] in
/-- Pairing each factor of square one with its image under a permutation gives total product
one. -/
@[to_additive /-- If every term added to itself is zero, the sum of the terms paired with their
images under a permutation is zero. -/]
theorem prod_mul_eq_one_of_mul_self_eq_one (e : Perm α) (f : α → M)
    (hf : ∀ i, f i * f i = 1) : ∏ i, (f i * f (e i)) = 1 := by
  rw [Finset.prod_mul_distrib, Equiv.prod_comp e f, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ hf i

/-- The product `∏ σ, f (σ a)` over all permutations `σ` does not depend on the point `a`. -/
@[to_additive /-- The sum `∑ σ, f (σ a)` over all permutations `σ` does not depend on the point
`a`. -/]
theorem prod_apply_eq_prod_apply (f : α → M) (a b : α) :
    ∏ σ : Perm α, f (σ a) = ∏ σ : Perm α, f (σ b) :=
  Fintype.prod_equiv (Equiv.mulRight (Equiv.swap a b)) _ _ fun σ ↦ by simp [mul_apply]

/-- The products `∏ σ, f (σ a)` over all permutations `σ` multiply, over all points `a`, to
`(∏ a, f a) ^ |Perm α|`. -/
@[to_additive /-- The sums `∑ σ, f (σ a)` over all permutations `σ` add up, over all points `a`,
to `|Perm α| • ∑ a, f a`. -/]
theorem prod_prod_apply (f : α → M) :
    ∏ a, ∏ σ : Perm α, f (σ a) = (∏ a, f a) ^ Fintype.card (Perm α) := by
  rw [Finset.prod_comm]
  simp [Equiv.prod_comp]

omit [Fintype α] [DecidableEq α] in
/-- If `f (σ a) * f a = c` and `f (τ a) * f a = d` for all `a`, for two permutations `σ` and `τ`
of a nonempty finite type `α`, then `c = d` in a monoid `M` with unique roots. -/
@[to_additive /-- If `f (σ a) + f a = c` and `f (τ a) + f a = d` for all `a`, for two permutations
`σ` and `τ` of a nonempty finite type `α`, then `c = d` in an additive monoid `M` with unique
division. -/]
theorem eq_of_forall_apply_mul_eq [Finite α] [Nonempty α] [HasUniqueRoots M] {f : α → M}
    {σ τ : Perm α} {c d : M} (hc : ∀ a, f (σ a) * f a = c) (hd : ∀ a, f (τ a) * f a = d) :
    c = d := by
  have := Fintype.ofFinite α
  -- Both `c ^ |α|` and `d ^ |α|` are `(∏ a, f a) ^ 2`, and `|α|`-th powers are injective.
  have key (π : Perm α) (e : M) (he : ∀ a, f (π a) * f a = e) :
      e ^ Fintype.card α = (∏ a, f a) ^ 2 := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_congr rfl fun a _ ↦ he a,
      Finset.prod_mul_distrib, Equiv.prod_comp, sq]
  exact pow_left_injective Fintype.card_ne_zero ((key σ c hc).trans (key τ d hd).symm)

end Equiv.Perm

/-- If `F g = 1` for every map `g : α → α` that is not bijective, the product of `F` over all maps
`α → α` is its product over the permutations of `α`. -/
@[to_additive /-- If `F g = 0` for every map `g : α → α` that is not bijective, the sum of `F` over
all maps `α → α` is its sum over the permutations of `α`. -/]
theorem Fintype.prod_eq_prod_perm {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M]
    (F : (α → α) → M) (hF : ∀ g, ¬Function.Bijective g → F g = 1) :
    ∏ g, F g = ∏ σ : Equiv.Perm α, F σ :=
  (Fintype.prod_of_injective (fun σ : Equiv.Perm α ↦ (σ : α → α)) Equiv.coe_fn_injective
    (fun σ ↦ F σ) F
    (fun g hg ↦ hF g fun hb ↦ hg ⟨Equiv.ofBijective g hb, Equiv.coe_ofBijective g hb⟩)
    fun _ ↦ rfl).symm
