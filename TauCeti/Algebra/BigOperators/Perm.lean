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
# Products and sums over all permutations evaluated at a point

For `f : α → M` with `α` finite, the product `∏ σ : Perm α, f (σ a)` over all permutations does
not depend on the point `a` (`Equiv.Perm.prod_apply_eq_prod_apply`), and the product of these
products over all points `a` is `(∏ a, f a) ^ |Perm α|` (`Equiv.Perm.prod_prod_apply`). The
additive versions say that the coordinates of the symmetrization `∑ σ, f ∘ σ` are all equal, with
sum `|Perm α| • ∑ a, f a`.

## Main results

* `Equiv.Perm.prod_apply_eq_prod_apply`, `Equiv.Perm.sum_apply_eq_sum_apply`:
  `∏ σ, f (σ a) = ∏ σ, f (σ b)`.
* `Equiv.Perm.prod_prod_apply`, `Equiv.Perm.sum_sum_apply`:
  `∏ a, ∏ σ, f (σ a) = (∏ a, f a) ^ |Perm α|`.
* `Equiv.Perm.eq_of_forall_apply_mul_eq`, `Equiv.Perm.eq_of_forall_apply_add_eq`: if
  `f (σ a) + f a = c` and `f (τ a) + f a = d` for all `a`, then `c = d`, in a codomain with
  unique roots (`HasUniqueRoots`) or unique division (`HasUniqueDiv`).
* `Equiv.Perm.prod_filter_surjective_eq_prod_perm`,
  `Equiv.Perm.sum_filter_surjective_eq_sum_perm`: a product or sum over the surjective self-maps of
  `α` is the product or sum over its permutations.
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

/-- A product over the surjective self-maps of a finite type is the product over its
permutations. -/
@[to_additive /-- A sum over the surjective self-maps of a finite type is the sum over its
permutations. -/]
theorem prod_filter_surjective_eq_prod_perm (g : (α → α) → M) :
    ∏ w with Function.Surjective w, g w = ∏ σ : Perm α, g σ := by
  have himage : Finset.univ.image (fun σ : Perm α ↦ (σ : α → α)) =
      Finset.univ.filter Function.Surjective := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ σ.surjective, fun hw ↦ ?_⟩
    exact ⟨Equiv.ofBijective w ⟨Finite.injective_iff_surjective.2 hw, hw⟩, rfl⟩
  rw [← himage, Finset.prod_image fun σ _ τ _ h ↦ Equiv.coe_fn_injective h]

end Equiv.Perm
