/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Support.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import TauCeti.Data.Fintype.Fiber.Basic

/-!
# Products and sums over all permutations

For `f : α → M` with `α` finite, the product `∏ σ : Perm α, f (σ a)` over all permutations does
not depend on the point `a` (`Equiv.Perm.prod_apply_eq_prod_apply`), and the product of these
products over all points `a` is `(∏ a, f a) ^ |Perm α|` (`Equiv.Perm.prod_prod_apply`). The
additive versions say that the coordinates of the symmetrization `∑ σ, f ∘ σ` are all equal, with
sum `|Perm α| • ∑ a, f a`. Finally, weighting each permutation by `x` to the number of points it
moves, the total weight is at most `(1 + n x) ^ n` for `n = |α|` and `x ≥ 0`
(`Equiv.Perm.sum_pow_card_supportFinset_le`).

A product over all maps `α → α` whose factors are `1` at the maps that are not bijective is the
product over the permutations of `α` (`Fintype.prod_eq_prod_perm`).

Over a cancellative torsion-free commutative monoid, a vector with values in a fixed pair `{c, d}`
is determined up to a permutation of its coordinates by the product of the coordinates
(`TauCeti.exists_perm_eq_comp_of_prod_eq`).

## Main results

* `Equiv.Perm.prod_apply_eq_prod_apply`, `Equiv.Perm.sum_apply_eq_sum_apply`:
  `∏ σ, f (σ a) = ∏ σ, f (σ b)`.
* `Equiv.Perm.prod_prod_apply`, `Equiv.Perm.sum_sum_apply`:
  `∏ a, ∏ σ, f (σ a) = (∏ a, f a) ^ |Perm α|`.
* `Equiv.Perm.eq_of_forall_apply_mul_eq`, `Equiv.Perm.eq_of_forall_apply_add_eq`: if
  `f (σ a) + f a = c` and `f (τ a) + f a = d` for all `a`, then `c = d`, in a codomain with
  unique roots (`HasUniqueRoots`) or unique division (`HasUniqueDiv`).
* `Equiv.Perm.sum_pow_card_supportFinset_le`: `∑ σ, x ^ σ.supportFinset.card ≤ (1 + n x) ^ n`
  for `0 ≤ x`, where `n = |α|`.
* `Fintype.prod_eq_prod_perm`, `Fintype.sum_eq_sum_perm`: `∏ g : α → α, F g = ∏ σ : Perm α, F σ`
  if `F g = 1` for every `g` that is not bijective, and the additive version with `F g = 0`.
* `TauCeti.exists_perm_eq_comp_of_prod_eq`, `TauCeti.exists_perm_eq_comp_of_sum_eq`: over a
  cancellative torsion-free commutative monoid, two vectors with values in the same pair `{c, d}`
  and with the same product (or sum) are permutations of each other.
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

omit [CommMonoid M] in
/-- Weighting each permutation of `α` by `x ≥ 0` to the number of points it moves, the total
weight is at most `(1 + n x) ^ n`, where `n = |α|`. -/
theorem sum_pow_card_supportFinset_le {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {x : R} (hx : 0 ≤ x) :
    ∑ σ : Perm α, x ^ σ.supportFinset.card ≤ (1 + Fintype.card α * x) ^ Fintype.card α := by
  have hw (i j : α) : 0 ≤ (if j = i then 1 else x : R) := by split_ifs <;> simp [hx]
  have hσ (σ : Perm α) : x ^ σ.supportFinset.card = ∏ i, (if σ i = i then 1 else x) := by
    rw [Perm.supportFinset, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  -- Each permutation is a function `α → α`, and the sum of the weights
  -- `∏ i, (if f i = i then 1 else x)` over all functions `f` is a product of sums.
  calc ∑ σ : Perm α, x ^ σ.supportFinset.card
      ≤ ∑ f : α → α, ∏ i, (if f i = i then 1 else x) :=
        Finset.sum_le_sum_of_injOn (⇑) DFunLike.coe_injective.injOn (Finset.subset_univ _)
          (fun σ _ ↦ (hσ σ).le) fun f _ _ ↦ Finset.prod_nonneg fun i _ ↦ hw i (f i)
    _ = ∏ i : α, ∑ j : α, (if j = i then 1 else x) :=
        (Fintype.prod_sum fun i j ↦ if j = i then (1 : R) else x).symm
    _ ≤ ∏ _i : α, (1 + Fintype.card α * x) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hw i j) fun i _ ↦ ?_
        calc ∑ j : α, (if j = i then 1 else x)
            ≤ ∑ j : α, ((if j = i then 1 else 0) + x) :=
              Finset.sum_le_sum fun j _ ↦ by
                split_ifs
                exacts [le_add_of_nonneg_right hx, (zero_add x).ge]
          _ = 1 + Fintype.card α * x := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
                Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (1 + Fintype.card α * x) ^ Fintype.card α := by rw [Finset.prod_const, Finset.card_univ]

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

namespace TauCeti

open Finset

/-- **Two-valued vectors with the same product are permutations of each other**: if `x` and `y` both
take values in the same pair `{c, d}` of elements of a cancellative torsion-free commutative monoid
and have the same product, then `x` is a permutation of `y`. -/
@[to_additive /-- **Two-valued vectors with the same sum are permutations of each other**: if `x`
and `y` both take values in the same pair `{c, d}` of elements of a cancellative torsion-free
commutative monoid and have the same sum, then `x` is a permutation of `y`. -/]
theorem exists_perm_eq_comp_of_prod_eq {ι M : Type*} [Fintype ι] [CommMonoid M] [IsCancelMul M]
    [IsMulTorsionFree M] {x y : ι → M} {c d : M} (hx : ∀ i, x i = c ∨ x i = d)
    (hy : ∀ i, y i = c ∨ y i = d) (h : ∏ i, x i = ∏ i, y i) :
    ∃ τ : Equiv.Perm ι, x = y ∘ τ := by
  classical
  rcases eq_or_ne c d with rfl | hcd
  · exact ⟨1, funext fun i ↦ ((hx i).elim id id).trans ((hy i).elim id id).symm⟩
  have hT {z : ι → M} (hz : ∀ i, z i = c ∨ z i = d) (i : ι) : z i ∈ ({c, d} : Finset M) := by
    simpa using hz i
  have hprod {z : ι → M} (hz : ∀ i, z i = c ∨ z i = d) :
      ∏ i, z i = c ^ Function.occCount z c * d ^ Function.occCount z d :=
    (Function.prod_occCount_pow z (hT hz) fun m ↦ m).symm.trans (prod_pair hcd)
  -- `c ^ a * d ^ b = c ^ a' * d ^ b'` with `a + b = a' + b'` and `a ≤ a'` gives `a = a'`.
  have hle {a b a' b' : ℕ} (hab : a + b = a' + b') (h : c ^ a * d ^ b = c ^ a' * d ^ b') :
      a' ≤ a := by
    by_contra! hlt
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    obtain rfl : b = m + 1 + b' := by lia
    rw [add_assoc a, pow_add d, pow_add c, mul_assoc, mul_left_cancel_iff,
      mul_right_cancel_iff] at h
    exact hcd ((Commute.all d c).eq_of_pow_eq_pow m.succ_ne_zero h).symm
  -- So `x` and `y` take the value `c` equally often, and hence also the value `d`.
  have hcard := (Function.sum_occCount_eq_card x (hT hx)).trans
    (Function.sum_occCount_eq_card y (hT hy)).symm
  rw [sum_pair hcd, sum_pair hcd] at hcard
  rw [hprod hx, hprod hy] at h
  have hc := (hle hcard.symm h.symm).antisymm (hle hcard h)
  obtain ⟨τ, hτ⟩ := Function.exists_perm_of_occCount_eq (u := x) (v := y) fun a ↦ by
    by_cases ha : a ∈ ({c, d} : Finset M)
    · rcases mem_insert.1 ha with rfl | ha
      · exact hc
      · rw [mem_singleton.1 ha]
        lia
    · rw [Function.occCount_of_notMem_range _ _ fun ⟨i, hi⟩ ↦ ha (hi ▸ hT hx i),
        Function.occCount_of_notMem_range _ _ fun ⟨i, hi⟩ ↦ ha (hi ▸ hT hy i)]
  exact ⟨τ, hτ.symm⟩

end TauCeti
