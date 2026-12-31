/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Additive.Convolution
public import Mathlib.Combinatorics.Additive.Energy

/-!
# Convolution and energy under injective homomorphisms

The number `A.convolution B x` of representations of `x` as a product of an element of `A` and an
element of `B`, and the multiplicative energy `Eₘ[A, B]`, are unchanged when finite sets `A` and
`B` are carried along an injective homomorphism.

Applied to the inclusion of a subgroup, this says that these quantities do not depend on whether
they are computed in the subgroup or in the ambient group. Finitely many finite subsets of a group
lie in a countable subgroup (`Subgroup.countable_closure`), where they are measured by the
counting measure, so statements on groups with a `σ`-finite invariant measure give statements on
finite subsets of arbitrary groups. The corresponding facts for products, inverses and
cardinalities are Mathlib's `Finset.image_mul`, `Finset.image_inv` and
`Finset.card_image_of_injective`.

## Main results

* `Finset.convolution_image`: `(A.image φ).convolution (B.image φ) (φ x) = A.convolution B x`.
* `Finset.mulEnergy_image`: `Eₘ[A.image φ, B.image φ] = Eₘ[A, B]`.
-/

public section

open scoped Combinatorics.Additive

namespace Finset

variable {F G H : Type*} [DecidableEq G] [DecidableEq H] [FunLike F G H]

/-- An injective multiplicative map between groups preserves the number of representations of an
element as a product of elements of two finite sets. -/
@[to_additive (attr := simp) addConvolution_image /-- An injective additive map between groups
preserves the number of representations of an element as a sum of elements of two finite sets. -/]
theorem convolution_image [Group G] [Group H] [MulHomClass F G H] {φ : F}
    (hφ : Function.Injective φ) (A B : Finset G) (x : G) :
    (A.image φ).convolution (B.image φ) (φ x) = A.convolution B x := by
  rw [← card_mul_eq, ← card_mul_eq, ← prodMap_image_product, filter_image,
    card_image_of_injective _ (hφ.prodMap hφ)]
  simp [← map_mul, hφ.eq_iff]

/-- An injective multiplicative map preserves the multiplicative energy of two finite sets. -/
@[to_additive (attr := simp) /-- An injective additive map preserves the additive energy of two
finite sets. -/]
theorem mulEnergy_image [Mul G] [Mul H] [MulHomClass F G H] {φ : F}
    (hφ : Function.Injective φ) (A B : Finset G) :
    Eₘ[A.image φ, B.image φ] = Eₘ[A, B] := by
  rw [mulEnergy, mulEnergy, ← prodMap_image_product, ← prodMap_image_product,
    ← prodMap_image_product, filter_image,
    card_image_of_injective _ ((hφ.prodMap hφ).prodMap (hφ.prodMap hφ))]
  simp [← map_mul, hφ.eq_iff]

end Finset
