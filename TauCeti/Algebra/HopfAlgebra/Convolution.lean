/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The convolution group of points of a commutative Hopf algebra

For a commutative Hopf algebra `H` over `R` and a commutative `R`-algebra `A`, the algebra
homomorphisms `H →ₐ[R] A`, the `A`-valued points of `Spec H`, form a group under convolution
`f ∗ g = μ ∘ (f ⊗ g) ∘ Δ`: the identity is the counit and the inverse of `f` is `f ∘ S`, for the
antipode `S`. The group is commutative when `H` is cocommutative.

Mathlib's instances `AlgHom.convGroup` and its commutative companion also ask for a bialgebra
structure on the target `A`, which neither the inverse nor the group laws use. This file provides
the group for every commutative `R`-algebra `A`. Its instances have low priority, so that
Mathlib's instances are found when `A` is a bialgebra; the two agree definitionally there.

## Main results

* `AlgHom.toConv_comp_antipodeAlgHom_mul`: `(f ∘ S) ∗ f` is the identity.
* `AlgHom.convGroupOfAlgebra`, `AlgHom.convCommGroupOfAlgebra`: the convolution group.
* `AlgHom.convInv_apply`: the convolution inverse of `f` is `f ∘ S`.

## References

The proof follows that of Mathlib's `AlgHom.convGroup`, due to Yaël Dillies and Michał Mrugała,
through Mathlib's `AlgHom.comp_convMul_distrib` and `AlgHom.antipode_id_cancel`.
-/

public section

open Algebra Coalgebra Bialgebra WithConv

namespace AlgHom

variable {R H A : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] [CommSemiring A]
  [Algebra R A]

/-- **Composing with the antipode inverts a point under convolution**: `(f ∘ S) ∗ f` is the
identity `η ∘ ε` of the convolution monoid. -/
theorem toConv_comp_antipodeAlgHom_mul (f : H →ₐ[R] A) :
    toConv (f.comp (HopfAlgebra.antipodeAlgHom R H)) * toConv f = 1 := by
  have h := comp_convMul_distrib f (toConv (HopfAlgebra.antipodeAlgHom R H))
    (toConv (AlgHom.id R H))
  simp only [antipode_id_cancel, convOne_def, ofConv_toConv, comp_id] at h
  refine WithConv.ext ?_
  rw [← h]
  ext x
  simp

/-- The convolution inverse of an algebra homomorphism `f` out of a commutative Hopf algebra is
`f ∘ S`, for the antipode `S`. -/
noncomputable instance (priority := low) convInvOfAlgebra : Inv (WithConv (H →ₐ[R] A)) where
  inv f := toConv <| f.ofConv.comp (HopfAlgebra.antipodeAlgHom R H)

/-- **The convolution inverse is composition with the antipode**: `f⁻¹(x) = f(S x)`. -/
theorem convInv_apply (f : WithConv (H →ₐ[R] A)) (x : H) :
    f⁻¹ x = f (HopfAlgebra.antipode R x) :=
  (rfl)

/-- **The points of a commutative Hopf algebra with values in a commutative algebra form a group
under convolution.** -/
noncomputable instance (priority := low) convGroupOfAlgebra : Group (WithConv (H →ₐ[R] A)) where
  inv_mul_cancel f := toConv_comp_antipodeAlgHom_mul f.ofConv

/-- **For a cocommutative Hopf algebra the convolution group is commutative.** -/
noncomputable instance (priority := low) convCommGroupOfAlgebra [IsCocomm R H] :
    CommGroup (WithConv (H →ₐ[R] A)) where

end AlgHom
