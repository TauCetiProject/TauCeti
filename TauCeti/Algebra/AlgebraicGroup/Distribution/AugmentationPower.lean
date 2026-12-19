/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.TensorProduct.Ideal
public import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution
import TauCeti.Algebra.Algebra.Operations
import TauCeti.Algebra.Bialgebra.Hom.Basic

/-!
# Powers of the augmentation ideal under comultiplication

Let `A` be a commutative bialgebra over `R`, the coordinate ring of an affine monoid scheme `G`,
and let `I` be its augmentation ideal, the ideal of functions vanishing at the identity. The
quotient `A ⧸ I ^ (n + 1)` is the algebra of jets of order `n` at the identity: the coordinate
ring of the `n`-th infinitesimal neighbourhood of the identity in `G`.

The multiplication of `G` maps the product of the `n`-th and the `m`-th infinitesimal
neighbourhoods into the `(n + m)`-th. Algebraically, `I` is a coideal,
`Δ(I) ⊆ I ⊗ A + A ⊗ I`, because it is the kernel of the counit, a surjective morphism of
bialgebras. Take a product of `n + m + 1` elements of `I ⊗ A + A ⊗ I` and expand each factor as
the sum of an element of `I ⊗ A` and an element of `A ⊗ I`: every resulting product has at least
`n + 1` factors from `I ⊗ A` or at least `m + 1` factors from `A ⊗ I`, so

  `Δ(I ^ (n + m + 1)) ⊆ I ^ (n + 1) ⊗ A + A ⊗ I ^ (m + 1)`.

This is the estimate behind the order filtration of the algebra of distributions: it makes the
convolution of a distribution of order `n` with one of order `m` a distribution of order
`n + m`.

For a commutative Hopf algebra the antipode, the inversion of the group scheme, fixes the
identity, so it maps each power of `I` into itself; this makes the antipode of the algebra of
distributions preserve the order.

## Main results

* `TauCeti.Bialgebra.map_comulAlgHom_augmentationIdeal_le`: the augmentation ideal is a coideal.
* `TauCeti.Bialgebra.map_comulAlgHom_augmentationIdeal_pow_le` and
  `TauCeti.Bialgebra.comul_mem_of_mem_augmentationIdeal_pow`: the estimate for powers.
* `TauCeti.Bialgebra.map_mkₐ_comul_eq_zero_of_mem_augmentationIdeal_pow`: the same estimate in
  quotient form: the comultiplication of an element of `I ^ (n + m + 1)` vanishes in
  `A ⧸ I ^ (n + 1) ⊗ A ⧸ I ^ (m + 1)`.
* `TauCeti.HopfAlgebra.antipode_mem_augmentationIdeal_pow`: the antipode maps each power of the
  augmentation ideal into itself.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, Part I, §7.1–7.4.
-/

public section

open TensorProduct

namespace TauCeti

namespace Bialgebra

variable (R A : Type*) [CommRing R] [CommRing A] [Bialgebra R A]

/-- The augmentation ideal `I` of a bialgebra is a coideal: its image under the comultiplication
lies in `I ⊗ A + A ⊗ I`. -/
theorem map_comulAlgHom_augmentationIdeal_le :
    (AugmentationIdeal R A).map (_root_.Bialgebra.comulAlgHom R A) ≤
      Ideal.leftTensorIdeal R A (AugmentationIdeal R A) ⊔
        Ideal.rightTensorIdeal R A (AugmentationIdeal R A) :=
  Ideal.map_le_iff_le_comap.2 fun _ hx ↦
    BialgHom.comul_mem_leftTensorIdeal_sup_rightTensorIdeal_of_surjective
      (_root_.Bialgebra.counitBialgHom R A) _root_.Bialgebra.counit_surjective hx

/-- The comultiplication maps `I ^ (n + m + 1)` into `I ^ (n + 1) ⊗ A + A ⊗ I ^ (m + 1)`, where
`I` is the augmentation ideal. -/
theorem map_comulAlgHom_augmentationIdeal_pow_le (n m : ℕ) :
    (AugmentationIdeal R A ^ (n + m + 1)).map (_root_.Bialgebra.comulAlgHom R A) ≤
      Ideal.leftTensorIdeal R A (AugmentationIdeal R A ^ (n + 1)) ⊔
        Ideal.rightTensorIdeal R A (AugmentationIdeal R A ^ (m + 1)) := by
  rw [Ideal.map_pow, Ideal.leftTensorIdeal_pow, Ideal.rightTensorIdeal_pow]
  exact (Ideal.pow_right_mono (map_comulAlgHom_augmentationIdeal_le R A) _).trans <|
    (Submodule.sup_pow_add_add_one_le _ _ n m).trans
      (sup_le_sup Ideal.mul_le_left Ideal.mul_le_left)

variable {R A}

/-- The comultiplication of an element of `I ^ (n + m + 1)` lies in
`I ^ (n + 1) ⊗ A + A ⊗ I ^ (m + 1)`, where `I` is the augmentation ideal. -/
theorem comul_mem_of_mem_augmentationIdeal_pow {n m : ℕ} {x : A}
    (hx : x ∈ AugmentationIdeal R A ^ (n + m + 1)) :
    Coalgebra.comul (R := R) x ∈
      Ideal.leftTensorIdeal R A (AugmentationIdeal R A ^ (n + 1)) ⊔
        Ideal.rightTensorIdeal R A (AugmentationIdeal R A ^ (m + 1)) := by
  rw [← _root_.Bialgebra.comulAlgHom_apply]
  exact map_comulAlgHom_augmentationIdeal_pow_le R A n m (Ideal.mem_map_of_mem _ hx)

/-- The comultiplication of an element of `I ^ (n + m + 1)` vanishes in the tensor product of
the jet algebras `A ⧸ I ^ (n + 1)` and `A ⧸ I ^ (m + 1)`, where `I` is the augmentation ideal. So
the comultiplication descends to a map from the jets of order `n + m` to the tensor product of
the jets of orders `n` and `m`. -/
theorem map_mkₐ_comul_eq_zero_of_mem_augmentationIdeal_pow {n m : ℕ} {x : A}
    (hx : x ∈ AugmentationIdeal R A ^ (n + m + 1)) :
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (AugmentationIdeal R A ^ (n + 1)))
      (Ideal.Quotient.mkₐ R (AugmentationIdeal R A ^ (m + 1))) (Coalgebra.comul (R := R) x) =
        0 := by
  have h := comul_mem_of_mem_augmentationIdeal_pow hx
  rw [← Ideal.ker_tensorProduct_map_quotient_quotient] at h
  exact RingHom.mem_ker.1 h

end Bialgebra

namespace HopfAlgebra

open TauCeti.Bialgebra

variable {R A : Type*} [CommRing R] [CommRing A] [_root_.HopfAlgebra R A]

/-- The antipode of a commutative Hopf algebra maps each power of the augmentation ideal into
itself: inversion fixes the identity of the group scheme, hence each of its infinitesimal
neighbourhoods. -/
theorem antipode_mem_augmentationIdeal_pow {n : ℕ} {x : A}
    (hx : x ∈ AugmentationIdeal R A ^ n) :
    HopfAlgebraStruct.antipode R x ∈ AugmentationIdeal R A ^ n := by
  have h : AugmentationIdeal R A ≤
      (AugmentationIdeal R A).comap (_root_.HopfAlgebra.antipodeAlgHom R A) := fun y hy ↦ by
    simpa [RingHom.mem_ker] using hy
  exact Ideal.le_comap_pow _ n (Ideal.pow_right_mono h n hx)

end HopfAlgebra

end TauCeti
