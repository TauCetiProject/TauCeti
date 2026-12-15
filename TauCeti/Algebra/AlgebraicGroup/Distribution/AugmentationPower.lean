/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.TensorProduct.Ideal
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
`Δ(I) ⊆ I ⊗ A + A ⊗ I`, because the counit is a morphism of bialgebras; a product of
`n + m + 1` elements of `I ⊗ A + A ⊗ I` has at least `n + 1` factors from `I ⊗ A` or at least
`m + 1` factors from `A ⊗ I`, so

  `Δ(I ^ (n + m + 1)) ⊆ I ^ (n + 1) ⊗ A + A ⊗ I ^ (m + 1)`.

This is the estimate behind the order filtration of the algebra of distributions: it makes the
convolution of a distribution of order `n` with one of order `m` a distribution of order
`n + m`.

## Main results

* `TauCeti.Bialgebra.map_comulAlgHom_augmentationIdeal_le`: the augmentation ideal is a coideal.
* `TauCeti.Bialgebra.map_comulAlgHom_augmentationIdeal_pow_le` and
  `TauCeti.Bialgebra.comul_mem_of_mem_augmentationIdeal_pow`: the estimate for powers.
* `TauCeti.Bialgebra.map_mkₐ_comul_eq_zero_of_mem_augmentationIdeal_pow`: the same estimate in
  quotient form: the comultiplication of an element of `I ^ (n + m + 1)` vanishes in
  `A ⧸ I ^ (n + 1) ⊗ A ⧸ I ^ (m + 1)`.
* `BialgHom.map_augmentationIdeal_le` and `BialgHom.apply_mem_augmentationIdeal_pow`: a
  morphism of bialgebras maps the powers of the augmentation ideal into each other.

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
        Ideal.rightTensorIdeal R A (AugmentationIdeal R A) := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap,
    ← AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal
      (_root_.Bialgebra.counitAlgHom R A) (_root_.Bialgebra.counitAlgHom R A)
      _root_.Bialgebra.counit_surjective _root_.Bialgebra.counit_surjective]
  exact (_root_.Bialgebra.counitBialgHom R A).comul_mem_ker_tensorProduct_map hx

/-- The comultiplication maps `I ^ (n + m + 1)` into `I ^ (n + 1) ⊗ A + A ⊗ I ^ (m + 1)`, where
`I` is the augmentation ideal. -/
theorem map_comulAlgHom_augmentationIdeal_pow_le (n m : ℕ) :
    (AugmentationIdeal R A ^ (n + m + 1)).map (_root_.Bialgebra.comulAlgHom R A) ≤
      Ideal.leftTensorIdeal R A (AugmentationIdeal R A ^ (n + 1)) ⊔
        Ideal.rightTensorIdeal R A (AugmentationIdeal R A ^ (m + 1)) := by
  rw [Ideal.map_pow, Ideal.leftTensorIdeal_def, Ideal.rightTensorIdeal_def, Ideal.map_pow,
    Ideal.map_pow, ← Ideal.leftTensorIdeal_def, ← Ideal.rightTensorIdeal_def]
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

end TauCeti

namespace BialgHom

open TauCeti.Bialgebra

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Bialgebra R A] [Bialgebra R B]

/-- A morphism of bialgebras maps the augmentation ideal into the augmentation ideal. -/
theorem map_augmentationIdeal_le (f : A →ₐc[R] B) :
    (AugmentationIdeal R A).map f ≤ AugmentationIdeal R B :=
  Ideal.map_le_iff_le_comap.2 f.comap_augmentationIdeal.ge

/-- A morphism of bialgebras maps each power of the augmentation ideal into the same power of
the augmentation ideal. -/
theorem apply_mem_augmentationIdeal_pow (f : A →ₐc[R] B) {n : ℕ} {x : A}
    (hx : x ∈ AugmentationIdeal R A ^ n) : f x ∈ AugmentationIdeal R B ^ n := by
  rw [← f.comap_augmentationIdeal] at hx
  exact Ideal.le_comap_pow _ n hx

end BialgHom
