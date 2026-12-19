/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.TensorProduct.Ideal
import TauCeti.Algebra.Algebra.Operations
import TauCeti.Algebra.AlgebraicGroup.Tangent.Convolution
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

The multiplication of `G` is commutative to first order at the identity: the comultiplication
`Δ` and the opposite comultiplication `Δᵒᵖ` have the same first-order displacement, so
`Δ a - Δᵒᵖ a` lies in the square of the augmentation ideal `K = I ⊗ A + A ⊗ I` of `A ⊗ A`. The
difference `D = Δ - Δᵒᵖ` satisfies `D (a * y) = D a * Δ y + Δᵒᵖ a * D y`, so by induction

  `D (I ^ k) ⊆ K ^ (k + 1)`:

the two comultiplications agree one order beyond the order of vanishing at the identity. This
makes the commutator of a distribution of order `n` with one of order `m` a distribution of
order `n + m - 1`.

## Main results

* `TauCeti.Bialgebra.map_comulAlgHom_augmentationIdeal_le`: the augmentation ideal is a coideal.
* `TauCeti.Bialgebra.map_comulAlgHom_augmentationIdeal_pow_le` and
  `TauCeti.Bialgebra.comul_mem_of_mem_augmentationIdeal_pow`: the estimate for powers.
* `TauCeti.Bialgebra.map_mkₐ_comul_eq_zero_of_mem_augmentationIdeal_pow`: the same estimate in
  quotient form: the comultiplication of an element of `I ^ (n + m + 1)` vanishes in
  `A ⧸ I ^ (n + 1) ⊗ A ⧸ I ^ (m + 1)`.
* `TauCeti.Bialgebra.augmentationIdeal_tensorProduct` and
  `TauCeti.Bialgebra.augmentationIdeal_tensorProduct_pow_le`: the augmentation ideal of a tensor
  product of bialgebras and the estimate for its powers;
  `TauCeti.Bialgebra.map_comulAlgHom_augmentationIdeal_le_augmentationIdeal`: the
  comultiplication maps `I` into `K`.
* `TauCeti.Bialgebra.comul_mem_augmentationIdeal_pow`: the comultiplication maps `I ^ k` into
  `K ^ k`.
* `TauCeti.Bialgebra.comul_sub_comm_comul_mem_augmentationIdeal_pow`: the comultiplication and its
  opposite differ on `I ^ k` by elements of `K ^ (k + 1)`, with the quotient form
  `TauCeti.Bialgebra.map_mkₐ_comm_comul_eq_of_mem_augmentationIdeal_pow`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, Part I, §7.1–7.4, §7.7.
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

section TensorProduct

variable (B : Type*) [CommRing B] [Bialgebra R B]

/-- The augmentation ideal of a tensor product of bialgebras, the ideal of functions on the
product of two monoid schemes vanishing at the identity, is `I ⊗ B + A ⊗ J`, where `I` and `J` are
the augmentation ideals of the factors. -/
theorem augmentationIdeal_tensorProduct :
    AugmentationIdeal R (A ⊗[R] B) =
      Ideal.leftTensorIdeal R B (AugmentationIdeal R A) ⊔
        Ideal.rightTensorIdeal R A (AugmentationIdeal R B) := by
  rw [← AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal
    (_root_.Bialgebra.counitAlgHom R A) (_root_.Bialgebra.counitAlgHom R B)
    _root_.Bialgebra.counit_surjective _root_.Bialgebra.counit_surjective]
  ext x
  simp [RingHom.mem_ker, _root_.Bialgebra.TensorProduct.counitAlgHom_def]

/-- A product of `n + m + 1` functions on the product of two monoid schemes vanishing at the
identity lies in `I ^ (n + 1) ⊗ B + A ⊗ J ^ (m + 1)`, where `I` and `J` are the augmentation
ideals of the factors. -/
theorem augmentationIdeal_tensorProduct_pow_le (n m : ℕ) :
    AugmentationIdeal R (A ⊗[R] B) ^ (n + m + 1) ≤
      Ideal.leftTensorIdeal R B (AugmentationIdeal R A ^ (n + 1)) ⊔
        Ideal.rightTensorIdeal R A (AugmentationIdeal R B ^ (m + 1)) := by
  rw [augmentationIdeal_tensorProduct, Ideal.leftTensorIdeal_pow, Ideal.rightTensorIdeal_pow]
  exact (Submodule.sup_pow_add_add_one_le _ _ n m).trans
    (sup_le_sup Ideal.mul_le_left Ideal.mul_le_left)

end TensorProduct

/-- The comultiplication maps the augmentation ideal of `A` into the augmentation ideal of
`A ⊗ A`: the multiplication of a monoid scheme takes the identity of the product to the
identity. -/
theorem map_comulAlgHom_augmentationIdeal_le_augmentationIdeal :
    (AugmentationIdeal R A).map (_root_.Bialgebra.comulAlgHom R A) ≤
      AugmentationIdeal R (A ⊗[R] A) :=
  (map_comulAlgHom_augmentationIdeal_le R A).trans_eq (augmentationIdeal_tensorProduct R A A).symm

/-- The comultiplication maps `I ^ (n + m + 1)` into `I ^ (n + 1) ⊗ A + A ⊗ I ^ (m + 1)`, where
`I` is the augmentation ideal. -/
theorem map_comulAlgHom_augmentationIdeal_pow_le (n m : ℕ) :
    (AugmentationIdeal R A ^ (n + m + 1)).map (_root_.Bialgebra.comulAlgHom R A) ≤
      Ideal.leftTensorIdeal R A (AugmentationIdeal R A ^ (n + 1)) ⊔
        Ideal.rightTensorIdeal R A (AugmentationIdeal R A ^ (m + 1)) := by
  rw [Ideal.map_pow]
  exact (Ideal.pow_right_mono (map_comulAlgHom_augmentationIdeal_le_augmentationIdeal R A) _).trans
    (augmentationIdeal_tensorProduct_pow_le R A A n m)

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

/-! ### The comultiplication and its opposite -/

/-- The comultiplication maps the `k`-th power of the augmentation ideal of `A` into the `k`-th
power of the augmentation ideal of `A ⊗ A`. -/
theorem comul_mem_augmentationIdeal_pow {k : ℕ} {x : A} (hx : x ∈ AugmentationIdeal R A ^ k) :
    Coalgebra.comul (R := R) x ∈ AugmentationIdeal R (A ⊗[R] A) ^ k := by
  have hx' : _root_.Bialgebra.comulAlgHom R A x ∈
      (AugmentationIdeal R A ^ k).map (_root_.Bialgebra.comulAlgHom R A) :=
    Ideal.mem_map_of_mem _ hx
  rw [Ideal.map_pow] at hx'
  exact Ideal.pow_right_mono (map_comulAlgHom_augmentationIdeal_le_augmentationIdeal R A) k hx'

/-- The comultiplication of a function and its opposite differ by an element of the square of
the augmentation ideal of `A ⊗ A`: to first order at the identity, the multiplication of a
monoid scheme is commutative. -/
theorem comul_sub_comm_comul_mem_augmentationIdeal_sq (a : A) :
    Coalgebra.comul (R := R) a - TensorProduct.comm R A A (Coalgebra.comul (R := R) a) ∈
      AugmentationIdeal R (A ⊗[R] A) ^ 2 := by
  have hmem : Coalgebra.comul (R := R) a - TensorProduct.comm R A A (Coalgebra.comul (R := R) a) ∈
      AugmentationIdeal R (A ⊗[R] A) := by
    have hc (z : A ⊗[R] A) : Coalgebra.counit (R := R) (TensorProduct.comm R A A z) =
        Coalgebra.counit (R := R) z :=
      CoalgHomClass.counit_comp_apply (_root_.Bialgebra.TensorProduct.comm R A A) z
    simp [RingHom.mem_ker, hc]
  rw [← Ideal.toCotangent_eq_zero _ ⟨_, hmem⟩, ← cotangentMap_augmentation, map_sub,
    cotangentMap_comm_comul, sub_self]

/-- The comultiplication of an element of the `k`-th power of the augmentation ideal and its
opposite differ by an element of the `(k + 1)`-st power of the augmentation ideal of `A ⊗ A`:
the multiplication of a monoid scheme is commutative one order beyond the order of vanishing at
the identity. -/
theorem comul_sub_comm_comul_mem_augmentationIdeal_pow {k : ℕ} {x : A}
    (hx : x ∈ AugmentationIdeal R A ^ k) :
    Coalgebra.comul (R := R) x - TensorProduct.comm R A A (Coalgebra.comul (R := R) x) ∈
      AugmentationIdeal R (A ⊗[R] A) ^ (k + 1) := by
  induction k generalizing x with
  | zero =>
    exact Ideal.pow_le_pow_right (by norm_num) (comul_sub_comm_comul_mem_augmentationIdeal_sq x)
  | succ k ih =>
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx (fun a ha y hy ↦ ?_) fun u v hu hv ↦ ?_
    · -- `D (a * y) = D a * Δ y + Δᵒᵖ a * D y` for the opposite comultiplication `Δᵒᵖ` and
      -- `D = Δ - Δᵒᵖ`
      have hmul : Coalgebra.comul (R := R) (a * y) -
          TensorProduct.comm R A A (Coalgebra.comul (R := R) (a * y)) =
          (Coalgebra.comul (R := R) a - TensorProduct.comm R A A (Coalgebra.comul (R := R) a)) *
              Coalgebra.comul (R := R) y +
            TensorProduct.comm R A A (Coalgebra.comul (R := R) a) *
              (Coalgebra.comul (R := R) y -
                TensorProduct.comm R A A (Coalgebra.comul (R := R) y)) := by
        rw [_root_.Bialgebra.comul_mul, ← Algebra.TensorProduct.comm_toLinearEquiv]
        simp only [AlgEquiv.toLinearEquiv_apply, map_mul]
        ring
      -- `Δᵒᵖ a = Δ a - D a` lies in the augmentation ideal of `A ⊗ A`
      have hop : TensorProduct.comm R A A (Coalgebra.comul (R := R) a) ∈
          AugmentationIdeal R (A ⊗[R] A) := by
        have h := sub_mem (comul_mem_augmentationIdeal_pow (k := 1) (by rwa [pow_one]))
          (Ideal.pow_le_pow_right one_le_two (comul_sub_comm_comul_mem_augmentationIdeal_sq a))
        rwa [sub_sub_cancel, pow_one] at h
      rw [hmul]
      refine add_mem ?_ ?_
      · rw [Nat.add_assoc, Nat.add_comm k, pow_add]
        exact Ideal.mul_mem_mul (comul_sub_comm_comul_mem_augmentationIdeal_sq a)
          (comul_mem_augmentationIdeal_pow hy)
      · rw [pow_succ']
        exact Ideal.mul_mem_mul hop (ih hy)
    · rw [map_add, map_add, add_sub_add_comm]
      exact add_mem hu hv

/-- The comultiplication of an element of `I ^ (n + m)` and its opposite have the same image in
the tensor product of the jet algebras `A ⧸ I ^ (n + 1)` and `A ⧸ I ^ (m + 1)`, where `I` is the
augmentation ideal. -/
theorem map_mkₐ_comm_comul_eq_of_mem_augmentationIdeal_pow {n m : ℕ} {x : A}
    (hx : x ∈ AugmentationIdeal R A ^ (n + m)) :
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (AugmentationIdeal R A ^ (n + 1)))
        (Ideal.Quotient.mkₐ R (AugmentationIdeal R A ^ (m + 1)))
        (TensorProduct.comm R A A (Coalgebra.comul (R := R) x)) =
      Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (AugmentationIdeal R A ^ (n + 1)))
        (Ideal.Quotient.mkₐ R (AugmentationIdeal R A ^ (m + 1))) (Coalgebra.comul (R := R) x) := by
  have h := augmentationIdeal_tensorProduct_pow_le R A A n m
    (comul_sub_comm_comul_mem_augmentationIdeal_pow hx)
  rw [← Ideal.ker_tensorProduct_map_quotient_quotient, RingHom.mem_ker, RingHom.coe_coe, map_sub,
    sub_eq_zero] at h
  exact h.symm

end Bialgebra

end TauCeti
