/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.Bott.DoubleSuspension
public import TauCeti.Analysis.CStarAlgebra.MinTensor.ExternalProduct.KOne
import TauCeti.Analysis.CStarAlgebra.Cone.Orientation
import TauCeti.Analysis.CStarAlgebra.MinTensor.ExternalProduct.Bott

/-!
# Graded commutativity of the external product

The external products `K_i(A) × K_j(B) → K_{i+j}(A ⊗min B)` of operator K-theory are graded
commutative: the flip `A ⊗min B → B ⊗min A` sends `x × y` to `(-1)^(ij) y × x`. There is a sign only
when both factors have degree one, and this file proves that case,
`TauCeti.UnitizationKOne.map_comm_externalProduct`. The cases without a sign are
`TauCeti.UnitizationKZero.map_comm_externalProduct` and
`TauCeti.UnitizationKZero.map_comm_externalProductKOne`.

The product `K₁(A) × K₁(B) → K₀(A ⊗min B)` is compared with the product of `K₀(SA)` and `K₀(SB)` by
the periodicity isomorphism `Φ : K₀(D) ≃ K₀(S²D)`
(`TauCeti.UnitizationKZero.doubleSuspensionEquiv`) and the index isomorphisms
`θ : K₁(D) ≃ K₀(SD)` (`TauCeti.UnitizationKOne.suspensionEquiv`): `Φ(x × y) = θ(x) × θ(y)`, where
the inner suspension coordinate comes from `A` and the outer one from `B`. So exchanging `x` and `y`
exchanges the two suspension coordinates, which acts on `K₀(S²D)` by `-1`
(`TauCeti.CStarSuspension.unitizationKZero_map_flipStarAlgEquiv`).

Associativity of the product of three classes of degree one is proved in the same way: the two
bracketings differ by a cyclic permutation of three suspension coordinates, which is a composition
of two exchanges, so the two signs cancel.

## Main statements

* `TauCeti.UnitizationKOne.doubleSuspensionEquiv_externalProduct`: `Φ(x × y) = θ(x) × θ(y)` for
  `x ∈ K₁(A)` and `y ∈ K₁(B)`.
* `TauCeti.UnitizationKZero.doubleSuspensionEquiv_externalProduct_left`,
  `TauCeti.UnitizationKZero.doubleSuspensionEquiv_externalProduct_right`:
  `Φ(x × y) = Φ(x) × y = x × Φ(y)` for `x ∈ K₀(A)` and `y ∈ K₀(B)`.
* `TauCeti.UnitizationKOne.map_comm_externalProduct`: the flip sends `x × y` to `-(y × x)` for
  `x ∈ K₁(A)` and `y ∈ K₁(B)`.
* `TauCeti.UnitizationKOne.map_assoc_externalProductKOne_externalProduct`: associativity of the
  external product with three factors of degree one.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  Section 23.1.
-/

public section

noncomputable section

open Set
open scoped TensorProduct

namespace TauCeti

open CStarTensorProduct CStarSuspension ZeroAtInftyContinuousMap

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

namespace UnitizationKZero

/-- **Periodicity is compatible with the external product on the left**: `Φ(x × y) = Φ(x) × y` for
`x ∈ K₀(A)` and `y ∈ K₀(B)`, where `Φ : K₀(D) ≃ K₀(S²D)` and both suspension coordinates are moved
out of the left factor. -/
theorem doubleSuspensionEquiv_externalProduct_left (x : UnitizationKZero ℂ A)
    (y : UnitizationKZero ℂ B) :
    doubleSuspensionEquiv _ (externalProduct A B x y) =
      map ((CStarSuspension.map (minTensorLeftEquiv A B).toNonUnitalStarAlgHom).comp
          (minTensorLeftEquiv (CStarSuspension A) B).toNonUnitalStarAlgHom)
        (externalProduct _ B (doubleSuspensionEquiv A x) y) := by
  rw [doubleSuspensionEquiv_apply, doubleSuspensionEquiv_apply, ← map_externalProductKZero_bott,
    UnitizationKOne.suspensionEquiv_map, UnitizationKOne.suspensionEquiv_externalProductKZero,
    map_map]

/-- **Periodicity is compatible with the external product on the right**: `Φ(x × y) = x × Φ(y)` for
`x ∈ K₀(A)` and `y ∈ K₀(B)`, where `Φ : K₀(D) ≃ K₀(S²D)` and both suspension coordinates are moved
out of the right factor. -/
theorem doubleSuspensionEquiv_externalProduct_right (x : UnitizationKZero ℂ A)
    (y : UnitizationKZero ℂ B) :
    doubleSuspensionEquiv _ (externalProduct A B x y) =
      map ((CStarSuspension.map (minTensorRightEquiv A B).toNonUnitalStarAlgHom).comp
          (minTensorRightEquiv A (CStarSuspension B)).toNonUnitalStarAlgHom)
        (externalProduct A _ x (doubleSuspensionEquiv B y)) := by
  rw [doubleSuspensionEquiv_apply, doubleSuspensionEquiv_apply, ← map_externalProductKOne_bott,
    UnitizationKOne.suspensionEquiv_map, suspensionEquiv_externalProductKOne, map_map]

end UnitizationKZero

namespace UnitizationKOne

/-- **The product `K₁ × K₁ → K₀` in terms of suspensions**: `Φ(x × y) = θ(x) × θ(y)` for
`x ∈ K₁(A)` and `y ∈ K₁(B)`, where `θ : K₁(D) ≃ K₀(SD)` and `Φ : K₀(D) ≃ K₀(S²D)`. The suspension
coordinate of `SA` becomes the inner coordinate of `S²(A ⊗min B)`, and that of `SB` the outer
one. -/
theorem doubleSuspensionEquiv_externalProduct (x : Additive (UnitizationKOne ℂ A))
    (y : Additive (UnitizationKOne ℂ B)) :
    UnitizationKZero.doubleSuspensionEquiv _ (externalProduct A B x y) =
      UnitizationKZero.map
        ((CStarSuspension.map (minTensorLeftEquiv A B).toNonUnitalStarAlgHom).comp
          (minTensorRightEquiv (CStarSuspension A) B).toNonUnitalStarAlgHom)
        (UnitizationKZero.externalProduct _ _ (suspensionEquiv A x) (suspensionEquiv B y)) := by
  rw [UnitizationKZero.doubleSuspensionEquiv_apply, bott_externalProduct, suspensionEquiv_map,
    UnitizationKZero.suspensionEquiv_externalProductKOne, UnitizationKZero.map_map]

/-- **Graded commutativity of the external product in degree one.** The flip
`A ⊗min B → B ⊗min A` sends the external product `x × y` of `x ∈ K₁(A)` and `y ∈ K₁(B)` to
`-(y × x)`. -/
theorem map_comm_externalProduct (x : Additive (UnitizationKOne ℂ A))
    (y : Additive (UnitizationKOne ℂ B)) :
    UnitizationKZero.map (commHom (minCStarTensorNorm_comm (A := A) (B := B)))
        (externalProduct A B x y) = -externalProduct B A y x := by
  apply (UnitizationKZero.doubleSuspensionEquiv (MinTensorProduct B A)).injective
  rw [map_neg, UnitizationKZero.doubleSuspensionEquiv_map, doubleSuspensionEquiv_externalProduct,
    doubleSuspensionEquiv_externalProduct, ← unitizationKZero_map_flipStarAlgEquiv,
    ← UnitizationKZero.map_comm_externalProduct, UnitizationKZero.map_map,
    UnitizationKZero.map_map, UnitizationKZero.map_map]
  congr 2
  exact starAlgHom_ext fun f g ↦ by ext s t; simp

/-- Exchanging the two inner coordinates of a triple suspension acts by negation on `K₀`. -/
private theorem unitizationKZero_map_map_flipStarAlgEquiv
    (x : UnitizationKZero ℂ (CStarSuspension (CStarSuspension (CStarSuspension A)))) :
    UnitizationKZero.map (CStarSuspension.map (flipStarAlgEquiv ℂ (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1)
      A).toNonUnitalStarAlgHom) x = -x := by
  obtain ⟨y, rfl⟩ := (suspensionEquiv _).surjective x
  rw [← suspensionEquiv_map, ← map_neg, MonoidHom.toAdditive_apply_apply,
    unitizationKOne_map_flipStarAlgEquiv, ofMul_inv, ofMul_toMul]

/-- **Associativity** of the external products `K₁ × K₁ × K₁ → K₁`. -/
theorem map_assoc_externalProductKOne_externalProduct (x : Additive (UnitizationKOne ℂ A))
    (y : Additive (UnitizationKOne ℂ B)) (z : Additive (UnitizationKOne ℂ C)) :
    (map (MinTensorProduct.assoc A B C).toNonUnitalStarAlgHom).toAdditive
        (UnitizationKZero.externalProductKOne _ C (externalProduct A B x y) z) =
      externalProductKZero A _ x (externalProduct B C y z) := by
  have hl := UnitizationKZero.map_externalProduct
    ((CStarSuspension.map (minTensorLeftEquiv A B).toNonUnitalStarAlgHom).comp
      (minTensorRightEquiv (CStarSuspension A) B).toNonUnitalStarAlgHom)
    (.id ℂ (CStarSuspension C))
    (UnitizationKZero.externalProduct _ _ (suspensionEquiv A x) (suspensionEquiv B y))
    (suspensionEquiv C z)
  have hr := UnitizationKZero.map_externalProduct (.id ℂ (CStarSuspension A))
    ((CStarSuspension.map (minTensorLeftEquiv B C).toNonUnitalStarAlgHom).comp
      (minTensorRightEquiv (CStarSuspension B) C).toNonUnitalStarAlgHom)
    (suspensionEquiv A x)
    (UnitizationKZero.externalProduct _ _ (suspensionEquiv B y) (suspensionEquiv C z))
  rw [UnitizationKZero.map_id, AddMonoidHom.id_apply] at hl hr
  apply (suspensionEquiv _).injective
  apply (UnitizationKZero.doubleSuspensionEquiv _).injective
  rw [suspensionEquiv_map, UnitizationKZero.suspensionEquiv_externalProductKOne,
    suspensionEquiv_externalProductKZero, UnitizationKZero.map_map,
    UnitizationKZero.doubleSuspensionEquiv_map, UnitizationKZero.doubleSuspensionEquiv_map,
    UnitizationKZero.doubleSuspensionEquiv_externalProduct_left,
    UnitizationKZero.doubleSuspensionEquiv_externalProduct_right,
    doubleSuspensionEquiv_externalProduct, doubleSuspensionEquiv_externalProduct, ← hl, ← hr,
    ← UnitizationKZero.map_assoc_externalProduct]
  -- both sides are images of `(θ(x) × θ(y)) × θ(z)`; the two star homomorphisms differ by the
  -- exchange of the inner two suspension coordinates followed by that of the outer two
  rw [← neg_neg (UnitizationKZero.map _ _), ← unitizationKZero_map_flipStarAlgEquiv,
    ← unitizationKZero_map_map_flipStarAlgEquiv]
  simp only [UnitizationKZero.map_map]
  congr 2
  exact starAlgHom_ext_threefold minCStarTensorNorm_tmul_le fun f g h ↦ by ext r s t; simp

end UnitizationKOne

end TauCeti
