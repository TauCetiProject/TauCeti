/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.GroupWithZero.Smash
public import TauCeti.Algebra.MonoidAlgebra.Pointed.Basic

/-!
# Tensor products of pointed monoid algebras

The pointed monoid algebra `k(P)` of a monoid with zero `P` commutes with extension of the
coefficient ring, `l ⊗[k] k(P) ≃ l(P)`, and turns smash products of monoids with zero into tensor
products of algebras, `k(P) ⊗[k] k(Q) ≃ k(P ∧ Q)`. For example the coordinate ring of the product
of two affine monomial schemes is again a pointed monoid algebra.

## Main definitions

* `TauCeti.PointedMonoidAlgebra.scalarTensorEquiv`: the isomorphism `l ⊗[k] k(P) ≃ l(P)`.
* `TauCeti.PointedMonoidAlgebra.tensorEquiv`: the isomorphism `k(P) ⊗[k] k(Q) ≃ k(P ∧ Q)`.

## Main results

* `TauCeti.PointedMonoidAlgebra.scalarTensorEquiv_map` and
  `TauCeti.PointedMonoidAlgebra.tensorEquiv_map`: these isomorphisms are natural in the monoids.

## References

* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §3.
-/

public section

noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct

namespace TauCeti

namespace PointedMonoidAlgebra

variable (k : Type*) [CommRing k]

/-! The instances on `k(P)` are compatible in importing modules: for commutative `P` the commutative
ring structure extends the ring structure, and the actions of `ℕ` and `ℤ` coming from the ring
structure are those coming from the coefficients. -/

example (P : Type*) [CommMonoidWithZero P] : (instCommRing k).toRing = instRing k P := by
  with_implicit rfl

example (P : Type*) [MonoidWithZero P] :
    (AddCommMonoid.toNatModule : Module ℕ (PointedMonoidAlgebra k P)) =
      (instAlgebra k P).toModule := by
  with_implicit rfl

example (P : Type*) [MonoidWithZero P] :
    AddCommGroup.toIntModule (PointedMonoidAlgebra ℤ P) = (instAlgebra ℤ P).toModule := by
  with_implicit rfl

section ScalarTensor

variable (l P : Type*) [CommRing l] [Algebra k l] [MonoidWithZero P]

/-- The algebra homomorphism `l ⊗[k] k(P) → l(P)` underlying `scalarTensorEquiv`. -/
private def scalarTensorHom : l ⊗[k] PointedMonoidAlgebra k P →ₐ[l] PointedMonoidAlgebra l P :=
  Algebra.TensorProduct.lift (Algebra.ofId l _) (lift k P _ (of l P))
    fun r _ ↦ by
      rw [Algebra.ofId_apply]
      exact Algebra.commute_algebraMap_left r _

private theorem scalarTensorHom_tmul (r : l) (a : PointedMonoidAlgebra k P) :
    scalarTensorHom k l P (r ⊗ₜ a) = r • lift k P _ (of l P) a := by
  rw [scalarTensorHom, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Algebra.smul_def]

/-- Extending the coefficients of the pointed monoid algebra of `P` from `k` to `l` gives the
pointed monoid algebra over `l`. -/
def scalarTensorEquiv : l ⊗[k] PointedMonoidAlgebra k P ≃ₐ[l] PointedMonoidAlgebra l P :=
  .ofAlgHom (scalarTensorHom k l P)
    (lift l P _ (((includeRight : PointedMonoidAlgebra k P →ₐ[k] l ⊗[k] PointedMonoidAlgebra k P) :
      PointedMonoidAlgebra k P →*₀ l ⊗[k] PointedMonoidAlgebra k P).comp (of k P)))
    (algHom_ext fun x ↦ by simp [scalarTensorHom_tmul])
    (Algebra.TensorProduct.ext (by ext) (algHom_ext fun x ↦ by simp [scalarTensorHom_tmul]))

variable {l P}

/-- The base change isomorphism applies the structure map `k → l` to coefficients and multiplies
by the scalar. -/
@[simp]
theorem scalarTensorEquiv_tmul (r : l) (a : PointedMonoidAlgebra k P) :
    scalarTensorEquiv k l P (r ⊗ₜ a) = r • mapRingHom P (algebraMap k l) a := by
  have h : ((lift k P _ (of l P) : _ →ₐ[k] PointedMonoidAlgebra l P) : _ →+* _) =
      mapRingHom P (algebraMap k l) :=
    ringHom_ext (fun r ↦ by simp [← IsScalarTower.algebraMap_apply]) (by simp)
  rw [scalarTensorEquiv, AlgEquiv.ofAlgHom_apply, scalarTensorHom_tmul, ← h, RingHom.coe_coe]

@[simp]
theorem scalarTensorEquiv_symm_of (x : P) :
    (scalarTensorEquiv k l P).symm (of l P x) = 1 ⊗ₜ of k P x := by
  rw [AlgEquiv.symm_apply_eq]
  simp

/-- Base change of pointed monoid algebras is natural in the monoid with zero. -/
theorem scalarTensorEquiv_map {Q : Type*} [MonoidWithZero Q] (f : P →*₀ Q)
    (a : l ⊗[k] PointedMonoidAlgebra k P) :
    scalarTensorEquiv k l Q (Algebra.TensorProduct.map (.id l l) (map k f) a) =
      map l f (scalarTensorEquiv k l P a) := by
  induction a with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul r a => simp [mapRingHom_map]

end ScalarTensor

section Smash

variable (P Q : Type*) [MonoidWithZero P] [MonoidWithZero Q]

/-- The algebra homomorphism `k(P) ⊗[k] k(Q) → k(P ∧ Q)` underlying `tensorEquiv`. -/
private def tensorHom : PointedMonoidAlgebra k P ⊗[k] PointedMonoidAlgebra k Q →ₐ[k]
    PointedMonoidAlgebra k (SmashProduct P Q) :=
  Algebra.TensorProduct.lift (map k (SmashProduct.inl P Q)) (map k (SmashProduct.inr P Q)) <|
    commute_algHom_algHom fun x y ↦ by
      simpa using (SmashProduct.commute_inl_inr x y).map (of k (SmashProduct P Q))

private theorem tensorHom_of_tmul_of (x : P) (y : Q) :
    tensorHom k P Q (of k P x ⊗ₜ of k Q y) = of k (SmashProduct P Q) (.mk x y) := by
  rw [tensorHom, Algebra.TensorProduct.lift_tmul, map_of, map_of, ← map_mul,
    SmashProduct.inl_mul_inr]

/-- The homomorphism `k(P ∧ Q) → k(P) ⊗[k] k(Q)` inverse to `tensorHom`. -/
private def tensorInv : PointedMonoidAlgebra k (SmashProduct P Q) →ₐ[k]
    PointedMonoidAlgebra k P ⊗[k] PointedMonoidAlgebra k Q :=
  lift k _ _ <| SmashProduct.lift
    (((includeLeft : _ →ₐ[k] PointedMonoidAlgebra k P ⊗[k] PointedMonoidAlgebra k Q) :
      _ →*₀ _).comp (of k P))
    (((includeRight : _ →ₐ[k] PointedMonoidAlgebra k P ⊗[k] PointedMonoidAlgebra k Q) :
      _ →*₀ _).comp (of k Q))
    fun _ _ ↦ (commute_iff_eq _ _).2 (by simp)

private theorem tensorInv_of_mk (x : P) (y : Q) :
    tensorInv k P Q (of k _ (.mk x y)) = of k P x ⊗ₜ of k Q y := by
  rw [tensorInv, lift_of, SmashProduct.lift_mk]
  simp

/-- The tensor product of the pointed monoid algebras of `P` and `Q` is the pointed monoid
algebra of the smash product of `P` and `Q`. -/
def tensorEquiv : PointedMonoidAlgebra k P ⊗[k] PointedMonoidAlgebra k Q ≃ₐ[k]
    PointedMonoidAlgebra k (SmashProduct P Q) :=
  .ofAlgHom (tensorHom k P Q) (tensorInv k P Q)
    (algHom_ext <| SmashProduct.ind fun x y ↦ by simp [tensorInv_of_mk, tensorHom_of_tmul_of])
    (by
      have key (x : P) (y : Q) : tensorInv k P Q (tensorHom k P Q (of k P x ⊗ₜ of k Q y)) =
          of k P x ⊗ₜ of k Q y := by rw [tensorHom_of_tmul_of, tensorInv_of_mk]
      exact Algebra.TensorProduct.ext (algHom_ext fun x ↦ by simpa using key x 1)
        (algHom_ext fun y ↦ by simpa using key 1 y))

variable {P Q}

@[simp]
theorem tensorEquiv_of_tmul_of (x : P) (y : Q) :
    tensorEquiv k P Q (of k P x ⊗ₜ of k Q y) = of k (SmashProduct P Q) (.mk x y) := by
  rw [tensorEquiv, AlgEquiv.ofAlgHom_apply, tensorHom_of_tmul_of]

@[simp]
theorem tensorEquiv_symm_of_mk (x : P) (y : Q) :
    (tensorEquiv k P Q).symm (of k (SmashProduct P Q) (.mk x y)) = of k P x ⊗ₜ of k Q y := by
  rw [AlgEquiv.symm_apply_eq, tensorEquiv_of_tmul_of]

/-- The comparison of tensor products with smash products is natural in both monoids with
zero. -/
theorem tensorEquiv_map {P' Q' : Type*} [MonoidWithZero P'] [MonoidWithZero Q'] (f : P →*₀ P')
    (g : Q →*₀ Q') (a : PointedMonoidAlgebra k P ⊗[k] PointedMonoidAlgebra k Q) :
    tensorEquiv k P' Q' (Algebra.TensorProduct.map (map k f) (map k g) a) =
      map k (SmashProduct.map f g) (tensorEquiv k P Q a) := by
  induction a with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    induction a with
    | of x =>
      induction b with
      | of y => simp
      | add b c hb hc => simp only [TensorProduct.tmul_add, map_add, hb, hc]
      | smul r b hb => simp only [TensorProduct.tmul_smul, map_smul, hb]
    | add a c ha hc => simp only [TensorProduct.add_tmul, map_add, ha, hc]
    | smul r a ha => simp only [← TensorProduct.smul_tmul', map_smul, ha]

end Smash

end PointedMonoidAlgebra

end TauCeti
