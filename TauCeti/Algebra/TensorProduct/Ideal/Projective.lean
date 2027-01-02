/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.TensorProduct.Ideal
import TauCeti.LinearAlgebra.TensorProduct.Balanced.IsTensorProduct
import TauCeti.RingTheory.TensorProduct.Basic

/-!
# Projectivity of extended left ideals

Flat extension of the ground ring preserves projectivity of left ideals of an algebra.
The comparison with
`IsTensorProduct.tensorEquivBalancedExtension` identifies extension of the inclusion of an
ideal with tensoring that inclusion over the ground ring.
-/

public section

open scoped TensorProduct

namespace Ideal

attribute [local instance low] TauCeti.BalancedExtension.moduleBase

open TauCeti.BalancedExtension (rid) in
/-- A projective left ideal stays projective after a flat extension of the ground ring. -/
theorem projective_rightTensorIdeal (R S : Type*) {A : Type*} [CommSemiring R] [Ring S]
    [Ring A] [Algebra R S] [Algebra R A] [Module.Flat R S] (I : Ideal A)
    [Module.Projective A I] : Module.Projective (S ⊗[R] A) (rightTensorIdeal R S I) := by
  let f := RingHomClass.toRingHom (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A)
  let g := (rid f).toLinearMap.comp (TauCeti.BalancedExtension.map f I.subtype)
  have h := TauCeti.Algebra.TensorProduct.isTensorProduct_mul_includeLeft_includeRight R S A
  let e := h.tensorEquivBalancedExtension (↥I)
  let u := (I.subtype.restrictScalars R).lTensor S
  have he (x : S ⊗[R] I) : g (e x) = u x := by
    induction x with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | tmul s i => simp [g, e, f, u, Algebra.TensorProduct.tmul_mul_tmul]
  have hg : Function.Injective g := by
    have hu : Function.Injective u :=
      Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    intro x y hxy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [he, he] at hxy
    exact congrArg e (hu hxy)
  have hr : LinearMap.range g = rightTensorIdeal R S I := by
    ext x
    rw [mem_rightTensorIdeal_iff R S, LinearMap.mem_range, LinearMap.mem_range]
    refine (e.surjective.exists (p := fun y ↦ g y = x)).trans ?_
    -- Restricting scalars on the ideal or on its inclusion gives the same underlying map.
    exact exists_congr fun y ↦ iff_of_eq (congrArg (· = x) (he y))
  rw [← hr]
  exact Module.Projective.of_equiv' (LinearEquiv.ofInjective g hg)

end Ideal
