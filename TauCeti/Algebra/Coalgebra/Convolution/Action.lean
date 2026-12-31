/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import TauCeti.Algebra.Coalgebra.Convolution
public import TauCeti.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
import TauCeti.Algebra.Coalgebra.Contraction

/-!
# Scalar convolution actions on module-valued maps

The left and right contractions of the coproduct define scalar convolution on maps into
a module. On scalar-valued maps both actions recover convolution multiplication.
Coassociativity makes the actions commute, and the counit acts as the identity.
-/

public section

open Coalgebra _root_.TensorProduct WithConv

open scoped TensorProduct

variable {R : Type*} [CommSemiring R]

namespace LinearMap

open TauCeti.Comodule

section
variable {A B : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]

section
variable {X : Type*} [AddCommMonoid X] [Module R X] [CoalgebraStruct R X]

/-- Evaluate two maps on the two legs of a coproduct. -/
def convPair (f : X →ₗ[R] A) (g : X →ₗ[R] B) : X →ₗ[R] A ⊗[R] B :=
  TensorProduct.map f g ∘ₗ comul

/-- Convolution pairing is the tensor product of the two maps after the coproduct. -/
theorem convPair_def (f : X →ₗ[R] A) (g : X →ₗ[R] B) :
    convPair f g = TensorProduct.map f g ∘ₗ comul := (rfl)

/-- Left convolution by a scalar functional on module-valued maps. -/
def convScalarLeft (u : X →ₗ[R] R) (f : X →ₗ[R] A) : X →ₗ[R] A :=
  (TensorProduct.lid R A).toLinearMap ∘ₗ convPair u f

/-- Right convolution by a scalar functional on module-valued maps. -/
def convScalarRight (f : X →ₗ[R] A) (u : X →ₗ[R] R) : X →ₗ[R] A :=
  (TensorProduct.rid R A).toLinearMap ∘ₗ convPair f u

/-- The left action contracts the first component of the coproduct. -/
theorem convScalarLeft_def (u : X →ₗ[R] R) (f : X →ₗ[R] A) :
    convScalarLeft u f = (TensorProduct.lid R A).toLinearMap ∘ₗ TensorProduct.map u f ∘ₗ comul :=
  (rfl)

/-- The right action contracts the second component of the coproduct. -/
theorem convScalarRight_def (f : X →ₗ[R] A) (u : X →ₗ[R] R) :
    convScalarRight f u = (TensorProduct.rid R A).toLinearMap ∘ₗ TensorProduct.map f u ∘ₗ comul :=
  (rfl)

/-- Left scalar convolution specializes to convolution multiplication. -/
theorem ofConv_mul_eq_convScalarLeft (u v : WithConv (X →ₗ[R] R)) :
    (u * v).ofConv = convScalarLeft u.ofConv v.ofConv := by
  have h : LinearMap.mul' R R = (TensorProduct.lid R R).toLinearMap :=
    TensorProduct.ext' fun x y ↦ by simp [smul_eq_mul]
  rw [LinearMap.convMul_def, ofConv_toConv, convScalarLeft, convPair, h]

/-- Right scalar convolution specializes to convolution multiplication. -/
theorem ofConv_mul_eq_convScalarRight (u v : WithConv (X →ₗ[R] R)) :
    (u * v).ofConv = convScalarRight u.ofConv v.ofConv := by
  have h : LinearMap.mul' R R = (TensorProduct.rid R R).toLinearMap :=
    TensorProduct.ext' fun x y ↦ by simp [smul_eq_mul, mul_comm]
  rw [LinearMap.convMul_def, ofConv_toConv, convScalarRight, convPair, h]

end

section
variable {C D : Type*} [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]
  [AddCommMonoid D] [Module R D] [CoalgebraStruct R D]

/-- Pulling back a convolution pairing pulls back both factors. -/
theorem convPair_comp (f : C →ₗ[R] A) (g : C →ₗ[R] B) (h : D →ₗc[R] C) :
    convPair f g ∘ₗ h.toLinearMap = convPair (f ∘ₗ h.toLinearMap) (g ∘ₗ h.toLinearMap) := by
  unfold convPair
  rw [LinearMap.comp_assoc, ← h.map_comp_comul, ← LinearMap.comp_assoc, ← TensorProduct.map_comp]

/-- Left scalar convolution commutes with pullback along a coalgebra map. -/
theorem convScalarLeft_comp (u : C →ₗ[R] R) (f : C →ₗ[R] A) (h : D →ₗc[R] C) :
    convScalarLeft u f ∘ₗ h.toLinearMap =
      convScalarLeft (u ∘ₗ h.toLinearMap) (f ∘ₗ h.toLinearMap) := by
  rw [convScalarLeft, LinearMap.comp_assoc, convPair_comp, convScalarLeft]

/-- Right scalar convolution commutes with pullback along a coalgebra map. -/
theorem convScalarRight_comp (f : C →ₗ[R] A) (u : C →ₗ[R] R) (h : D →ₗc[R] C) :
    convScalarRight f u ∘ₗ h.toLinearMap =
      convScalarRight (f ∘ₗ h.toLinearMap) (u ∘ₗ h.toLinearMap) := by
  rw [convScalarRight, LinearMap.comp_assoc, convPair_comp, convScalarRight]

private theorem left_eq (u : C →ₗ[R] R) (f : C →ₗ[R] A) :
    convScalarLeft u f = f ∘ₗ (TensorProduct.lid R C).toLinearMap ∘ₗ u.rTensor C ∘ₗ comul := by
  rw [convScalarLeft, convPair, CoassocSimps.lid_comp_map_assoc, LinearMap.rTensor_def]

/-- Left convolution evaluates the map on the coproduct contracted in its first leg. -/
theorem convScalarLeft_apply (u : C →ₗ[R] R) (f : C →ₗ[R] A) (x : C) :
    convScalarLeft u f x =
      f (LinearMap.tensorComponent u (TensorProduct.comm R C C (comul x))) := by
  have h : (TensorProduct.lid R C).toLinearMap ∘ₗ u.rTensor C =
      LinearMap.tensorComponent u ∘ₗ (TensorProduct.comm R C C).toLinearMap :=
    TensorProduct.ext' fun c d ↦ by simp
  rw [left_eq]
  exact congrArg f (LinearMap.congr_fun h (comul x))

/-- Right convolution evaluates the map on the coproduct contracted in its second leg. -/
theorem convScalarRight_apply (f : C →ₗ[R] A) (u : C →ₗ[R] R) (x : C) :
    convScalarRight f u x = f (LinearMap.tensorComponent u (comul x)) := by
  rw [convScalarRight_def, CoassocSimps.rid_comp_map_assoc]
  simp [LinearMap.tensorComponent_def, LinearMap.lTensor_def]

/-- Evaluate left scalar convolution using a finite expression for the coproduct. -/
theorem convScalarLeft_apply_eq_sum (u : C →ₗ[R] R) (f : C →ₗ[R] A) {x : C}
    {ι : Type*} (r : Repr R x ι) :
    convScalarLeft u f x = ∑ i ∈ r.index, u (r.left i) • f (r.right i) := by
  rw [convScalarLeft_def, LinearMap.comp_apply, LinearMap.comp_apply, ← r.eq]
  simp

/-- Evaluate right scalar convolution using a finite expression for the coproduct. -/
theorem convScalarRight_apply_eq_sum (f : C →ₗ[R] A) (u : C →ₗ[R] R) {x : C}
    {ι : Type*} (r : Repr R x ι) :
    convScalarRight f u x = ∑ i ∈ r.index, u (r.right i) • f (r.left i) := by
  rw [convScalarRight_def, LinearMap.comp_apply, LinearMap.comp_apply, ← r.eq]
  simp

end

variable {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]

private theorem right_eq (f : C →ₗ[R] A) (u : C →ₗ[R] R) :
    convScalarRight f u = f ∘ₗ coactComponent (M := C) u := by
  ext c
  simp only [convScalarRight_apply, LinearMap.comp_apply, coactComponent_apply, instSelf_coact]

/-- Right convolution precomposes with the convolution action on the regular comodule. -/
theorem convScalarRight_eq_comp_convolutionAction (f : C →ₗ[R] A) (u : WithConv (C →ₗ[R] R)) :
    convScalarRight f u.ofConv = f ∘ₗ convolutionAction u := by
  rw [right_eq]
  ext x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coactComponent_apply, convolutionAction_apply]

/-- Left scalar convolution on the first factor acts on the whole pairing. -/
theorem convPair_convScalarLeft (u : C →ₗ[R] R) (f : C →ₗ[R] A) (g : C →ₗ[R] B) :
    convPair (convScalarLeft u f) g = convScalarLeft u (convPair f g) := by
  have h := LinearMap.comp_lid_rTensor_of_coassoc (comul (R := R) (A := C))
    Coalgebra.coassoc_apply u
  rw [left_eq, left_eq, convPair, convPair, LinearMap.comp_assoc, h]
  conv_rhs =>
    rw [← LinearMap.comp_assoc, LinearMap.rTensor_def, ← TensorProduct.map_comp, LinearMap.comp_id]

/-- Right scalar convolution on the second factor acts on the whole pairing. -/
theorem convPair_convScalarRight (f : C →ₗ[R] A) (g : C →ₗ[R] B) (u : C →ₗ[R] R) :
    convPair f (convScalarRight g u) = convScalarRight (convPair f g) u := by
  have h : comul ∘ₗ coactComponent (M := C) u =
      (coactComponent (M := C) u).lTensor C ∘ₗ comul := by
    apply LinearMap.ext
    intro x
    have e : coactComponent (M := C) u = LinearMap.tensorComponent u ∘ₗ comul := by
      ext z
      simp [coactComponent_apply]
    have hc := coact_coactComponent (M := C) u x
    rw [instSelf_coact, ← e] at hc
    exact hc
  rw [right_eq, right_eq, convPair, convPair, LinearMap.comp_assoc, h]
  rw [← LinearMap.comp_assoc, LinearMap.lTensor_def, ← TensorProduct.map_comp, LinearMap.comp_id]

/-- A scalar acting on the right of the first factor can act on the left of the second. -/
theorem convPair_convScalarRight_eq_convPair_convScalarLeft
    (f : C →ₗ[R] A) (u : C →ₗ[R] R) (g : C →ₗ[R] B) :
    convPair (convScalarRight f u) g = convPair f (convScalarLeft u g) := by
  have h : (coactComponent (M := C) u).rTensor C ∘ₗ comul =
      (((TensorProduct.lid R C).toLinearMap ∘ₗ u.rTensor C ∘ₗ comul).lTensor C ∘ₗ comul) := by
    apply LinearMap.ext
    intro x
    simpa only [instSelf_coact, LinearMap.comp_apply] using
      rTensor_coactComponent_coact (M := C) u x
  rw [LinearMap.rTensor_def, LinearMap.lTensor_def] at h
  have e := congrArg (fun k ↦ TensorProduct.map f g ∘ₗ k) h
  simpa only [convPair, right_eq, left_eq, ← LinearMap.comp_assoc, ← TensorProduct.map_comp,
    LinearMap.comp_id] using e

/-- The left action of a product applies the second factor first. -/
theorem convScalarLeft_mul
    (u v : WithConv (C →ₗ[R] R)) (f : C →ₗ[R] A) :
    convScalarLeft (u * v).ofConv f = convScalarLeft u.ofConv (convScalarLeft v.ofConv f) := by
  rw [ofConv_mul_eq_convScalarRight, convScalarLeft,
    convPair_convScalarRight_eq_convPair_convScalarLeft]
  rfl

/-- The right action of a product applies the first factor first. -/
theorem convScalarRight_mul
    (u v : WithConv (C →ₗ[R] R)) (f : C →ₗ[R] A) :
    convScalarRight f (u * v).ofConv = convScalarRight (convScalarRight f u.ofConv) v.ofConv := by
  simp only [convScalarRight_eq_comp_convolutionAction, map_mul, Module.End.mul_eq_comp,
    LinearMap.comp_assoc]

/-- The left and right scalar convolution actions commute. -/
theorem convScalarLeft_convScalarRight
    (u v : C →ₗ[R] R) (f : C →ₗ[R] A) :
    convScalarLeft u (convScalarRight f v) = convScalarRight (convScalarLeft u f) v := by
  rw [convScalarLeft, convPair_convScalarRight, right_eq, right_eq, convScalarLeft,
    LinearMap.comp_assoc]

@[simp]
theorem convScalarLeft_counit
    (f : C →ₗ[R] A) : convScalarLeft counit f = f := by
  unfold convScalarLeft convPair
  rw [CoassocSimps.map_counit_comp_comul_left]
  ext x
  simp

@[simp]
theorem convScalarRight_counit
    (f : C →ₗ[R] A) : convScalarRight f counit = f := by
  rw [right_eq, coactComponent_counit, LinearMap.comp_id]

end

end LinearMap
