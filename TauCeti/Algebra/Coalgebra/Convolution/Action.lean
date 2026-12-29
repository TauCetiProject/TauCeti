/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import TauCeti.Algebra.Coalgebra.Convolution
public import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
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

variable {R C D : Type*} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid D] [Module R D] [Coalgebra R D]

namespace LinearMap.ScalarConvolution

open TauCeti.Comodule

section
variable {A B : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]

section
variable {X : Type*} [AddCommMonoid X] [Module R X] [CoalgebraStruct R X]

/-- Evaluate two maps on the two legs of a coproduct. Its body is exposed to identify
the underlying tensor map in coalgebra homomorphism proofs. -/
@[expose] def pair (f : X →ₗ[R] A) (g : X →ₗ[R] B) : X →ₗ[R] A ⊗[R] B :=
  TensorProduct.map f g ∘ₗ comul

/-- Left convolution by a scalar functional on module-valued maps. The body is exposed to
rewrite the paired maps under precomposition. -/
@[expose] def _root_.LinearMap.convScalarLeft (u : X →ₗ[R] R) (f : X →ₗ[R] A) : X →ₗ[R] A :=
  (TensorProduct.lid R A).toLinearMap ∘ₗ pair u f

/-- Right convolution by a scalar functional on module-valued maps. The body is exposed to
rewrite the paired maps under precomposition. -/
@[expose] def _root_.LinearMap.convScalarRight (f : X →ₗ[R] A) (u : X →ₗ[R] R) : X →ₗ[R] A :=
  (TensorProduct.rid R A).toLinearMap ∘ₗ pair f u

/-- The left action contracts the first component of the coproduct. -/
theorem _root_.LinearMap.convScalarLeft_def (u : X →ₗ[R] R) (f : X →ₗ[R] A) :
    convScalarLeft u f = (TensorProduct.lid R A).toLinearMap ∘ₗ TensorProduct.map u f ∘ₗ comul :=
  (rfl)

/-- The right action contracts the second component of the coproduct. -/
theorem _root_.LinearMap.convScalarRight_def (f : X →ₗ[R] A) (u : X →ₗ[R] R) :
    convScalarRight f u = (TensorProduct.rid R A).toLinearMap ∘ₗ TensorProduct.map f u ∘ₗ comul :=
  (rfl)

/-- Left scalar convolution specializes to convolution multiplication. -/
theorem _root_.LinearMap.ofConv_mul_eq_convScalarLeft (u v : WithConv (X →ₗ[R] R)) :
    (u * v).ofConv = convScalarLeft u.ofConv v.ofConv := by
  have h : LinearMap.mul' R R = (TensorProduct.lid R R).toLinearMap :=
    TensorProduct.ext' fun x y ↦ by simp [smul_eq_mul]
  rw [LinearMap.convMul_def, ofConv_toConv, convScalarLeft, pair, h]

/-- Right scalar convolution specializes to convolution multiplication. -/
theorem _root_.LinearMap.ofConv_mul_eq_convScalarRight (u v : WithConv (X →ₗ[R] R)) :
    (u * v).ofConv = convScalarRight u.ofConv v.ofConv := by
  have h : LinearMap.mul' R R = (TensorProduct.rid R R).toLinearMap :=
    TensorProduct.ext' fun x y ↦ by simp [smul_eq_mul, mul_comm]
  rw [LinearMap.convMul_def, ofConv_toConv, convScalarRight, pair, h]

end

theorem pair_precomp (f : C →ₗ[R] A) (g : C →ₗ[R] B) (h : D →ₗc[R] C) :
    pair f g ∘ₗ h.toLinearMap = pair (f ∘ₗ h.toLinearMap) (g ∘ₗ h.toLinearMap) := by
  unfold pair
  rw [LinearMap.comp_assoc, ← h.map_comp_comul, ← LinearMap.comp_assoc, ← TensorProduct.map_comp]

private theorem left_eq (u : C →ₗ[R] R) (f : C →ₗ[R] A) :
    convScalarLeft u f = f ∘ₗ (TensorProduct.lid R C).toLinearMap ∘ₗ u.rTensor C ∘ₗ comul := by
  rw [convScalarLeft, pair, CoassocSimps.lid_comp_map_assoc, LinearMap.rTensor_def]

private theorem right_eq (f : C →ₗ[R] A) (u : C →ₗ[R] R) :
    convScalarRight f u = f ∘ₗ coactComponent (M := C) u := by
  rw [convScalarRight, pair, CoassocSimps.rid_comp_map_assoc]
  ext c
  simp [coactComponent_apply, LinearMap.tensorComponent_def, LinearMap.lTensor_def]

theorem pair_left (u : C →ₗ[R] R) (f : C →ₗ[R] A) (g : C →ₗ[R] B) :
    pair (convScalarLeft u f) g = convScalarLeft u (pair f g) := by
  have h := LinearMap.comp_lid_rTensor_of_coassoc (comul (R := R) (A := C))
    Coalgebra.coassoc_apply u
  rw [left_eq, left_eq, pair, pair, LinearMap.comp_assoc, h]
  conv_rhs =>
    rw [← LinearMap.comp_assoc, LinearMap.rTensor_def, ← TensorProduct.map_comp, LinearMap.comp_id]

theorem pair_right (f : C →ₗ[R] A) (g : C →ₗ[R] B) (u : C →ₗ[R] R) :
    pair f (convScalarRight g u) = convScalarRight (pair f g) u := by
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
  rw [right_eq, right_eq, pair, pair, LinearMap.comp_assoc, h]
  rw [← LinearMap.comp_assoc, LinearMap.lTensor_def, ← TensorProduct.map_comp, LinearMap.comp_id]

theorem pair_middle (f : C →ₗ[R] A) (u : C →ₗ[R] R) (g : C →ₗ[R] B) :
    pair (convScalarRight f u) g = pair f (convScalarLeft u g) := by
  have h : (coactComponent (M := C) u).rTensor C ∘ₗ comul =
      (((TensorProduct.lid R C).toLinearMap ∘ₗ u.rTensor C ∘ₗ comul).lTensor C ∘ₗ comul) := by
    apply LinearMap.ext
    intro x
    simpa only [instSelf_coact, LinearMap.comp_apply] using
      rTensor_coactComponent_coact (M := C) u x
  rw [LinearMap.rTensor_def, LinearMap.lTensor_def] at h
  have e := congrArg (fun k ↦ TensorProduct.map f g ∘ₗ k) h
  simpa only [pair, right_eq, left_eq, ← LinearMap.comp_assoc, ← TensorProduct.map_comp,
    LinearMap.comp_id] using e

theorem _root_.LinearMap.convScalarLeft_mul
    (u v : WithConv (C →ₗ[R] R)) (f : C →ₗ[R] A) :
    convScalarLeft (u * v).ofConv f = convScalarLeft u.ofConv (convScalarLeft v.ofConv f) := by
  rw [ofConv_mul_eq_convScalarRight, convScalarLeft, pair_middle]
  rfl

theorem _root_.LinearMap.convScalarRight_mul
    (u v : WithConv (C →ₗ[R] R)) (f : C →ₗ[R] A) :
    convScalarRight f (u * v).ofConv = convScalarRight (convScalarRight f u.ofConv) v.ofConv := by
  have h (w : WithConv (C →ₗ[R] R)) :
      coactComponent (M := C) w.ofConv = convolutionAction w := by
    ext x
    rw [coactComponent_apply, convolutionAction_apply]
  simp only [right_eq, h, map_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc]

theorem _root_.LinearMap.convScalarLeft_convScalarRight
    (u v : C →ₗ[R] R) (f : C →ₗ[R] A) :
    convScalarLeft u (convScalarRight f v) = convScalarRight (convScalarLeft u f) v := by
  rw [convScalarLeft, pair_right, right_eq, right_eq, convScalarLeft, LinearMap.comp_assoc]

theorem scalarLeft_apply (u : C →ₗ[R] R) (f : C →ₗ[R] A) (x : C) :
    convScalarLeft u f x =
      f (LinearMap.tensorComponent u (TensorProduct.comm R C C (comul x))) := by
  have h : (TensorProduct.lid R C).toLinearMap ∘ₗ u.rTensor C =
      LinearMap.tensorComponent u ∘ₗ (TensorProduct.comm R C C).toLinearMap :=
    TensorProduct.ext' fun c d ↦ by simp
  rw [left_eq]
  exact congrArg f (LinearMap.congr_fun h (comul x))

theorem scalarRight_apply (f : C →ₗ[R] A) (u : C →ₗ[R] R) (x : C) :
    convScalarRight f u x = f (LinearMap.tensorComponent u (comul x)) := by
  simp only [right_eq, LinearMap.comp_apply, coactComponent_apply, instSelf_coact]

@[simp]
theorem _root_.LinearMap.convScalarLeft_counit
    (f : C →ₗ[R] A) : convScalarLeft counit f = f := by
  unfold convScalarLeft pair
  rw [CoassocSimps.map_counit_comp_comul_left]
  ext x
  simp

@[simp]
theorem _root_.LinearMap.convScalarRight_counit
    (f : C →ₗ[R] A) : convScalarRight f counit = f := by
  rw [right_eq, coactComponent_counit, LinearMap.comp_id]

end

end LinearMap.ScalarConvolution
