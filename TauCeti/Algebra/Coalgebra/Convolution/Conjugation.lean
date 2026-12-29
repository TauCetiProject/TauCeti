/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import TauCeti.Algebra.Coalgebra.Convolution.Scalar
public import TauCeti.Algebra.Coalgebra.Repr
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
import TauCeti.Algebra.Coalgebra.Contraction
import TauCeti.Algebra.Coalgebra.Convolution.TensorProduct

/-!
# Convolution conjugation by scalar functionals

For an `R`-coalgebra `C`, a convolution unit `u : C → R` acts on linear maps into any
`R`-module by `f ↦ (c ↦ Σ u(c₁) u⁻¹(c₃) • f(c₂))`. The two contractions commute by
coassociativity. For an algebra target this agrees with conjugation in the convolution algebra.

For a coalgebra target, without a multiplication, the same formula preserves coalgebra
homomorphisms. The composite and tensor laws give the associativity and gauge equivalences
of cocycle twists.

## References

* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS 82, §1.4 and §7.1.
-/

public section

open Coalgebra _root_.TensorProduct WithConv

open scoped TensorProduct

variable {R C D : Type*} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid D] [Module R D] [Coalgebra R D]

open Units (mulTensorUnits mulTensorUnits_one_right mulTensorUnits_one_left)

namespace LinearMap.ScalarConvolution

open TauCeti.Comodule

section
variable {A B : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]

section
variable {X : Type*} [AddCommMonoid X] [Module R X] [CoalgebraStruct R X]

private def pair (f : X →ₗ[R] A) (g : X →ₗ[R] B) : X →ₗ[R] A ⊗[R] B :=
  TensorProduct.map f g ∘ₗ comul

/-- Left convolution by a scalar functional on module-valued maps. -/
def _root_.LinearMap.convScalarLeft (u : X →ₗ[R] R) (f : X →ₗ[R] A) : X →ₗ[R] A :=
  (TensorProduct.lid R A).toLinearMap ∘ₗ pair u f

/-- Right convolution by a scalar functional on module-valued maps. -/
def _root_.LinearMap.convScalarRight (f : X →ₗ[R] A) (u : X →ₗ[R] R) : X →ₗ[R] A :=
  (TensorProduct.rid R A).toLinearMap ∘ₗ pair f u

/-- The left action contracts the first component of the coproduct. -/
theorem _root_.LinearMap.convScalarLeft_def (u : X →ₗ[R] R) (f : X →ₗ[R] A) :
    convScalarLeft u f = (TensorProduct.lid R A).toLinearMap ∘ₗ TensorProduct.map u f ∘ₗ comul :=
  (rfl)

/-- The right action contracts the second component of the coproduct. -/
theorem _root_.LinearMap.convScalarRight_def (f : X →ₗ[R] A) (u : X →ₗ[R] R) :
    convScalarRight f u = (TensorProduct.rid R A).toLinearMap ∘ₗ TensorProduct.map f u ∘ₗ comul :=
  (rfl)

end

private theorem pair_precomp (f : C →ₗ[R] A) (g : C →ₗ[R] B) (h : D →ₗc[R] C) :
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

private theorem pair_left (u : C →ₗ[R] R) (f : C →ₗ[R] A) (g : C →ₗ[R] B) :
    pair (convScalarLeft u f) g = convScalarLeft u (pair f g) := by
  have h := LinearMap.comp_lid_rTensor_of_coassoc (comul (R := R) (A := C))
    Coalgebra.coassoc_apply u
  rw [left_eq, left_eq, pair, pair, LinearMap.comp_assoc, h]
  conv_rhs =>
    rw [← LinearMap.comp_assoc, LinearMap.rTensor_def, ← TensorProduct.map_comp, LinearMap.comp_id]

private theorem pair_right (f : C →ₗ[R] A) (g : C →ₗ[R] B) (u : C →ₗ[R] R) :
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

private theorem pair_middle (f : C →ₗ[R] A) (u : C →ₗ[R] R) (g : C →ₗ[R] B) :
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

/-- Left scalar convolution specializes to convolution multiplication. -/
theorem _root_.LinearMap.ofConv_mul_eq_convScalarLeft (u v : WithConv (C →ₗ[R] R)) :
    (u * v).ofConv = convScalarLeft u.ofConv v.ofConv := by
  have h : LinearMap.mul' R R = (TensorProduct.lid R R).toLinearMap :=
    TensorProduct.ext' fun x y ↦ by simp [smul_eq_mul]
  rw [LinearMap.convMul_def, ofConv_toConv, convScalarLeft, pair, h]

/-- Right scalar convolution specializes to convolution multiplication. -/
theorem _root_.LinearMap.ofConv_mul_eq_convScalarRight (u v : WithConv (C →ₗ[R] R)) :
    (u * v).ofConv = convScalarRight u.ofConv v.ofConv := by
  rw [LinearMap.convMul_eq_comp_tensorComponent, right_eq]
  ext x
  simp [coactComponent_apply]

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

/-- Convolution conjugation of a map into a module, by contracting both outer legs. -/
noncomputable def _root_.LinearMap.convConj (u : (WithConv (C →ₗ[R] R))ˣ)
    (f : C →ₗ[R] A) : C →ₗ[R] A :=
  convScalarLeft (u : WithConv (C →ₗ[R] R)).ofConv
    (convScalarRight f (↑u⁻¹ : WithConv (C →ₗ[R] R)).ofConv)

/-- Conjugation applies the inverse on the right and the functional on the left. -/
theorem _root_.LinearMap.convConj_def (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗ[R] A) :
    f.convConj u = convScalarLeft (u : WithConv (C →ₗ[R] R)).ofConv
      (convScalarRight f (↑u⁻¹ : WithConv (C →ₗ[R] R)).ofConv) := (rfl)

theorem _root_.LinearMap.comp_convConj (k : A →ₗ[R] B) (u : (WithConv (C →ₗ[R] R))ˣ)
    (f : C →ₗ[R] A) : k ∘ₗ f.convConj u = (k ∘ₗ f).convConj u := by
  simp only [LinearMap.convConj, left_eq, right_eq, LinearMap.comp_assoc]

theorem _root_.LinearMap.convConj_apply_eq_sum (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗ[R] A) {c : C}
    {ι : Type*} (r : Repr R c ι) {κ : ι → Type*} (s : ∀ i, Repr R (r.right i) (κ i)) :
    LinearMap.convConj u f c = ∑ i ∈ r.index, ∑ j ∈ (s i).index,
      ((u : WithConv (C →ₗ[R] R)) (r.left i) *
        (↑u⁻¹ : WithConv (C →ₗ[R] R)) ((s i).right j)) • f ((s i).left j) := by
  rw [LinearMap.convConj, convScalarLeft, pair, LinearMap.comp_apply, LinearMap.comp_apply, ← r.eq]
  simp only [map_sum, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
    convScalarRight, pair, LinearMap.comp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (s i).eq]
  simp [Finset.smul_sum, smul_smul]

private theorem scalarLeft_apply (u : C →ₗ[R] R) (f : C →ₗ[R] A) (x : C) :
    convScalarLeft u f x =
      f (LinearMap.tensorComponent u (TensorProduct.comm R C C (comul x))) := by
  have h : (TensorProduct.lid R C).toLinearMap ∘ₗ u.rTensor C =
      LinearMap.tensorComponent u ∘ₗ (TensorProduct.comm R C C).toLinearMap :=
    TensorProduct.ext' fun c d ↦ by simp
  rw [left_eq]
  exact congrArg f (LinearMap.congr_fun h (comul x))

private theorem scalarRight_apply (f : C →ₗ[R] A) (u : C →ₗ[R] R) (x : C) :
    convScalarRight f u x = f (LinearMap.tensorComponent u (comul x)) := by
  simp only [right_eq, LinearMap.comp_apply, coactComponent_apply, instSelf_coact]

/-- Conjugation of both factors uses the exterior product of the functionals. -/
theorem _root_.TensorProduct.map_convConj
    (u : (WithConv (C →ₗ[R] R))ˣ) (v : (WithConv (D →ₗ[R] R))ˣ)
    (f : C →ₗ[R] A) (g : D →ₗ[R] B) :
    TensorProduct.map (f.convConj u) (g.convConj v) =
      (TensorProduct.map f g).convConj (mulTensorUnits u v) := by
  apply TensorProduct.ext'
  intro c d
  simp only [LinearMap.convConj_def, TensorProduct.map_tmul, scalarLeft_apply, scalarRight_apply,
    Units.coe_mulTensorUnits, Units.coe_inv_mulTensorUnits, WithConv.ofConv_mulTensor,
    TensorProduct.comul_tmul, TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_eq,
    ← TensorProduct.tensorTensorTensorComm_comm_tmul_comm,
    LinearMap.tensorComponent_dualDistrib_tensorTensorTensorComm]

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

@[simp]
theorem _root_.LinearMap.convConj_one (f : C →ₗ[R] A) : f.convConj 1 = f := by
  simp only [LinearMap.convConj, inv_one, Units.val_one, LinearMap.ofConv_one_eq_counit,
    convScalarLeft_counit, convScalarRight_counit]

/-- Successive convolution conjugations multiply the functionals. -/
theorem _root_.LinearMap.convConj_convConj (u v : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗ[R] A) :
    (f.convConj v).convConj u = f.convConj (u * v) := by
  simp only [LinearMap.convConj, mul_inv_rev, Units.val_mul,
    convScalarLeft_mul, convScalarRight_mul,
    convScalarLeft_convScalarRight]

/-- Conjugation after a coalgebra map pulls back the conjugating functional. -/
theorem _root_.LinearMap.convConj_comp (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗ[R] A)
    (h : D →ₗc[R] C) : f.convConj u ∘ₗ h.toLinearMap =
      (f ∘ₗ h.toLinearMap).convConj (Units.map (h.convPrecomp (A := R) : _ →* _) u) := by
  unfold LinearMap.convConj convScalarLeft convScalarRight
  rw [LinearMap.comp_assoc, pair_precomp, LinearMap.comp_assoc, pair_precomp]
  simp [← map_inv]

private theorem conj_comul (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗ[R] A) :
    pair (LinearMap.convConj u f) (LinearMap.convConj u f) = LinearMap.convConj u (pair f f) := by
  unfold LinearMap.convConj
  rw [pair_left, pair_middle, ← convScalarLeft_mul, Units.inv_mul]
  rw [LinearMap.ofConv_one_eq_counit, convScalarLeft_counit, pair_right]

end

end LinearMap.ScalarConvolution

open LinearMap.ScalarConvolution
open LinearMap (convScalarLeft convScalarRight
  ofConv_mul_eq_convScalarLeft ofConv_mul_eq_convScalarRight)

namespace CoalgHom

section
variable {A B : Type*} [AddCommMonoid A] [Module R A] [CoalgebraStruct R A]
  [AddCommMonoid B] [Module R B] [Coalgebra R B]

/-- Conjugation of a coalgebra homomorphism by a convolution unit. The outer two legs of the
iterated coproduct act as scalars on the image of the middle leg. -/
noncomputable def convConj (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) : C →ₗc[R] A where
  toLinearMap := LinearMap.convConj u f.toLinearMap
  counit_comp := by
    rw [LinearMap.comp_convConj, f.counit_comp]
    rw [LinearMap.convConj, ← LinearMap.ofConv_one_eq_counit,
      ← ofConv_mul_eq_convScalarRight, ← ofConv_mul_eq_convScalarLeft,
      one_mul, Units.mul_inv, LinearMap.ofConv_one_eq_counit]
  map_comp_comul := by
    rw [LinearMap.comp_convConj, ← f.map_comp_comul]
    exact conj_comul u f.toLinearMap

/-- Forgetting the coalgebra maps gives conjugation of the underlying linear map. -/
@[simp]
theorem convConj_toLinearMap (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) :
    (f.convConj u : C →ₗ[R] A) = LinearMap.convConj u (f : C →ₗ[R] A) := (rfl)

/-- The formula for conjugation on an iterated coproduct. -/
theorem convConj_apply_eq_sum (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) {c : C}
    {ι : Type*} (r : Repr R c ι) {κ : ι → Type*} (s : ∀ i, Repr R (r.right i) (κ i)) :
    f.convConj u c = ∑ i ∈ r.index, ∑ j ∈ (s i).index,
      ((u : WithConv (C →ₗ[R] R)) (r.left i) *
        (↑u⁻¹ : WithConv (C →ₗ[R] R)) ((s i).right j)) • f ((s i).left j) :=
  LinearMap.convConj_apply_eq_sum u f.toLinearMap r s

/-- On algebra-valued maps, convolution conjugation multiplies on the left by the extended
functional and on the right by its extended inverse. -/
theorem _root_.LinearMap.convConj_eq_ofConv {E : Type*} [Semiring E] [Algebra R E]
    (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗ[R] E) :
    f.convConj u = ((Algebra.ofId R E).convPostcomp (u : WithConv (C →ₗ[R] R)) * toConv f *
      (Algebra.ofId R E).convPostcomp (↑u⁻¹ : WithConv (C →ₗ[R] R))).ofConv := by
  ext c
  let r := ℛ R c
  let s := fun i ↦ ℛ R (r.right i)
  rw [LinearMap.convConj_apply_eq_sum u f r s, mul_assoc, r.convMul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(s i).convMul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [← Algebra.commutes, ← Algebra.smul_def, smul_smul, mul_comm]

@[simp]
theorem convConj_one (f : C →ₗc[R] A) : f.convConj 1 = f :=
  by
    apply linearMapOfClass_injective
    simp only [convConj_toLinearMap, LinearMap.convConj_one]

theorem convConj_convConj (u v : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) :
    (f.convConj v).convConj u = f.convConj (u * v) :=
  by
    apply linearMapOfClass_injective
    simp only [convConj_toLinearMap, LinearMap.convConj_convConj]

theorem convConj_comp (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) (h : D →ₗc[R] C) :
    (f.convConj u).comp h =
      (f.comp h).convConj (Units.map (h.convPrecomp (A := R) : _ →* _) u) :=
  by
    apply linearMapOfClass_injective
    simp only [comp_toLinearMap, convConj_toLinearMap]
    exact LinearMap.convConj_comp u f.toLinearMap h

/-- The composite of the conjugate of `f` by `u` and the conjugate of `g` by `v` is the conjugate
of `f ∘ g` by `v * (u ∘ g)`. -/
theorem convConj_comp_convConj (u : (WithConv (B →ₗ[R] R))ˣ) (f : B →ₗc[R] A)
    (v : (WithConv (C →ₗ[R] R))ˣ) (g : C →ₗc[R] B) :
    (f.convConj u).comp (g.convConj v) =
      (f.comp g).convConj (v * Units.map (g.convPrecomp (A := R) : _ →* _) u) := by
  rw [← convConj_convConj, ← convConj_comp]
  apply linearMapOfClass_injective
  simp only [comp_toLinearMap, convConj_toLinearMap, LinearMap.comp_convConj]

end

variable {A B : Type*} [AddCommMonoid A] [Module R A] [Coalgebra R A]
  [AddCommMonoid B] [Module R B] [Coalgebra R B]

/-- Conjugation of the identity by `u` after conjugation by `v` gives conjugation by `v * u`. -/
theorem id_convConj_comp_id_convConj (u v : (WithConv (A →ₗ[R] R))ˣ) :
    ((CoalgHom.id R A).convConj u).comp ((CoalgHom.id R A).convConj v) =
      (CoalgHom.id R A).convConj (v * u) := by
  have h : Units.map ((CoalgHom.id R A).convPrecomp (A := R) : _ →* _) u = u :=
    Units.ext (by simp [convPrecomp_id])
  rw [convConj_comp_convConj, h, CoalgHom.id_comp]

/-- Conjugation of both factors uses the exterior product of the functionals. -/
theorem _root_.Coalgebra.TensorProduct.map_convConj
    (u : (WithConv (C →ₗ[R] R))ˣ) (v : (WithConv (D →ₗ[R] R))ˣ)
    (f : C →ₗc[R] A) (g : D →ₗc[R] B) :
    Coalgebra.TensorProduct.map (f.convConj u) (g.convConj v) =
      (Coalgebra.TensorProduct.map f g).convConj (mulTensorUnits u v) := by
  apply linearMapOfClass_injective
  simp only [Coalgebra.TensorProduct.map_toLinearMap, convConj_toLinearMap]
  exact TensorProduct.map_convConj u v (f : C →ₗ[R] A) (g : D →ₗ[R] B)

/-- Conjugation in the left factor of a tensor product of coalgebra homomorphisms. -/
theorem _root_.Coalgebra.TensorProduct.map_convConj_left
    (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) (g : D →ₗc[R] B) :
    Coalgebra.TensorProduct.map (f.convConj u) g = (Coalgebra.TensorProduct.map f g).convConj
      (Units.map (tensorCounitRight R R C D : _ →* _) u) :=
  by
    simpa only [mulTensorUnits_one_right, convConj_one] using
      Coalgebra.TensorProduct.map_convConj u 1 f g

/-- Conjugation in the right factor of a tensor product of coalgebra homomorphisms. -/
theorem _root_.Coalgebra.TensorProduct.map_convConj_right
    (u : (WithConv (D →ₗ[R] R))ˣ) (f : C →ₗc[R] A) (g : D →ₗc[R] B) :
    Coalgebra.TensorProduct.map f (g.convConj u) = (Coalgebra.TensorProduct.map f g).convConj
      (Units.map (tensorCounitLeft R R C D : _ →* _) u) :=
  by
    simpa only [mulTensorUnits_one_left, convConj_one] using
      Coalgebra.TensorProduct.map_convConj 1 u f g

end CoalgHom
