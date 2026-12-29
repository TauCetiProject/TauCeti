/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Convolution.Action
public import TauCeti.Algebra.Coalgebra.Convolution.Scalar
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

section
variable {A B : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]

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
  ext x
  simp only [LinearMap.convConj, scalarLeft_apply, scalarRight_apply, LinearMap.comp_apply]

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

/-- Evaluation of the conjugate agrees with evaluation of the underlying linear map. -/
theorem convConj_apply (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) (x : C) :
    f.convConj u x = LinearMap.convConj u (f : C →ₗ[R] A) x := by
  rw [← CoalgHom.coe_linearMapOfClass (f.convConj u), convConj_toLinearMap]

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
  simp only [Coalgebra.TensorProduct.map_toLinearMap, convConj_toLinearMap,
    TensorProduct.AlgebraTensorModule.map_eq]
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
