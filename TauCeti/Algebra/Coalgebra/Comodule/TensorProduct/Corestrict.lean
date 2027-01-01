/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Hom.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial

/-!
# Corestriction of trivial and diagonal coactions

A bialgebra map over a commutative semiring preserves the unit and multiplication
of coefficients. This gives the coaction identities for the unit and tensor comparisons
of monoidal corestriction, without a finite generation hypothesis.

## Main results

* `TauCeti.Comodule.corestrictCoact_trivial`: corestriction preserves the trivial coaction.
* `TauCeti.Comodule.tensorCoact_corestrict`: corestriction preserves the diagonal coaction.
* `BialgHom.corestrict_tensor`: the same statement for the comodule structures.
* `TauCeti.Comodule.Hom.tensorMapOfCorestrict`, `TauCeti.Comodule.Hom.tensorMapToCorestrict`: tensor
  products of morphisms out of corestrictions, and of morphisms into corestrictions.
* `TauCeti.Comodule.Hom.rTensorCorestrict`: the tensor product of a morphism out of a corestriction
  with a comodule.

## References

* `TauCeti.Comodule.lTensor_comp_tensorCombine` moves the map through multiplication.
* `TauCeti.Comodule.corestrict_dual` is the formal precedent for `BialgHom.corestrict_tensor`: it is
  the same equality of comodule structures for duals.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R : Type*} [CommSemiring R] {C : Type*} {D : Type*}
  [Semiring C] [Bialgebra R C] [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D)
  {M : Type*} [AddCommMonoid M] [Module R M]

/-- Corestricting the trivial coaction gives the trivial coaction on the same module. -/
theorem corestrictCoact_trivial :
    letI : Comodule R C M := trivial (R := R) (C := C) (M := M)
    letI : Comodule R D M := trivial (R := R) (C := D) (M := M)
    corestrictCoact (R := R) (C := C) (D := D) (M := M) f.toCoalgHom =
      coact (R := R) (C := D) (M := M) := by
  apply LinearMap.ext
  intro m
  simp only [corestrictCoact_apply, trivial_coact_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, _root_.BialgHom.toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap,
    AlgHom.toLinearMap_apply, map_one]

/-- The diagonal coaction of two corestrictions is the corestricted diagonal coaction. -/
theorem tensorCoact_corestrict [Comodule R C M]
    {N : Type*} [AddCommMonoid N] [Module R N] [Comodule R C N] :
    letI : Comodule R D M :=
      Corestrict (R := R) (C := C) (D := D) (M := M) f.toCoalgHom
    letI : Comodule R D N :=
      Corestrict (R := R) (C := C) (D := D) (M := N) f.toCoalgHom
    tensorCoact (R := R) (C := D) (M := M) (N := N) =
      f.toCoalgHom.toLinearMap.lTensor (M ⊗[R] N) ∘ₗ
        tensorCoact (R := R) (C := C) (M := M) (N := N) := by
  apply TensorProduct.ext'
  intro m n
  -- `lTensor_comp_tensorCombine` moves `f` through the coefficient multiplication.
  have h := LinearMap.congr_fun (lTensor_comp_tensorCombine (M := M) (N := N) f.toAlgHom)
    (coact (R := R) (C := C) (M := M) m ⊗ₜ[R] coact (R := R) (C := C) (M := N) n)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul] at h
  -- Each corestricted coaction is `f.lTensor _ ∘ₗ coact` (`corestrictCoact_eq_lTensor`).
  simp only [LinearMap.comp_apply, tensorCoact_tmul, corestrict_coact, corestrictCoact_eq_lTensor,
    _root_.BialgHom.toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap]
  exact h.symm

/-- **Tensor products commute with corestriction along a bialgebra morphism.** Corestricting the
tensor product of `M` and `N` along `f` gives the tensor product of their corestrictions. -/
theorem _root_.BialgHom.corestrict_tensor [Comodule R C M]
    {N : Type*} [AddCommMonoid N] [Module R N] [Comodule R C N] :
    (letI : Comodule R C (M ⊗[R] N) := tensor R C M N
     (Corestrict f.toCoalgHom : Comodule R D (M ⊗[R] N))) =
      (letI : Comodule R D M := Corestrict f.toCoalgHom
       letI : Comodule R D N := Corestrict f.toCoalgHom
       tensor R D M N) := by
  let : Comodule R C (M ⊗[R] N) := tensor R C M N
  let : Comodule R D M := Corestrict f.toCoalgHom
  let : Comodule R D N := Corestrict f.toCoalgHom
  apply Comodule.ext
  rw [corestrict_coact, corestrictCoact_eq_lTensor, tensor_coact, tensor_coact,
    tensorCoact_corestrict]

section Hom

variable {f} [Comodule R C M] {N : Type*} [AddCommMonoid N] [Module R N] [Comodule R C N]
  {V W : Type*} [AddCommMonoid V] [Module R V] [Comodule R D V]
  [AddCommMonoid W] [Module R W] [Comodule R D W]

attribute [local instance] tensor

/-- Let `M` and `N` be comodules over `C`, corestricted along `f : C → D`. For morphisms `π : M → V`
and `σ : N → W` of comodules over `D`, this is the morphism `π ⊗ σ : M ⊗ N → V ⊗ W` out of the
corestriction of the tensor product over `C`. -/
def Hom.tensorMapOfCorestrict (π : letI := Corestrict (M := M) f.toCoalgHom; Hom R D M V)
    (σ : letI := Corestrict (M := N) f.toCoalgHom; Hom R D N W) :
    letI := Corestrict (M := M ⊗[R] N) f.toCoalgHom
    Hom R D (M ⊗[R] N) (V ⊗[R] W) :=
  letI := Corestrict (M := M) f.toCoalgHom
  letI := Corestrict (M := N) f.toCoalgHom
  @Hom.mk _ _ _ _ _ _ _ _ _ _ (Corestrict (M := M ⊗[R] N) f.toCoalgHom) _ _ _
    (TensorProduct.map π.toLinearMap σ.toLinearMap) <| by
      rw [f.corestrict_tensor]
      simpa only [Hom.tensorMap_toLinearMap] using (Hom.tensorMap π σ).map_coact

/-- The linear map of `TauCeti.Comodule.Hom.tensorMapOfCorestrict` is `π ⊗ σ`. -/
@[simp]
theorem Hom.tensorMapOfCorestrict_toLinearMap
    (π : letI := Corestrict (M := M) f.toCoalgHom; Hom R D M V)
    (σ : letI := Corestrict (M := N) f.toCoalgHom; Hom R D N W) :
    letI := Corestrict (M := M ⊗[R] N) f.toCoalgHom
    letI := Corestrict (M := M) f.toCoalgHom
    letI := Corestrict (M := N) f.toCoalgHom
    (π.tensorMapOfCorestrict σ).toLinearMap = TensorProduct.map π.toLinearMap σ.toLinearMap :=
  (rfl)

/-- The morphism `TauCeti.Comodule.Hom.tensorMapOfCorestrict` acts as `π ⊗ σ`. -/
@[simp]
theorem Hom.tensorMapOfCorestrict_apply
    (π : letI := Corestrict (M := M) f.toCoalgHom; Hom R D M V)
    (σ : letI := Corestrict (M := N) f.toCoalgHom; Hom R D N W) (x : M ⊗[R] N) :
    letI := Corestrict (M := M) f.toCoalgHom
    letI := Corestrict (M := N) f.toCoalgHom
    π.tensorMapOfCorestrict σ x = TensorProduct.map π.toLinearMap σ.toLinearMap x :=
  (rfl)

/-- Let `M` and `N` be comodules over `C`, corestricted along `f : C → D`. For morphisms `π : V → M`
and `σ : W → N` of comodules over `D`, this is the morphism `π ⊗ σ : V ⊗ W → M ⊗ N` into the
corestriction of the tensor product over `C`. -/
def Hom.tensorMapToCorestrict (π : letI := Corestrict (M := M) f.toCoalgHom; Hom R D V M)
    (σ : letI := Corestrict (M := N) f.toCoalgHom; Hom R D W N) :
    letI := Corestrict (M := M ⊗[R] N) f.toCoalgHom
    Hom R D (V ⊗[R] W) (M ⊗[R] N) :=
  letI := Corestrict (M := M) f.toCoalgHom
  letI := Corestrict (M := N) f.toCoalgHom
  @Hom.mk _ _ _ _ _ _ _ _ _ _ _ _ _ (Corestrict (M := M ⊗[R] N) f.toCoalgHom)
    (TensorProduct.map π.toLinearMap σ.toLinearMap) <| by
      rw [f.corestrict_tensor]
      simpa only [Hom.tensorMap_toLinearMap] using (Hom.tensorMap π σ).map_coact

/-- The linear map of `TauCeti.Comodule.Hom.tensorMapToCorestrict` is `π ⊗ σ`. -/
@[simp]
theorem Hom.tensorMapToCorestrict_toLinearMap
    (π : letI := Corestrict (M := M) f.toCoalgHom; Hom R D V M)
    (σ : letI := Corestrict (M := N) f.toCoalgHom; Hom R D W N) :
    letI := Corestrict (M := M ⊗[R] N) f.toCoalgHom
    letI := Corestrict (M := M) f.toCoalgHom
    letI := Corestrict (M := N) f.toCoalgHom
    (π.tensorMapToCorestrict σ).toLinearMap = TensorProduct.map π.toLinearMap σ.toLinearMap :=
  (rfl)

/-- The morphism `TauCeti.Comodule.Hom.tensorMapToCorestrict` acts as `π ⊗ σ`. -/
@[simp]
theorem Hom.tensorMapToCorestrict_apply
    (π : letI := Corestrict (M := M) f.toCoalgHom; Hom R D V M)
    (σ : letI := Corestrict (M := N) f.toCoalgHom; Hom R D W N) (x : V ⊗[R] W) :
    letI := Corestrict (M := M) f.toCoalgHom
    letI := Corestrict (M := N) f.toCoalgHom
    letI := Corestrict (M := M ⊗[R] N) f.toCoalgHom
    π.tensorMapToCorestrict σ x = TensorProduct.map π.toLinearMap σ.toLinearMap x :=
  (rfl)

variable (N)

/-- Let `π : M → V` be a morphism of comodules over `D`, where `M` is a comodule over `C`,
corestricted along `f : C → D`. For a comodule `N` over `C`, this is the morphism
`π ⊗ N : M ⊗ N → V ⊗ N` out of the corestriction of the tensor product over `C`. -/
def Hom.rTensorCorestrict
    (π : letI := Corestrict (M := M) f.toCoalgHom; Hom R D M V) :
    letI := Corestrict (M := M ⊗[R] N) f.toCoalgHom
    letI := Corestrict (M := N) f.toCoalgHom
    Hom R D (M ⊗[R] N) (V ⊗[R] N) :=
  letI := Corestrict (M := N) f.toCoalgHom
  π.tensorMapOfCorestrict (Hom.id R D N)

/-- The linear map of `TauCeti.Comodule.Hom.rTensorCorestrict` is `π ⊗ N`. -/
@[simp]
theorem Hom.rTensorCorestrict_toLinearMap
    (π : letI := Corestrict (M := M) f.toCoalgHom; Hom R D M V) :
    letI := Corestrict (M := M ⊗[R] N) f.toCoalgHom
    letI := Corestrict (M := N) f.toCoalgHom
    letI := Corestrict (M := M) f.toCoalgHom
    (π.rTensorCorestrict N).toLinearMap = π.toLinearMap.rTensor N :=
  (rfl)

/-- The morphism `TauCeti.Comodule.Hom.rTensorCorestrict` acts as `π ⊗ N`. -/
@[simp]
theorem Hom.rTensorCorestrict_apply
    (π : letI := Corestrict (M := M) f.toCoalgHom; Hom R D M V) (x : M ⊗[R] N) :
    letI := Corestrict (M := M) f.toCoalgHom
    π.rTensorCorestrict N x = π.toLinearMap.rTensor N x :=
  (rfl)

end Hom

end TauCeti.Comodule
