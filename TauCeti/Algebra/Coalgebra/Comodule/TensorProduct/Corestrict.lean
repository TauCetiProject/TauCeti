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
  have hf : f.toCoalgHom.toLinearMap = f.toAlgHom.toLinearMap :=
    (_root_.BialgHom.toAlgHom_toLinearMap f).symm
  apply LinearMap.ext
  intro m
  simp only [corestrictCoact_apply, trivial_coact_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, hf, AlgHom.toLinearMap_apply, map_one]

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
  have hf : f.toCoalgHom.toLinearMap = f.toAlgHom.toLinearMap :=
    (_root_.BialgHom.toAlgHom_toLinearMap f).symm
  simp only [LinearMap.comp_apply, tensorCoact_tmul, corestrict_coact, corestrictCoact_eq_lTensor,
    hf]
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

end TauCeti.Comodule
