/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict

/-!
# External tensor products of comodules

For a right `B`-comodule `M` and a right `C`-comodule `N`, the external tensor product is
a right `B ⊗[R] C`-comodule with coaction
`m ⊗ n ↦ (m₀ ⊗ n₀) ⊗ (m₁ ⊗ n₁)`.
No multiplication on either coefficient coalgebra is required. Tensor products of comodule
morphisms intertwine these coactions. Corestriction along a coalgebra map `B ⊗[R] C → D`
therefore gives `D`-coactions natural in both variables. Corestricting the two factors is
corestricting the external tensor product along the tensor product of the coalgebra maps
(`TauCeti.Comodule.externalTensor_corestrict`).

The comodule structure is not a global instance, since the tensor-product carrier can carry
other coactions.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2.

The coassociativity proof adapts the tensor shuffle in Mathlib's tensor-product coalgebra
(`Mathlib.RingTheory.Coalgebra.TensorProduct`, Amelia Livingston and Andrew Yang).
-/

public section

open scoped TensorProduct
open TensorProduct

namespace TauCeti.Comodule

universe u v w x y

variable {R : Type u} [CommSemiring R]
variable {B : Type v} {C : Type w}
variable [AddCommMonoid B] [Module R B] [Coalgebra R B]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {M : Type x} {N : Type y}
variable [AddCommMonoid M] [Module R M] [Comodule R B M]
variable [AddCommMonoid N] [Module R N] [Comodule R C N]

/-- The external coaction on the tensor product of comodules over two coalgebras. -/
noncomputable def externalCoact : M ⊗[R] N →ₗ[R] (M ⊗[R] N) ⊗[R] (B ⊗[R] C) :=
  (tensorTensorTensorComm R M B N C).toLinearMap ∘ₗ
    map (coact (R := R) (C := B) (M := M)) (coact (R := R) (C := C) (M := N))

/-- The external coaction applies each coaction and shuffles the middle two factors. -/
theorem externalCoact_def :
    externalCoact (R := R) (B := B) (C := C) (M := M) (N := N) =
      (tensorTensorTensorComm R M B N C).toLinearMap ∘ₗ
        map (coact (R := R) (C := B) (M := M)) (coact (R := R) (C := C) (M := N)) :=
  (rfl)

/-- The external coaction of a simple tensor. -/
@[simp]
theorem externalCoact_tmul (m : M) (n : N) :
    externalCoact (R := R) (B := B) (C := C) (m ⊗ₜ[R] n) =
      tensorTensorTensorComm R M B N C
        (coact (R := R) (C := B) m ⊗ₜ[R] coact (R := R) (C := C) n) :=
  (rfl)

/-- Coassociativity of the external coaction. -/
theorem externalCoact_coassoc :
    TensorProduct.assoc R (M ⊗[R] N) (B ⊗[R] C) (B ⊗[R] C) ∘ₗ
        (externalCoact (R := R) (B := B) (C := C) (M := M) (N := N)).rTensor
          (B ⊗[R] C) ∘ₗ externalCoact (R := R) (B := B) (C := C) =
      Coalgebra.comul.lTensor (M ⊗[R] N) ∘ₗ
        externalCoact (R := R) (B := B) (C := C) := by
  refine TensorProduct.ext' fun m n ↦ ?_
  simp only [LinearMap.comp_apply, externalCoact_tmul]
  rw [externalCoact_def, TensorProduct.comul_def,
    AlgebraTensorModule.tensorTensorTensorComm_eq, AlgebraTensorModule.map_eq]
  exact assoc_rTensor_comp_map_tensorTensorTensorComm_tmul (coassoc_apply m) (coassoc_apply n)

/-- Applying the tensor-product counit to the external coaction recovers the vector. -/
theorem externalCoact_counit :
    Coalgebra.counit.lTensor (M ⊗[R] N) ∘ₗ
        externalCoact (R := R) (B := B) (C := C) =
      (TensorProduct.mk R (M ⊗[R] N) R).flip 1 := by
  let F := map (LinearMap.id : M ⊗[R] N →ₗ[R] M ⊗[R] N)
      (TensorProduct.rid R R).toLinearMap ∘ₗ
    (tensorTensorTensorComm R M R N R).toLinearMap
  refine TensorProduct.ext' fun m n ↦ ?_
  simp only [LinearMap.comp_apply, externalCoact_tmul, LinearMap.flip_apply,
    TensorProduct.mk_apply]
  calc
    _ = F (Coalgebra.counit.lTensor M (coact (R := R) (C := B) m) ⊗ₜ[R]
        Coalgebra.counit.lTensor N (coact (R := R) (C := C) n)) := by
      induction coact (R := R) (C := B) m using TensorProduct.inductionOn with
      | add p q hp hq => simp only [add_tmul, map_add, hp, hq]
      | tmul m b =>
        induction coact (R := R) (C := C) n using TensorProduct.inductionOn with
        | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
        | tmul n c => simp [F]
    _ = _ := by simp [F]

/-- Applying the counit of the second coalgebra to the external coaction recovers the coaction of
the first comodule. -/
theorem rTensor_coact_eq_lTensor_counit_externalCoact (v : M ⊗[R] N) :
    (coact (R := R) (C := B) (M := M)).rTensor N v =
      TensorProduct.rightComm R M N B ((TensorProduct.rid R B ∘ₗ
        (Coalgebra.counit (R := R) (A := C)).lTensor B).lTensor (M ⊗[R] N)
          (externalCoact (R := R) (B := B) (C := C) v)) := by
  have key : (TensorProduct.rightComm R M N B).toLinearMap ∘ₗ (TensorProduct.rid R B ∘ₗ
      (Coalgebra.counit (R := R) (A := C)).lTensor B).lTensor (M ⊗[R] N) ∘ₗ
        (tensorTensorTensorComm R M B N C).toLinearMap =
      map LinearMap.id (TensorProduct.rid R N ∘ₗ
        (Coalgebra.counit (R := R) (A := C)).lTensor N) :=
    ext_fourfold' fun m b n c ↦ by simp [tmul_smul, smul_tmul']
  induction v with
  | add v v' h h' => simp only [map_add, h, h']
  | tmul m n =>
    simpa using (LinearMap.congr_fun key
      (coact (R := R) (C := B) m ⊗ₜ[R] coact (R := R) (C := C) n)).symm

/-- Applying the counit of the first coalgebra to the external coaction recovers the coaction of
the second comodule. -/
theorem lTensor_coact_eq_lTensor_counit_externalCoact (v : M ⊗[R] N) :
    (coact (R := R) (C := C) (M := N)).lTensor M v =
      TensorProduct.assoc R M N C ((TensorProduct.lid R C ∘ₗ
        (Coalgebra.counit (R := R) (A := B)).rTensor C).lTensor (M ⊗[R] N)
          (externalCoact (R := R) (B := B) (C := C) v)) := by
  have key : (TensorProduct.assoc R M N C).toLinearMap ∘ₗ (TensorProduct.lid R C ∘ₗ
      (Coalgebra.counit (R := R) (A := B)).rTensor C).lTensor (M ⊗[R] N) ∘ₗ
        (tensorTensorTensorComm R M B N C).toLinearMap =
      map (TensorProduct.rid R M ∘ₗ (Coalgebra.counit (R := R) (A := B)).lTensor M)
        LinearMap.id :=
    ext_fourfold' fun m b n c ↦ by simp [tmul_smul, smul_tmul']
  induction v with
  | add v v' h h' => simp only [map_add, h, h']
  | tmul m n =>
    simpa using (LinearMap.congr_fun key
      (coact (R := R) (C := B) m ⊗ₜ[R] coact (R := R) (C := C) n)).symm

/-- The external tensor product as a comodule over the tensor-product coalgebra. -/
@[instance_reducible]
noncomputable def externalTensor : Comodule R (B ⊗[R] C) (M ⊗[R] N) where
  coact := externalCoact
  coassoc := externalCoact_coassoc
  lTensor_counit_comp_coact := externalCoact_counit

/-- The coaction of the external tensor product. -/
@[simp]
theorem externalTensor_coact :
    (externalTensor (R := R) (B := B) (C := C) (M := M) (N := N)).coact =
      externalCoact (R := R) (B := B) (C := C) :=
  (rfl)

/-- The external product of two regular comodules is the regular tensor-product comodule. -/
@[simp]
theorem externalCoact_regular :
    externalCoact (R := R) (B := B) (C := C) (M := B) (N := C) =
      Coalgebra.comul := by
  simp only [externalCoact_def, TensorProduct.comul_def,
    AlgebraTensorModule.tensorTensorTensorComm_eq, AlgebraTensorModule.map_eq, instSelf_coact]

variable {M' N' : Type*}
variable [AddCommMonoid M'] [Module R M'] [Comodule R B M']
variable [AddCommMonoid N'] [Module R N'] [Comodule R C N']

/-- External tensor coactions are natural in both comodule morphisms. -/
theorem externalCoact_natural (f : Hom R B M M') (g : Hom R C N N') :
    (map f.toLinearMap g.toLinearMap).rTensor (B ⊗[R] C) ∘ₗ
        externalCoact (R := R) (B := B) (C := C) =
      externalCoact (R := R) (B := B) (C := C) ∘ₗ map f.toLinearMap g.toLinearMap := by
  rw [externalCoact_def, externalCoact_def]
  rw [← LinearMap.comp_assoc, LinearMap.rTensor_map_comp_tensorTensorTensorComm,
    LinearMap.comp_assoc, ← map_comp]
  simp only [LinearMap.rTensor_def]
  rw [f.map_coact, g.map_coact, map_comp, LinearMap.comp_assoc]

attribute [local instance] externalTensor

/-- The tensor product of morphisms between external tensor products. -/
noncomputable def Hom.externalTensorMap (f : Hom R B M M') (g : Hom R C N N') :
    letI := externalTensor (R := R) (B := B) (C := C) (M := M) (N := N)
    letI := externalTensor (R := R) (B := B) (C := C) (M := M') (N := N')
    Hom R (B ⊗[R] C) (M ⊗[R] N) (M' ⊗[R] N') :=
  letI := externalTensor (R := R) (B := B) (C := C) (M := M) (N := N)
  letI := externalTensor (R := R) (B := B) (C := C) (M := M') (N := N')
  { toLinearMap := map f.toLinearMap g.toLinearMap
    map_coact := externalCoact_natural f g }

/-- The underlying linear map of the external tensor product of morphisms. -/
@[simp]
theorem Hom.externalTensorMap_toLinearMap (f : Hom R B M M') (g : Hom R C N N') :
    (f.externalTensorMap g).toLinearMap = map f.toLinearMap g.toLinearMap :=
  (rfl)

/-- The external tensor product of morphisms acts by the ordinary tensor-product map. -/
@[simp]
theorem Hom.externalTensorMap_apply (f : Hom R B M M') (g : Hom R C N N')
    (z : M ⊗[R] N) :
    f.externalTensorMap g z = map f.toLinearMap g.toLinearMap z :=
  LinearMap.congr_fun (Hom.externalTensorMap_toLinearMap f g) z

/-- Corestricting both factors of an external tensor product along coalgebra maps `f` and `g` is
corestricting the external tensor product along `f ⊗ g`. -/
theorem externalTensor_corestrict {B' C' : Type*} [AddCommMonoid B'] [Module R B'] [Coalgebra R B']
    [AddCommMonoid C'] [Module R C'] [Coalgebra R C'] (f : B →ₗc[R] B') (g : C →ₗc[R] C') :
    (letI : Comodule R B' M := Corestrict f
     letI : Comodule R C' N := Corestrict g
     externalTensor (R := R) (B := B') (C := C') (M := M) (N := N)) =
      Corestrict (C := B ⊗[R] C) (Coalgebra.TensorProduct.map f g) := by
  let : Comodule R B' M := Corestrict f
  let : Comodule R C' N := Corestrict g
  apply Comodule.ext
  refine TensorProduct.ext' fun m n ↦ ?_
  have hfg : (Coalgebra.TensorProduct.map f g).toLinearMap = map f.toLinearMap g.toLinearMap := by
    simp only [CoalgHom.toLinearMap_eq_ofClass, Coalgebra.TensorProduct.map_toLinearMap,
      AlgebraTensorModule.map_eq]
  have h := LinearMap.congr_fun (LinearMap.lTensor_map_comp_tensorTensorTensorComm
    (M := M) (P := N) f.toLinearMap g.toLinearMap)
    (coact (R := R) (C := B) m ⊗ₜ[R] coact (R := R) (C := C) n)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_def,
    TensorProduct.map_tmul, externalTensor_coact, externalCoact_tmul, corestrict_coact_apply,
    hfg] using h.symm

end TauCeti.Comodule
