/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Coalgebra.Comodule.OfSurjective

/-!
# The tensor product of relative Hopf modules over the comodule algebra

Let `H` be a commutative bialgebra and let `A` be a commutative right `H`-comodule algebra. This
file gives the tensor product `M ⊗[A] N` of two relative Hopf modules the diagonal coaction

`m ⊗ n ↦ ∑ (m₀ ⊗ n₀) ⊗ m₁ n₁`,

and proves that the result is again a relative Hopf module over `A`. Geometrically, this is the
tensor product of two quasi-coherent modules on `Spec A` that are equivariant for `Spec H`.

The coaction is the one of the comodule `M ⊗[R] N` (`TauCeti.Comodule.tensor`), which descends along
the surjection `M ⊗[R] N → M ⊗[A] N`. The comodule laws follow from the surjection.

The associator, the two unit isomorphisms and the symmetry of `A`-modules are morphisms of
comodules, and so is the tensor product of two `A`-linear morphisms of comodules. The unit is `A`
with its own coaction.

## Main definitions

* `TauCeti.IsRelativeHopfModule.baseTensorCoact`: the diagonal coaction on `M ⊗[A] N`.
* `TauCeti.IsRelativeHopfModule.baseTensor`: the comodule structure on `M ⊗[A] N`.
* `TauCeti.IsRelativeHopfModule.tensorToBaseTensor`: the surjection `M ⊗[R] N → M ⊗[A] N` as a
  morphism of comodules.
* `TauCeti.IsRelativeHopfModule.baseTensorMap`, `TauCeti.IsRelativeHopfModule.baseTensorAssoc`,
  `TauCeti.IsRelativeHopfModule.baseTensorLid`, `TauCeti.IsRelativeHopfModule.baseTensorRid`,
  `TauCeti.IsRelativeHopfModule.baseTensorComm`: the tensor product of morphisms and the structure
  isomorphisms, as morphisms of comodules.

## Main results

* `TauCeti.IsRelativeHopfModule.isRelativeHopfModule_baseTensor`: `M ⊗[A] N` is a relative Hopf
  module.
* `TauCeti.IsRelativeHopfModule.coact_apply_of_toLinearMap_eq`: an `A`-linear map which underlies a
  morphism of comodules commutes with the coactions.

## References

* P. Deligne, *Catégories tannakiennes*, The Grothendieck Festschrift II, 1990, §1.7, for the tensor
  product of representations of a groupoid.
-/

public section

open scoped TensorProduct
open TensorProduct (mapOfCompatibleSMul)

namespace TauCeti.IsRelativeHopfModule

open Comodule (coact tensorCombine tensorCoact)

section Combine

variable {R H A M N P M' N' : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]
  [AddCommMonoid P] [Module R P] [Module A P] [IsScalarTower R A P]
  [AddCommMonoid M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
  [AddCommMonoid N'] [Module R N'] [Module A N'] [IsScalarTower R A N']

variable (R H A M N) in
/-- The map `(m ⊗ h) ⊗ (n ⊗ h') ↦ (m ⊗ n) ⊗ h h'` with values in `(M ⊗[A] N) ⊗[R] H`. -/
private noncomputable abbrev combine : (M ⊗[R] H) ⊗[R] (N ⊗[R] H) →ₗ[R] (M ⊗[A] N) ⊗[R] H :=
  (mapOfCompatibleSMul A R R M N).rTensor H ∘ₗ tensorCombine

/-- The action on the first factor is the action on the tensor product. -/
private theorem combine_tensorSMul_left (x : A ⊗[R] H) (y : M ⊗[R] H) (z : N ⊗[R] H) :
    combine R H A M N (tensorSMul R H A M x y ⊗ₜ z) =
      tensorSMul R H A (M ⊗[A] N) x (combine R H A M N (y ⊗ₜ z)) := by
  have h : combine R H A M N ∘ₗ (TensorProduct.lift (tensorSMul R H A M)).rTensor (N ⊗[R] H) =
      TensorProduct.lift (tensorSMul R H A (M ⊗[A] N)) ∘ₗ (combine R H A M N).lTensor (A ⊗[R] H) ∘ₗ
        (TensorProduct.assoc R _ _ _).toLinearMap := by
    ext a h m h' n h''
    simp [TensorProduct.smul_tmul', mul_assoc]
  exact LinearMap.congr_fun h ((x ⊗ₜ y) ⊗ₜ z)

/-- The action on the second factor is the action on the tensor product. -/
private theorem combine_tensorSMul_right (x : A ⊗[R] H) (y : M ⊗[R] H) (z : N ⊗[R] H) :
    combine R H A M N (y ⊗ₜ tensorSMul R H A N x z) =
      tensorSMul R H A (M ⊗[A] N) x (combine R H A M N (y ⊗ₜ z)) := by
  have h : combine R H A M N ∘ₗ (TensorProduct.lift (tensorSMul R H A N)).lTensor (M ⊗[R] H) ∘ₗ
        (TensorProduct.leftComm R _ _ _).toLinearMap =
      TensorProduct.lift (tensorSMul R H A (M ⊗[A] N)) ∘ₗ
        (combine R H A M N).lTensor (A ⊗[R] H) := by
    ext a h m h' n h''
    simp [mul_left_comm]
  exact LinearMap.congr_fun h (x ⊗ₜ (y ⊗ₜ z))

private theorem combine_map (f : M →ₗ[A] M') (g : N →ₗ[A] N') (y : M ⊗[R] H) (z : N ⊗[R] H) :
    ((TensorProduct.map f g).restrictScalars R).rTensor H (combine R H A M N (y ⊗ₜ z)) =
      combine R H A M' N'
        ((f.restrictScalars R).rTensor H y ⊗ₜ (g.restrictScalars R).rTensor H z) := by
  have h : ((TensorProduct.map f g).restrictScalars R).rTensor H ∘ₗ combine R H A M N =
      combine R H A M' N' ∘ₗ
        TensorProduct.map ((f.restrictScalars R).rTensor H) ((g.restrictScalars R).rTensor H) :=
    TensorProduct.ext_fourfold' fun _ _ _ _ ↦ by simp
  exact LinearMap.congr_fun h (y ⊗ₜ z)

private theorem combine_comm (y : M ⊗[R] H) (z : N ⊗[R] H) :
    ((TensorProduct.comm A M N).toLinearMap.restrictScalars R).rTensor H
        (combine R H A M N (y ⊗ₜ z)) = combine R H A N M (z ⊗ₜ y) := by
  have h : ((TensorProduct.comm A M N).toLinearMap.restrictScalars R).rTensor H ∘ₗ
      combine R H A M N = combine R H A N M ∘ₗ (TensorProduct.comm R _ _).toLinearMap :=
    TensorProduct.ext_fourfold' fun _ _ _ _ ↦ by simp [mul_comm]
  exact LinearMap.congr_fun h (y ⊗ₜ z)

private theorem combine_lid (x : A ⊗[R] H) (z : N ⊗[R] H) :
    ((TensorProduct.lid A N).toLinearMap.restrictScalars R).rTensor H
        (combine R H A A N (x ⊗ₜ z)) = tensorSMul R H A N x z := by
  have h : ((TensorProduct.lid A N).toLinearMap.restrictScalars R).rTensor H ∘ₗ
      combine R H A A N = TensorProduct.lift (tensorSMul R H A N) :=
    TensorProduct.ext_fourfold' fun _ _ _ _ ↦ by simp
  exact LinearMap.congr_fun h (x ⊗ₜ z)

private theorem combine_rid (x : A ⊗[R] H) (y : M ⊗[R] H) :
    ((TensorProduct.rid A M).toLinearMap.restrictScalars R).rTensor H
        (combine R H A M A (y ⊗ₜ x)) = tensorSMul R H A M x y := by
  have h : ((TensorProduct.rid A M).toLinearMap.restrictScalars R).rTensor H ∘ₗ
      combine R H A M A = TensorProduct.lift (tensorSMul R H A M) ∘ₗ
        (TensorProduct.comm R _ _).toLinearMap :=
    TensorProduct.ext_fourfold' fun _ _ _ _ ↦ by simp [mul_comm]
  exact LinearMap.congr_fun h (y ⊗ₜ x)

private theorem combine_assoc (x : M ⊗[R] H) (y : N ⊗[R] H) (z : P ⊗[R] H) :
    ((TensorProduct.assoc A M N P).toLinearMap.restrictScalars R).rTensor H
        (combine R H A (M ⊗[A] N) P (combine R H A M N (x ⊗ₜ y) ⊗ₜ z)) =
      combine R H A M (N ⊗[A] P) (x ⊗ₜ combine R H A N P (y ⊗ₜ z)) := by
  have h : ((TensorProduct.assoc A M N P).toLinearMap.restrictScalars R).rTensor H ∘ₗ
        combine R H A (M ⊗[A] N) P ∘ₗ (combine R H A M N).rTensor (P ⊗[R] H) =
      combine R H A M (N ⊗[A] P) ∘ₗ (combine R H A N P).lTensor (M ⊗[R] H) ∘ₗ
        (TensorProduct.assoc R _ _ _).toLinearMap := by
    ext m h n h' p h''
    simp [mul_assoc]
  exact LinearMap.congr_fun h ((x ⊗ₜ y) ⊗ₜ z)

end Combine

variable {R H A M N P M' N' : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [CommSemiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] [Comodule R H M]
  [IsRelativeHopfModule R H A M]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]
  [IsRelativeHopfModule R H A N]

variable (R H A M N) in
/-- The diagonal coaction `m ⊗ n ↦ ∑ (m₀ ⊗ n₀) ⊗ m₁ n₁` on the tensor product over `A`. -/
noncomputable def baseTensorCoact : M ⊗[A] N →ₗ[R] (M ⊗[A] N) ⊗[R] H where
  __ := TensorProduct.liftAddHom
    { toFun := fun m ↦ ((mapOfCompatibleSMul A R R M N).rTensor H ∘ₗ
        tensorCoact (R := R) (C := H) ∘ₗ TensorProduct.mk R M N m).toAddMonoidHom
      map_zero' := AddMonoidHom.ext fun n ↦ by simp
      map_add' := fun m m' ↦ AddMonoidHom.ext fun n ↦ by simp }
    fun a m n ↦ by
      -- The coaction on `M ⊗[R] N` is balanced over `A` after the passage to `M ⊗[A] N`.
      simpa [coact_smul_eq_tensorSMul, -coact_smul] using
        (combine_tensorSMul_left (coact (R := R) (C := H) a) (coact m) (coact n)).trans
          (combine_tensorSMul_right _ _ _).symm
  map_smul' r z := by
    induction z with
    | add z w hz hw => simp_all
    | tmul m n =>
      simpa [TensorProduct.smul_tmul'] using map_smul
        ((mapOfCompatibleSMul A R R M N).rTensor H ∘ₗ tensorCoact (R := R) (C := H)) r (m ⊗ₜ[R] n)

/-- The coaction on a pure tensor. -/
@[simp]
theorem baseTensorCoact_tmul (m : M) (n : N) :
    baseTensorCoact R H A M N (m ⊗ₜ n) = (mapOfCompatibleSMul A R R M N).rTensor H
      (tensorCombine (R := R) (coact (R := R) (C := H) m ⊗ₜ coact (R := R) (C := H) n)) := by
  simp [baseTensorCoact]

/-- The coaction on `M ⊗[A] N` is the image of the coaction on `M ⊗[R] N`. -/
theorem baseTensorCoact_comp_mapOfCompatibleSMul :
    baseTensorCoact R H A M N ∘ₗ mapOfCompatibleSMul A R R M N =
      (mapOfCompatibleSMul A R R M N).rTensor H ∘ₗ tensorCoact (R := R) (C := H) :=
  TensorProduct.ext' fun _ _ ↦ by simp

attribute [local instance] Comodule.tensor

variable (R H A M N) in
/-- The comodule structure on `M ⊗[A] N` with the diagonal coaction. Like
`TauCeti.Comodule.tensor`, it is not a global instance. -/
@[expose, implicit_reducible]
noncomputable def baseTensor : Comodule R H (M ⊗[A] N) :=
  Comodule.ofSurjective (mapOfCompatibleSMul A R R M N)
    (TensorProduct.mapOfCompatibleSMul_surjective A R R M N) (baseTensorCoact R H A M N)
    baseTensorCoact_comp_mapOfCompatibleSMul.symm

attribute [local instance] baseTensor

/-- The coaction of `TauCeti.IsRelativeHopfModule.baseTensor` is the diagonal coaction. -/
@[simp]
theorem baseTensor_coact :
    coact (R := R) (C := H) (M := M ⊗[A] N) = baseTensorCoact R H A M N :=
  rfl

variable (R H A M N) in
/-- The surjection `M ⊗[R] N → M ⊗[A] N` is a morphism of comodules. -/
noncomputable def tensorToBaseTensor : Comodule.Hom R H (M ⊗[R] N) (M ⊗[A] N) :=
  Comodule.ofSurjectiveHom _ _ _ _

@[simp]
theorem tensorToBaseTensor_toLinearMap :
    (tensorToBaseTensor R H A M N).toLinearMap = mapOfCompatibleSMul A R R M N :=
  Comodule.ofSurjectiveHom_toLinearMap _ _ _ _

@[simp]
theorem tensorToBaseTensor_apply (z : M ⊗[R] N) :
    tensorToBaseTensor R H A M N z = mapOfCompatibleSMul A R R M N z :=
  Comodule.ofSurjectiveHom_apply _ _ _ _ z

private theorem baseTensorCoact_tmul_eq_combine (m : M) (n : N) :
    baseTensorCoact R H A M N (m ⊗ₜ n) = combine R H A M N (coact m ⊗ₜ coact n) := by
  rw [baseTensorCoact_tmul, LinearMap.comp_apply]

/-- A linear map out of `M ⊗[A] N` respects the coactions if it does so on pure tensors. -/
private theorem map_coact_of_tmul {Q : Type*} [AddCommMonoid Q] [Module R Q] [Comodule R H Q]
    (g : M ⊗[A] N →ₗ[R] Q)
    (h : ∀ m n, g.rTensor H (combine R H A M N (coact m ⊗ₜ coact n)) = coact (g (m ⊗ₜ n))) :
    TensorProduct.map g LinearMap.id ∘ₗ coact (R := R) (C := H) = coact ∘ₗ g := by
  ext z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, baseTensor_coact, ← LinearMap.rTensor_def]
  induction z with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul m n => rw [baseTensorCoact_tmul_eq_combine, h]

/-- **The tensor product over `A` of two relative Hopf modules is a relative Hopf module.** -/
theorem isRelativeHopfModule_baseTensor :
    letI := baseTensor R H A M N
    IsRelativeHopfModule R H A (M ⊗[A] N) where
  coact_smul a z := by
    induction z with
    | add z w hz hw => simp only [smul_add, map_add, TensorProduct.tmul_add, hz, hw]
    | tmul m n =>
      rw [TensorProduct.smul_tmul', Comodule.tensorCoact_tmul, baseTensor_coact,
        baseTensorCoact_tmul_eq_combine, baseTensorCoact_tmul_eq_combine, coact_smul_eq_tensorSMul,
        combine_tensorSMul_left, rTensor_lsmul_tensorCombine_tmul]

section Map

variable [AddCommMonoid M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
  [Comodule R H M'] [IsRelativeHopfModule R H A M'] [AddCommMonoid N'] [Module R N']
  [Module A N'] [IsScalarTower R A N'] [Comodule R H N'] [IsRelativeHopfModule R H A N']

omit [ComoduleAlgebra R H A] [IsRelativeHopfModule R H A M] [IsRelativeHopfModule R H A M'] in
/-- The compatibility with the coactions, for the `A`-linear map of a morphism of comodules. -/
theorem coact_apply_of_toLinearMap_eq (f : M →ₗ[A] M') (φ : Comodule.Hom R H M M')
    (hf : φ.toLinearMap = f.restrictScalars R) (m : M) :
    coact (R := R) (C := H) (f m) = (f.restrictScalars R).rTensor H (coact m) := by
  rw [LinearMap.rTensor_def, ← hf, φ.map_coact_apply, ← φ.coe_toLinearMap, hf,
    LinearMap.restrictScalars_apply]

/-- **The tensor product of two morphisms.** If two `A`-linear maps `f` and `g` are the linear maps
of the morphisms of comodules `φ` and `ψ`, then `f ⊗ g` is a morphism of comodules. -/
noncomputable def baseTensorMap (f : M →ₗ[A] M') (g : N →ₗ[A] N') (φ : Comodule.Hom R H M M')
    (ψ : Comodule.Hom R H N N') (hf : φ.toLinearMap = f.restrictScalars R)
    (hg : ψ.toLinearMap = g.restrictScalars R) :
    Comodule.Hom R H (M ⊗[A] N) (M' ⊗[A] N') where
  toLinearMap := (TensorProduct.map f g).restrictScalars R
  map_coact := map_coact_of_tmul _ fun m n ↦ by
    rw [combine_map, ← coact_apply_of_toLinearMap_eq f φ hf, ← coact_apply_of_toLinearMap_eq g ψ hg,
      LinearMap.restrictScalars_apply, TensorProduct.map_tmul, baseTensor_coact,
      baseTensorCoact_tmul_eq_combine]

@[simp]
theorem baseTensorMap_toLinearMap (f : M →ₗ[A] M') (g : N →ₗ[A] N') (φ : Comodule.Hom R H M M')
    (ψ : Comodule.Hom R H N N') (hf : φ.toLinearMap = f.restrictScalars R)
    (hg : ψ.toLinearMap = g.restrictScalars R) :
    (baseTensorMap f g φ ψ hf hg).toLinearMap = (TensorProduct.map f g).restrictScalars R :=
  (rfl)

@[simp]
theorem baseTensorMap_apply (f : M →ₗ[A] M') (g : N →ₗ[A] N') (φ : Comodule.Hom R H M M')
    (ψ : Comodule.Hom R H N N') (hf : φ.toLinearMap = f.restrictScalars R)
    (hg : ψ.toLinearMap = g.restrictScalars R) (z : M ⊗[A] N) :
    baseTensorMap f g φ ψ hf hg z = TensorProduct.map f g z :=
  (rfl)

end Map

variable (R H A M N) in
/-- The symmetry of the tensor product is a morphism of comodules. -/
noncomputable def baseTensorComm : Comodule.Hom R H (M ⊗[A] N) (N ⊗[A] M) where
  toLinearMap := (TensorProduct.comm A M N).toLinearMap.restrictScalars R
  map_coact := map_coact_of_tmul _ fun m n ↦ by
    rw [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, combine_comm,
      TensorProduct.comm_tmul, baseTensor_coact, baseTensorCoact_tmul_eq_combine]

@[simp]
theorem baseTensorComm_toLinearMap : (baseTensorComm R H A M N).toLinearMap =
    (TensorProduct.comm A M N).toLinearMap.restrictScalars R :=
  (rfl)

@[simp]
theorem baseTensorComm_apply (z : M ⊗[A] N) :
    baseTensorComm R H A M N z = TensorProduct.comm A M N z :=
  (rfl)

variable (R H A N) in
/-- The left unit isomorphism is a morphism of comodules. -/
noncomputable def baseTensorLid : Comodule.Hom R H (A ⊗[A] N) N where
  toLinearMap := (TensorProduct.lid A N).toLinearMap.restrictScalars R
  map_coact := map_coact_of_tmul _ fun a n ↦ by
    rw [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, combine_lid,
      TensorProduct.lid_tmul, coact_smul_eq_tensorSMul]

@[simp]
theorem baseTensorLid_toLinearMap : (baseTensorLid R H A N).toLinearMap =
    (TensorProduct.lid A N).toLinearMap.restrictScalars R :=
  (rfl)

@[simp]
theorem baseTensorLid_apply (z : A ⊗[A] N) : baseTensorLid R H A N z = TensorProduct.lid A N z :=
  (rfl)

variable (R H A M) in
/-- The right unit isomorphism is a morphism of comodules. -/
noncomputable def baseTensorRid : Comodule.Hom R H (M ⊗[A] A) M where
  toLinearMap := (TensorProduct.rid A M).toLinearMap.restrictScalars R
  map_coact := map_coact_of_tmul _ fun m a ↦ by
    rw [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, combine_rid,
      TensorProduct.rid_tmul, coact_smul_eq_tensorSMul]

@[simp]
theorem baseTensorRid_toLinearMap : (baseTensorRid R H A M).toLinearMap =
    (TensorProduct.rid A M).toLinearMap.restrictScalars R :=
  (rfl)

@[simp]
theorem baseTensorRid_apply (z : M ⊗[A] A) : baseTensorRid R H A M z = TensorProduct.rid A M z :=
  (rfl)

section Assoc

variable [AddCommMonoid P] [Module R P] [Module A P] [IsScalarTower R A P] [Comodule R H P]
  [IsRelativeHopfModule R H A P]

attribute [local instance] isRelativeHopfModule_baseTensor

variable (R H A M N P) in
/-- The associator is a morphism of comodules. -/
noncomputable def baseTensorAssoc :
    Comodule.Hom R H ((M ⊗[A] N) ⊗[A] P) (M ⊗[A] (N ⊗[A] P)) where
  toLinearMap := (TensorProduct.assoc A M N P).toLinearMap.restrictScalars R
  map_coact := map_coact_of_tmul _ fun z p ↦ by
    induction z with
    | add z w hz hw => simp only [TensorProduct.add_tmul, map_add, hz, hw]
    | tmul m n =>
      rw [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul,
        baseTensor_coact, baseTensor_coact, baseTensorCoact_tmul_eq_combine,
        baseTensorCoact_tmul_eq_combine, baseTensor_coact, baseTensorCoact_tmul_eq_combine,
        combine_assoc]

@[simp]
theorem baseTensorAssoc_toLinearMap : (baseTensorAssoc R H A M N P).toLinearMap =
    (TensorProduct.assoc A M N P).toLinearMap.restrictScalars R :=
  (rfl)

@[simp]
theorem baseTensorAssoc_apply (z : (M ⊗[A] N) ⊗[A] P) :
    baseTensorAssoc R H A M N P z = TensorProduct.assoc A M N P z :=
  (rfl)

end Assoc

end TauCeti.IsRelativeHopfModule
