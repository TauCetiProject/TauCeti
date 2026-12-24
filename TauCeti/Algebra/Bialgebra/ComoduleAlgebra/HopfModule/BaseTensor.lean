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

A second action on `M` that commutes with the action of `A` passes to `M ⊗[A] N`. For a comodule
algebra `A'` over `A`, this gives the base change `A' ⊗[A] N` of a relative Hopf module, the
pullback of an equivariant module along the equivariant map `Spec A' → Spec A`.

## Main definitions

* `TauCeti.IsRelativeHopfModule.baseTensorCoact`: the diagonal coaction on `M ⊗[A] N`.
* `TauCeti.IsRelativeHopfModule.baseTensor`: the comodule structure on `M ⊗[A] N`.
* `TauCeti.IsRelativeHopfModule.tensorToBaseTensor`: the surjection `M ⊗[R] N → M ⊗[A] N` as a
  morphism of comodules.
* `TauCeti.IsRelativeHopfModule.baseTensorMap`, `TauCeti.IsRelativeHopfModule.baseTensorAssoc`,
  `TauCeti.IsRelativeHopfModule.baseTensorLid`, `TauCeti.IsRelativeHopfModule.baseTensorRid`,
  `TauCeti.IsRelativeHopfModule.baseTensorComm`: the tensor product of morphisms and the structure
  isomorphisms, as morphisms of comodules.
* `TauCeti.IsRelativeHopfModule.isRelativeHopfModule_restrictScalars`: restriction of scalars.
* `TauCeti.IsRelativeHopfModule.baseTensorCancelBaseChange`,
  `TauCeti.IsRelativeHopfModule.baseTensorCancelFree`: transitivity of the base change, and the
  base change of a free module `A ⊗[R] V`.

## Main results

* `TauCeti.IsRelativeHopfModule.isRelativeHopfModule_baseTensor`: `M ⊗[A] N` is a relative Hopf
  module.
* `TauCeti.IsRelativeHopfModule.isRelativeHopfModule_baseChange`: the base change `A' ⊗[A] N` is
  a relative Hopf module over `A'`.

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

/-- An action on the first factor that commutes with `A` is an action on the tensor product. -/
private theorem combine_tensorSMul_left {B : Type*} [Semiring B] [Algebra R B] [Module B M]
    [IsScalarTower R B M] [SMulCommClass A B M] (x : B ⊗[R] H) (y : M ⊗[R] H) (z : N ⊗[R] H) :
    combine R H A M N (tensorSMul R H B M x y ⊗ₜ z) =
      tensorSMul R H B (M ⊗[A] N) x (combine R H A M N (y ⊗ₜ z)) := by
  have h : combine R H A M N ∘ₗ (TensorProduct.lift (tensorSMul R H B M)).rTensor (N ⊗[R] H) =
      TensorProduct.lift (tensorSMul R H B (M ⊗[A] N)) ∘ₗ (combine R H A M N).lTensor (B ⊗[R] H) ∘ₗ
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

/-- Over the base semiring `R`, `combine` is `tensorCombine`. -/
private theorem combine_self :
    combine R H R M N = (tensorCombine : _ →ₗ[R] (M ⊗[R] N) ⊗[R] H) := by
  have h : mapOfCompatibleSMul R R R M N = LinearMap.id := TensorProduct.ext' fun _ _ ↦ by simp
  rw [combine, h, LinearMap.rTensor_id, LinearMap.id_comp]

/-- The cancellation `M ⊗[B] (B ⊗[S] N) → M ⊗[S] N` turns two applications of `combine` into an
action on the first factor followed by one application of `combine`. -/
private theorem combine_cancelBaseChange {S B : Type*} [CommSemiring S] [Algebra R S]
    [CommSemiring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    [Module B M] [IsScalarTower R B M] [Module S M] [IsScalarTower R S M] [IsScalarTower S B M]
    [Module S N] [IsScalarTower R S N]
    (x : B ⊗[R] H) (y : M ⊗[R] H) (z : N ⊗[R] H) :
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange S B B M N).toLinearMap
        |>.restrictScalars R).rTensor H
        (combine R H B M (B ⊗[S] N) (y ⊗ₜ combine R H S B N (x ⊗ₜ z))) =
      combine R H S M N (tensorSMul R H B M x y ⊗ₜ z) := by
  have h : ((TensorProduct.AlgebraTensorModule.cancelBaseChange S B B M N).toLinearMap
        |>.restrictScalars R).rTensor H ∘ₗ combine R H B M (B ⊗[S] N) ∘ₗ
        (combine R H S B N).lTensor (M ⊗[R] H) ∘ₗ
        (TensorProduct.leftComm R _ _ _).toLinearMap =
      combine R H S M N ∘ₗ (TensorProduct.lift (tensorSMul R H B M)).rTensor (N ⊗[R] H) ∘ₗ
        (TensorProduct.assoc R _ _ _).symm.toLinearMap := by
    ext b h m h₁ n h₂
    simp [mul_assoc, mul_left_comm]
  exact LinearMap.congr_fun h (x ⊗ₜ (y ⊗ₜ z))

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

variable (R H A M N) in
/-- **A second action on the first factor.** If `M` is also a relative Hopf module over a comodule
algebra `B` whose action commutes with that of `A`, then `M ⊗[A] N` is a relative Hopf module
over `B`. -/
theorem isRelativeHopfModule_baseTensor_left (B : Type*) [Semiring B] [Algebra R B]
    [ComoduleAlgebra R H B] [Module B M] [IsScalarTower R B M] [SMulCommClass A B M]
    [IsRelativeHopfModule R H B M] :
    letI := baseTensor R H A M N
    IsRelativeHopfModule R H B (M ⊗[A] N) where
  coact_smul b z := by
    induction z with
    | add z w hz hw => simp only [smul_add, map_add, TensorProduct.tmul_add, hz, hw]
    | tmul m n =>
      rw [TensorProduct.smul_tmul', Comodule.tensorCoact_tmul, baseTensor_coact,
        baseTensorCoact_tmul_eq_combine, baseTensorCoact_tmul_eq_combine, coact_smul_eq_tensorSMul,
        combine_tensorSMul_left, rTensor_lsmul_tensorCombine_tmul]

variable (R H A M N) in
/-- **The tensor product over `A` of two relative Hopf modules is a relative Hopf module.** -/
theorem isRelativeHopfModule_baseTensor :
    letI := baseTensor R H A M N
    IsRelativeHopfModule R H A (M ⊗[A] N) :=
  isRelativeHopfModule_baseTensor_left R H A M N A

section Map

variable [AddCommMonoid M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
  [Comodule R H M'] [IsRelativeHopfModule R H A M'] [AddCommMonoid N'] [Module R N']
  [Module A N'] [IsScalarTower R A N'] [Comodule R H N'] [IsRelativeHopfModule R H A N']

omit [ComoduleAlgebra R H A] [IsRelativeHopfModule R H A M] [IsRelativeHopfModule R H A M'] in
/-- The compatibility with the coactions, for the `A`-linear map of a morphism of comodules. -/
private theorem coact_apply_of_toLinearMap_eq (f : M →ₗ[A] M') (φ : Comodule.Hom R H M M')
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

section BaseChange

variable (A' : Type*) [Semiring A'] [Algebra R A'] [ComoduleAlgebra R H A'] [Algebra A A']
  [IsScalarTower R A A'] [IsRelativeHopfModule R H A A']

/-- **Base change of a relative Hopf module.** Let `A'` be a comodule algebra over
`A` whose coaction is compatible with the action of `A`. Then `A' ⊗[A] N`, with the diagonal
coaction, is a relative Hopf module over `A'`. -/
theorem isRelativeHopfModule_baseChange :
    letI := baseTensor R H A A' N
    IsRelativeHopfModule R H A' (A' ⊗[A] N) :=
  isRelativeHopfModule_baseTensor_left R H A A' N A'

end BaseChange

omit [IsRelativeHopfModule R H A M] in
variable (R H A M) in
/-- **Restriction of scalars.** Let `B` be a comodule algebra over `A` whose coaction is compatible
with the action of `A`. Then a relative Hopf module over `B` is a relative Hopf module over `A`. -/
theorem isRelativeHopfModule_restrictScalars (B : Type*) [Semiring B] [Algebra R B]
    [ComoduleAlgebra R H B] [Module A B] [IsScalarTower R A B] [IsRelativeHopfModule R H A B]
    [Module B M] [IsScalarTower R B M] [IsScalarTower A B M] [IsRelativeHopfModule R H B M] :
    IsRelativeHopfModule R H A M where
  coact_smul a m := by
    -- The action of `a` is the action of `a • 1`, and the coaction of `1` is `1`.
    have h (x : A ⊗[R] H) (y : M ⊗[R] H) :
        tensorSMul R H B M (tensorSMul R H A B x 1) y = tensorSMul R H A M x y := by
      induction x with
      | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
      | tmul a h =>
        induction y with
        | add y y' hy hy' => simp only [map_add, hy, hy']
        | tmul m h' =>
          rw [Algebra.TensorProduct.one_def, tensorSMul_tmul_tmul, tensorSMul_tmul_tmul,
            tensorSMul_tmul_tmul, smul_assoc, one_smul, mul_one]
    rw [Comodule.tensorCoact_tmul, rTensor_lsmul_tensorCombine_tmul, ← one_smul B m,
      ← smul_assoc, coact_smul_eq_tensorSMul, coact_smul_eq_tensorSMul (A := A) (N := B),
      ComoduleAlgebra.coact_one, h, one_smul]

section Cancel

variable (A' : Type*) [CommSemiring A'] [Algebra R A'] [ComoduleAlgebra R H A'] [Algebra A A']
  [IsScalarTower R A A'] [IsRelativeHopfModule R H A A'] [Module A' M] [IsScalarTower R A' M]
  [IsScalarTower A A' M] [IsRelativeHopfModule R H A' M]

attribute [local instance] isRelativeHopfModule_baseChange

omit [IsRelativeHopfModule R H A M] in
variable (R H A M N) in
/-- **Base change is transitive.** The cancellation `M ⊗[A'] (A' ⊗[A] N) → M ⊗[A] N`,
`m ⊗ (a ⊗ n) ↦ a • m ⊗ n`, is a morphism of comodules. -/
noncomputable def baseTensorCancelBaseChange :
    haveI := isRelativeHopfModule_restrictScalars R H A M A'
    Comodule.Hom R H (M ⊗[A'] (A' ⊗[A] N)) (M ⊗[A] N) :=
  haveI := isRelativeHopfModule_restrictScalars R H A M A'
  { toLinearMap :=
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A A' A' M N).toLinearMap.restrictScalars R
    map_coact := map_coact_of_tmul _ fun m w ↦ by
      induction w with
      | add z w hz hw => simp only [TensorProduct.tmul_add, map_add, hz, hw]
      | tmul a n =>
        rw [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, baseTensor_coact,
          baseTensor_coact, baseTensorCoact_tmul_eq_combine, baseTensorCoact_tmul_eq_combine,
          coact_smul_eq_tensorSMul, combine_cancelBaseChange] }

omit [IsRelativeHopfModule R H A M] in
@[simp]
theorem baseTensorCancelBaseChange_toLinearMap :
    (baseTensorCancelBaseChange R H A M N A').toLinearMap =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A A' A' M N).toLinearMap.restrictScalars
        R :=
  (rfl)

omit [IsRelativeHopfModule R H A M] in
@[simp]
theorem baseTensorCancelBaseChange_apply (z : M ⊗[A'] (A' ⊗[A] N)) :
    baseTensorCancelBaseChange R H A M N A' z =
      TensorProduct.AlgebraTensorModule.cancelBaseChange A A' A' M N z :=
  (rfl)

end Cancel

section Free

variable (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V]

-- The diagonal coaction on a tensor product is not a global instance; see `Comodule.tensor`.
attribute [local instance] Comodule.tensor IsRelativeHopfModule.tensor

variable (R H A M) in
/-- **Base change of a free relative Hopf module.** For a comodule `V`, the cancellation
`M ⊗[A] (A ⊗[R] V) → M ⊗[R] V`, `m ⊗ (a ⊗ v) ↦ a • m ⊗ v`, is a morphism of comodules. -/
noncomputable def baseTensorCancelFree :
    Comodule.Hom R H (M ⊗[A] (A ⊗[R] V)) (M ⊗[R] V) where
  toLinearMap :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A A M V).toLinearMap.restrictScalars R
  map_coact := map_coact_of_tmul _ fun m w ↦ by
    induction w with
    | add z w hz hw => simp only [TensorProduct.tmul_add, map_add, hz, hw]
    | tmul a v =>
      have h (x : A ⊗[R] H) (y : M ⊗[R] H) (z : V ⊗[R] H) :
          ((TensorProduct.AlgebraTensorModule.cancelBaseChange R A A M V).toLinearMap
              |>.restrictScalars R).rTensor H
              (combine R H A M (A ⊗[R] V) (y ⊗ₜ tensorCombine (x ⊗ₜ z))) =
            tensorCombine (tensorSMul R H A M x y ⊗ₜ z) := by
        simpa only [combine_self] using combine_cancelBaseChange (S := R) (N := V) x y z
      rw [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
      simp only [Comodule.tensor_coact, Comodule.tensorCoact_tmul]
      rw [coact_smul_eq_tensorSMul, h]

@[simp]
theorem baseTensorCancelFree_toLinearMap : (baseTensorCancelFree R H A M V).toLinearMap =
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A A M V).toLinearMap.restrictScalars R :=
  (rfl)

@[simp]
theorem baseTensorCancelFree_apply (z : M ⊗[A] (A ⊗[R] V)) :
    baseTensorCancelFree R H A M V z =
      TensorProduct.AlgebraTensorModule.cancelBaseChange R A A M V z :=
  (rfl)

end Free

end TauCeti.IsRelativeHopfModule
