/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Base change of linear maps between scalar extensions

Let `M` and `N` be modules over a commutative semiring `R`, and let `f : A →ₐ[R] B` be a morphism
from an `R`-algebra `A` to a commutative `R`-algebra `B`. Scalar extension of `M` is compared by
the `f`-semilinear map

```text
LinearMap.rTensor M f.toLinearMap : A ⊗[R] M → B ⊗[R] M,
```

and scalar extension of `N` by the same map with `N` in place of `M`.

An `A`-linear map `A ⊗[R] M → A ⊗[R] N` transports along these comparisons to a unique
`B`-linear map `B ⊗[R] M → B ⊗[R] N`. This file constructs that transport, `mapValue`, proves
that the transport square characterizes it, and records that it is functorial in the map and in
the value algebra, that it is additive, and that on endomorphisms it is multiplicative. It also
transports the two compatibilities needed for monoidal arguments: naturality in the modules and the
tensor comparison `(A ⊗ M) ⊗[A] (A ⊗ N) ≃ A ⊗ (M ⊗ N)`. The semilinearity, scalar-endomorphism,
polynomial-evaluation, and tensor-comparison results additionally require `A` to be commutative.

The name follows `AlgHom.mapValue`, which transports an algebra-valued point along a
morphism of value algebras; the two are compatible in
`TauCeti.Comodule.rTensor_comp_endOfPoint`.

## Main declarations

* `TauCeti.rTensor_lcoeff_one_X_smul`: extracting the coefficient of `X` inverts multiplying
  the comparison map `A ⊗[R] M → A[X] ⊗[R] M` by `X`.
* `LinearMap.mapValue`: the transported linear map, in particular the transported endomorphism.
* `LinearMap.mapValue_comp_rTensor`: the defining transport square.
* `LinearMap.eq_mapValue`: the transport square characterizes the transport.
* `LinearMap.mapValue_linearMap_comp`, `LinearMap.mapValue_linearMap_id`,
  `LinearMap.mapValue_comp`, `LinearMap.mapValue_id`: functoriality in the linear map and in the
  value algebra.
* `LinearMap.mapValue_zero`, `LinearMap.mapValue_add`, `LinearMap.mapValue_smul`: the transport is
  additive and semilinear along the map of value algebras.
* `LinearMap.mapValue_baseChange`: transport of the scalar extension of a linear map.
* `LinearMap.baseChange_comp_mapValue`: transport preserves naturality in the modules.
* `LinearMap.mapsTo_mapValue_baseChange`: if a linear map sends the scalar extension of `P` into
  that of `Q`, so does its transport.
* `Module.End.mapValue_algebraMap`: transport preserves scalar endomorphisms.
* `Module.End.mapValue_aeval`: polynomial evaluation commutes with transport.
* `Module.End.mapValue_apply_sub_mem_baseChange`: if an endomorphism is the identity on the scalar
  extension of `P` modulo that of `Q`, so is its transport.
* `Module.End.mapValueRingHom`: the transport as a ring homomorphism.
* `Module.End.mapValueGL`: the transport on general linear groups.
* `Module.End.distribBaseChange_comp_mapValue`: transport preserves the tensor
  comparison.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R A B C M N : Type*} [CommSemiring R]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

variable [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]

open Polynomial in
/-- The coefficient of `X` in `X • t`, for `t` in `A ⊗[R] M` viewed in `A[X] ⊗[R] M`, is `t`. -/
theorem rTensor_lcoeff_one_X_smul (t : A ⊗[R] M) :
    ((lcoeff A 1).restrictScalars R).rTensor M
      ((X : A[X]) • (IsScalarTower.toAlgHom R A A[X]).toLinearMap.rTensor M t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul a m => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp_all [smul_add]

end TauCeti
namespace LinearMap

open TauCeti

variable {R A B C M N : Type*} [CommSemiring R]
variable [CommSemiring B] [Algebra R B] [CommSemiring C] [Algebra R C]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

section Semiring

variable [Semiring A] [Algebra R A]

/-- Base change of a linear map between scalar extensions, for instance of an endomorphism of a
scalar extension, along a morphism `f : A →ₐ[R] B` of value algebras: the unique `B`-linear map
`B ⊗[R] M → B ⊗[R] N` compatible with `φ : A ⊗[R] M → A ⊗[R] N` along the comparison maps. -/
noncomputable def mapValue (f : A →ₐ[R] B) (φ : A ⊗[R] M →ₗ[A] A ⊗[R] N) :
    B ⊗[R] M →ₗ[B] B ⊗[R] N :=
  LinearMap.liftBaseChange B
    (LinearMap.rTensor N f.toLinearMap ∘ₗ φ.restrictScalars R ∘ₗ TensorProduct.mk R A M 1)

/-- Evaluation of a base-changed linear map on a pure tensor. -/
@[simp]
theorem mapValue_tmul (f : A →ₐ[R] B) (φ : A ⊗[R] M →ₗ[A] A ⊗[R] N) (b : B) (m : M) :
    mapValue f φ (b ⊗ₜ[R] m) = b • LinearMap.rTensor N f.toLinearMap (φ (1 ⊗ₜ[R] m)) := by
  simp [mapValue]

/-- The transport square defining base change of a linear map: transporting and then
comparing scalar extensions agrees with comparing and then applying the original
linear map. -/
theorem mapValue_comp_rTensor (f : A →ₐ[R] B) (φ : A ⊗[R] M →ₗ[A] A ⊗[R] N) :
    (mapValue f φ).restrictScalars R ∘ₗ LinearMap.rTensor M f.toLinearMap =
      LinearMap.rTensor N f.toLinearMap ∘ₗ φ.restrictScalars R := by
  refine TensorProduct.ext' fun a m ↦ ?_
  have hsmul : φ (a ⊗ₜ[R] m) = a • φ (1 ⊗ₜ[R] m) := by
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, mapValue_tmul, hsmul,
    AlgHom.rTensor_toLinearMap_apply_smul]

/-- Evaluation form of the transport square. -/
@[simp]
theorem mapValue_rTensor_apply (f : A →ₐ[R] B) (φ : A ⊗[R] M →ₗ[A] A ⊗[R] N)
    (z : A ⊗[R] M) :
    mapValue f φ (LinearMap.rTensor M f.toLinearMap z) =
      LinearMap.rTensor N f.toLinearMap (φ z) :=
  LinearMap.congr_fun (mapValue_comp_rTensor f φ) z

/-- The transport square characterizes base change of a linear map: the comparison map
generates `B ⊗[R] M` over `B`. -/
theorem eq_mapValue (f : A →ₐ[R] B) (φ : A ⊗[R] M →ₗ[A] A ⊗[R] N)
    (ψ : B ⊗[R] M →ₗ[B] B ⊗[R] N)
    (h : ψ.restrictScalars R ∘ₗ LinearMap.rTensor M f.toLinearMap =
      LinearMap.rTensor N f.toLinearMap ∘ₗ φ.restrictScalars R) :
    ψ = mapValue f φ := by
  refine LinearMap.ext_of_comp_rTensor f fun x ↦ ?_
  exact (LinearMap.congr_fun h x).trans (LinearMap.congr_fun (mapValue_comp_rTensor f φ) x).symm

/-- Base change is functorial in the linear map: it turns composition into composition. -/
@[simp]
theorem mapValue_linearMap_comp {P : Type*} [AddCommMonoid P] [Module R P] (f : A →ₐ[R] B)
    (ψ : A ⊗[R] N →ₗ[A] A ⊗[R] P) (φ : A ⊗[R] M →ₗ[A] A ⊗[R] N) :
    mapValue f (ψ ∘ₗ φ) = mapValue f ψ ∘ₗ mapValue f φ := by
  refine (eq_mapValue f (ψ ∘ₗ φ) (mapValue f ψ ∘ₗ mapValue f φ) ?_).symm
  refine LinearMap.ext fun z ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.restrictScalars_apply,
    mapValue_rTensor_apply]

/-- Base change preserves the identity linear map. -/
@[simp]
theorem mapValue_linearMap_id (f : A →ₐ[R] B) :
    mapValue f (LinearMap.id : A ⊗[R] M →ₗ[A] A ⊗[R] M) = LinearMap.id :=
  (eq_mapValue f LinearMap.id LinearMap.id rfl).symm

/-- Base change preserves the zero map. -/
@[simp]
theorem mapValue_zero (f : A →ₐ[R] B) :
    mapValue f (0 : A ⊗[R] M →ₗ[A] A ⊗[R] N) = 0 := by
  refine (eq_mapValue f 0 0 ?_).symm
  simp

/-- Base change is additive. -/
@[simp]
theorem mapValue_add (f : A →ₐ[R] B) (φ ψ : A ⊗[R] M →ₗ[A] A ⊗[R] N) :
    mapValue f (φ + ψ) = mapValue f φ + mapValue f ψ := by
  refine (eq_mapValue f (φ + ψ) (mapValue f φ + mapValue f ψ) ?_).symm
  refine LinearMap.ext fun z ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.add_apply, mapValue_rTensor_apply, map_add]

/-- If `φ` maps the scalar extension of `P` into that of `Q`, then so does its base change along a
morphism of value algebras. -/
theorem mapsTo_mapValue_baseChange (f : A →ₐ[R] B) {φ : A ⊗[R] M →ₗ[A] A ⊗[R] N}
    {P : Submodule R M} {Q : Submodule R N} (h : Set.MapsTo φ (P.baseChange A) (Q.baseChange A)) :
    Set.MapsTo (mapValue f φ) (P.baseChange B) (Q.baseChange B) := by
  rw [Set.mapsTo_iff_subset_preimage, ← Submodule.comap_coe, SetLike.coe_subset_coe,
    Submodule.baseChange_le_iff_le_comap]
  intro m hm
  rw [Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply,
    Submodule.mem_comap, mapValue_tmul, one_smul]
  have key := Q.map_mem_baseChange f.toLinearMap LinearMap.id
    (h (Submodule.tmul_mem_baseChange_of_mem (1 : A) hm))
  rwa [Submodule.map_id] at key

/-- Base change along a composite of morphisms of value algebras is the composite of base
changes. -/
@[simp]
theorem mapValue_comp (f : A →ₐ[R] B) (g : B →ₐ[R] C) (φ : A ⊗[R] M →ₗ[A] A ⊗[R] N) :
    mapValue (g.comp f) φ = mapValue g (mapValue f φ) := by
  refine (eq_mapValue (g.comp f) φ (mapValue g (mapValue f φ)) ?_).symm
  refine LinearMap.ext fun z ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.restrictScalars_apply,
    AlgHom.comp_toLinearMap, LinearMap.rTensor_comp_apply, mapValue_rTensor_apply]

/-- Base change of the scalar extension to `A` of an `R`-linear map `u : M → N` is its scalar
extension to `B`. -/
@[simp]
theorem mapValue_baseChange (f : A →ₐ[R] B) (u : M →ₗ[R] N) :
    mapValue f (u.baseChange A) = u.baseChange B :=
  (eq_mapValue f _ _ (TensorProduct.ext' fun a m ↦ by simp)).symm

/-- Base change preserves naturality in the modules: a square over `A` transports to the
corresponding square over `B`. -/
theorem baseChange_comp_mapValue {M' N' : Type*} [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N'] [Module R N'] (f : A →ₐ[R] B) (u : M →ₗ[R] M') (v : N →ₗ[R] N')
    (φ : A ⊗[R] M →ₗ[A] A ⊗[R] N) (ψ : A ⊗[R] M' →ₗ[A] A ⊗[R] N')
    (h : v.baseChange A ∘ₗ φ = ψ ∘ₗ u.baseChange A) :
    v.baseChange B ∘ₗ mapValue f φ = mapValue f ψ ∘ₗ u.baseChange B := by
  rw [← mapValue_baseChange f v, ← mapValue_linearMap_comp, h, mapValue_linearMap_comp,
    mapValue_baseChange]

end Semiring

section CommSemiring

variable [CommSemiring A] [Algebra R A]

/-- Base change along the identity morphism of value algebras is the identity. -/
@[simp]
theorem mapValue_id (φ : A ⊗[R] M →ₗ[A] A ⊗[R] N) :
    mapValue (AlgHom.id R A) φ = φ := by
  refine (eq_mapValue (AlgHom.id R A) φ φ ?_).symm
  simp [LinearMap.rTensor_id]

/-- Base change is semilinear along `f`: it carries the scalar multiple by `a` to the scalar
multiple by `f a`. -/
@[simp]
theorem mapValue_smul (f : A →ₐ[R] B) (a : A) (φ : A ⊗[R] M →ₗ[A] A ⊗[R] N) :
    mapValue f (a • φ) = f a • mapValue f φ := by
  refine (eq_mapValue f (a • φ) (f a • mapValue f φ) ?_).symm
  refine LinearMap.ext fun z ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.smul_apply, mapValue_rTensor_apply, AlgHom.rTensor_toLinearMap_apply_smul]

end CommSemiring

end LinearMap

namespace Module.End

open TauCeti
open Polynomial
open LinearMap (mapValue mapValue_tmul mapValue_linearMap_comp mapValue_linearMap_id mapValue_zero
  mapValue_add mapsTo_mapValue_baseChange)

variable {R A B C M N : Type*} [CommSemiring R]
variable [CommSemiring B] [Algebra R B] [CommSemiring C] [Algebra R C]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

section Semiring

variable [Semiring A] [Algebra R A]

/-- Base change preserves the identity endomorphism. -/
@[simp]
theorem mapValue_one (f : A →ₐ[R] B) :
    mapValue f (1 : Module.End A (A ⊗[R] M)) = 1 :=
  mapValue_linearMap_id f

/-- Base change is multiplicative: it turns composition into composition. -/
@[simp]
theorem mapValue_mul (f : A →ₐ[R] B) (φ ψ : Module.End A (A ⊗[R] M)) :
    mapValue f (φ * ψ) = mapValue f φ * mapValue f ψ :=
  mapValue_linearMap_comp f φ ψ

/-- Base change of endomorphisms of a scalar extension, as a ring homomorphism. -/
noncomputable def mapValueRingHom (f : A →ₐ[R] B) :
    Module.End A (A ⊗[R] M) →+* Module.End B (B ⊗[R] M) where
  toFun := mapValue f
  map_one' := mapValue_one f
  map_mul' := mapValue_mul f
  map_zero' := mapValue_zero f
  map_add' := mapValue_add f

/-- The bundled base-change homomorphism acts by `mapValue`. -/
@[simp]
theorem mapValueRingHom_apply (f : A →ₐ[R] B) (φ : Module.End A (A ⊗[R] M)) :
    mapValueRingHom f φ = mapValue f φ := by
  simp [mapValueRingHom]

/-- If `φ x - x` lies in the scalar extension of `Q` for every `x` in that of `P`, then the base
change of `φ` along a morphism of value algebras has the same property. -/
theorem mapValue_apply_sub_mem_baseChange {A B : Type*} [Ring A] [Algebra R A] [CommRing B]
    [Algebra R B] (f : A →ₐ[R] B) {φ : Module.End A (A ⊗[R] M)} {P Q : Submodule R M}
    (h : ∀ x ∈ P.baseChange A, φ x - x ∈ Q.baseChange A) :
    ∀ x ∈ P.baseChange B, mapValue f φ x - x ∈ Q.baseChange B := by
  have e : mapValue f φ = mapValue f (φ - 1) + 1 := by
    simpa only [map_one, mapValueRingHom_apply] using
      eq_add_of_sub_eq (map_sub (mapValueRingHom f) φ 1).symm
  intro x hx
  rw [e, LinearMap.add_apply, one_apply_eq_self, add_sub_cancel_right]
  exact mapsTo_mapValue_baseChange f (φ := φ - 1) (P := P) (Q := Q) (fun y hy ↦ h y hy) hx

/-- Base change of automorphisms of a scalar extension, as a group homomorphism. -/
noncomputable def mapValueGL (f : A →ₐ[R] B) :
    LinearMap.GeneralLinearGroup A (A ⊗[R] M) →*
      LinearMap.GeneralLinearGroup B (B ⊗[R] M) :=
  Units.map (mapValueRingHom f).toMonoidHom

/-- The underlying endomorphism of a base-changed automorphism is the base-changed
endomorphism. -/
@[simp]
theorem mapValueGL_coe (f : A →ₐ[R] B) (φ : LinearMap.GeneralLinearGroup A (A ⊗[R] M)) :
    (mapValueGL f φ : Module.End B (B ⊗[R] M)) =
      mapValue f (φ : Module.End A (A ⊗[R] M)) := by
  simp [mapValueGL]

end Semiring

section CommSemiring

variable [CommSemiring A] [Algebra R A]

/-- Scalar extension carries scalar endomorphisms to the corresponding scalar endomorphisms. -/
@[simp]
theorem mapValue_algebraMap (f : A →ₐ[R] B) (a : A) :
    mapValue f (algebraMap A (Module.End A (A ⊗[R] M)) a) =
      algebraMap B (Module.End B (B ⊗[R] M)) (f a) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro b m
  simp only [mapValue_tmul, Module.algebraMap_end_apply, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm]

/-- Evaluating a polynomial at an endomorphism and then extending scalars is the same as mapping
the polynomial coefficients and evaluating at the extended endomorphism. -/
@[simp]
theorem mapValue_aeval (f : A →ₐ[R] B) (φ : Module.End A (A ⊗[R] M)) (p : A[X]) :
    mapValue f (aeval φ p) = aeval (mapValue f φ) (p.map f.toRingHom) := by
  have hcomp :
      (algebraMap B (Module.End B (B ⊗[R] M))).comp f.toRingHom =
        (mapValueRingHom f).comp
          (algebraMap A (Module.End A (A ⊗[R] M))) := by
    ext a
    simp
  simpa only [mapValueRingHom_apply] using
    Polynomial.map_aeval_eq_aeval_map hcomp p φ

/-- Base change preserves the tensor comparison: a tensor-compatibility square over `A`
transports to the corresponding square over `B`. -/
theorem distribBaseChange_comp_mapValue (f : A →ₐ[R] B)
    (φ : Module.End A (A ⊗[R] M)) (ψ : Module.End A (A ⊗[R] N))
    (χ : Module.End A (A ⊗[R] (M ⊗[R] N)))
    (h : (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm.toLinearMap ∘ₗ
        TensorProduct.map φ ψ =
      χ ∘ₗ (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm.toLinearMap) :
    (TensorProduct.AlgebraTensorModule.distribBaseChange R B M N).symm.toLinearMap ∘ₗ
        TensorProduct.map (mapValue f φ) (mapValue f ψ) =
      mapValue f χ ∘ₗ
        (TensorProduct.AlgebraTensorModule.distribBaseChange R B M N).symm.toLinearMap := by
  rw [← LinearMap.cancel_right
    (TensorProduct.AlgebraTensorModule.distribBaseChange R B M N).surjective]
  apply (LinearMap.liftBaseChangeEquiv B).symm.injective
  refine TensorProduct.ext' fun m n ↦ ?_
  have hmn := LinearMap.congr_fun h
    (((1 : A) ⊗ₜ[R] m) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] n))
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, one_mul] at hmn
  simp only [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
    TensorProduct.map_tmul, mapValue_tmul, one_smul,
    TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, one_mul]
  rw [AlgHom.distribBaseChange_symm_rTensor_tmul, hmn]

end CommSemiring

end Module.End
