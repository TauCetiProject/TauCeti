/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cat
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Finite
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Module
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.LinearAlgebra.TensorProduct.Projective
import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Free comodules over a finite projective coalgebra

Let `C` be a coalgebra over `R` whose underlying module is finite and projective. Right
`C`-comodules are then the same as left modules over the convolution dual
`WithConv (Module.Dual R C)`, so the forgetful functor from comodules to `R`-modules has a
*left* adjoint: it sends an `R`-module `M` to `WithConv (Module.Dual R C) ⊗[R] M`, on which the
convolution dual acts by left multiplication. (The right adjoint `M ⊗[R] C` exists for every
coalgebra; see `TauCeti.Comodule.cofree`.)

The free comodules give covers. Every comodule `V` is a quotient of the free comodule on its own
underlying module, by `φ ⊗ v ↦ Σ φ(v₁) v₀`, and this cover is natural in `V`.

The comodule structure is an explicit definition and not a global instance, as for
`TauCeti.Comodule.cofree`.

## Main declarations

* `TauCeti.Comodule.free`: the free right `C`-comodule on an `R`-module.
* `TauCeti.Comodule.Hom.freeLift`: the comodule morphism out of a free comodule which extends a
  linear map.
* `TauCeti.Comodule.Hom.freeEquiv`: the universal property,
  `Hom R C (WithConv (Module.Dual R C) ⊗[R] M) V ≃ₗ[R] (M →ₗ[R] V)`.
* `TauCeti.Comodule.Hom.freeMap`: functoriality in the module.
* `TauCeti.Comodule.Hom.freeCounit`: the natural cover of a comodule by a free one, which is
  surjective by `TauCeti.Comodule.Hom.freeCounit_surjective`.
* `TauCeti.ComoduleCat.freeIsoOfLinearEquiv`: linearly equivalent modules have isomorphic free
  comodules.
* `TauCeti.ComoduleCat.freeOnUnderlying`: the functor which sends a comodule to the free comodule on
  its underlying module.
* `TauCeti.ComoduleCat.freeCounit`: the natural cover of a comodule by `freeOnUnderlying`, an
  epimorphism.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2, comodules and modules over the dual algebra.
-/

public noncomputable section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.Comodule

variable {R C M N P V W : Type*} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Projective R C] [Module.Finite R C]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

variable (R C M) in
/-- The free right `C`-comodule on an `R`-module `M`, for a finite projective coalgebra `C`. Its
underlying module is `WithConv (Module.Dual R C) ⊗[R] M`, and contracting its coaction with a
functional `φ` is left multiplication by `φ` in the convolution algebra. -/
@[implicit_reducible]
def free : Comodule R C (WithConv (Module.Dual R C) ⊗[R] M) :=
  ofConvolutionAction (Algebra.lsmul R R (WithConv (Module.Dual R C) ⊗[R] M))

attribute [local instance] free

/-- Contracting the coaction of a free comodule with a functional is multiplication by that
functional. As a simp lemma it has priority over `tensorComponent_ofConvolutionAction`, which also
applies in this file, where `free` unfolds. -/
@[simp high]
theorem tensorComponent_free_coact (φ : Module.Dual R C)
    (z : WithConv (Module.Dual R C) ⊗[R] M) :
    LinearMap.tensorComponent φ (coact (R := R) (C := C) z) = toConv φ • z :=
  tensorComponent_ofConvolutionAction _ φ z

namespace Hom

variable [AddCommMonoid V] [Module R V] [Comodule R C V]
  [AddCommMonoid W] [Module R W] [Comodule R C W]

/-- The comodule morphism `φ ⊗ m ↦ Σ φ(g(m)₁) g(m)₀` out of the free comodule on `M` which
extends a linear map `g : M → V` into a comodule. -/
def freeLift (g : M →ₗ[R] V) : Hom R C (WithConv (Module.Dual R C) ⊗[R] M) V where
  toLinearMap := TensorProduct.lift
    ((LinearMap.lcomp R V g) ∘ₗ (convolutionAction (R := R) (C := C) (M := V)).toLinearMap)
  map_coact := by
    refine TensorProduct.ext' fun ψ m ↦ TensorProduct.tensor_eq_of_forall_tensorComponent_eq
      fun φ ↦ ?_
    simp [LinearMap.tensorComponent_map, TensorProduct.smul_tmul', _root_.mul_apply_eq_comp]

/-- The free lift of `g` on a pure tensor contracts the coaction of `g m`. -/
@[simp]
theorem freeLift_tmul (g : M →ₗ[R] V) (φ : WithConv (Module.Dual R C)) (m : M) :
    freeLift g (φ ⊗ₜ[R] m) =
      LinearMap.tensorComponent φ.ofConv (coact (R := R) (C := C) (g m)) :=
  convolutionAction_apply φ (g m)

/-- Comodule morphisms out of the free comodule on `M` agree when they agree on `1 ⊗ m` for every
`m`. -/
theorem free_hom_ext {f g : Hom R C (WithConv (Module.Dual R C) ⊗[R] M) V}
    (h : ∀ m, f (1 ⊗ₜ m) = g (1 ⊗ₜ m)) : f = g := by
  suffices f.toLinearMap = g.toLinearMap from Hom.ext fun z ↦ LinearMap.congr_fun this z
  refine TensorProduct.ext' fun φ m ↦ ?_
  have key (k : Hom R C (WithConv (Module.Dual R C) ⊗[R] M) V) :
      k (φ ⊗ₜ m) = convolutionAction (R := R) (C := C) φ (k (1 ⊗ₜ m)) := by
    rw [← map_convolutionAction, convolutionAction_apply, tensorComponent_free_coact,
      toConv_ofConv, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact (key f).trans ((congrArg _ (h m)).trans (key g).symm)

/-- The free lift of `g` takes the value `g m` on the generator `1 ⊗ m`. As a simp lemma it has
priority over `freeLift_tmul`, which also applies to `1 ⊗ m`. -/
@[simp high]
theorem freeLift_one_tmul (g : M →ₗ[R] V) (m : M) :
    freeLift (C := C) g (1 ⊗ₜ[R] m) = g m := by
  rw [freeLift_tmul, ← convolutionAction_apply, map_one, one_apply_eq_self]

/-- Comodule morphisms from the free comodule on `M` to a comodule `V` are the linear maps from `M`
to `V`: the free comodule is left adjoint to the forgetful functor. -/
def freeEquiv : Hom R C (WithConv (Module.Dual R C) ⊗[R] M) V ≃ₗ[R] (M →ₗ[R] V) where
  toFun f := f.toLinearMap ∘ₗ TensorProduct.mk R _ M 1
  invFun g := freeLift g
  map_add' _ _ := LinearMap.add_comp _ _ _
  map_smul' _ _ := LinearMap.smul_comp _ _ _
  left_inv _ := free_hom_ext fun m ↦ freeLift_one_tmul _ m
  right_inv g := LinearMap.ext fun m ↦ freeLift_one_tmul g m

/-- The universal property restricts a morphism to the generators `1 ⊗ m`. -/
@[simp]
theorem freeEquiv_apply (f : Hom R C (WithConv (Module.Dual R C) ⊗[R] M) V) (m : M) :
    freeEquiv f m = f (1 ⊗ₜ m) := (rfl)

/-- The inverse of the universal property is the free lift. -/
@[simp]
theorem freeEquiv_symm_apply (g : M →ₗ[R] V) : freeEquiv.symm g = freeLift (C := C) g := (rfl)

/-- Following a free lift by a comodule morphism is the free lift of the composite. -/
theorem comp_freeLift (f : Hom R C V W) (g : M →ₗ[R] V) :
    comp f (freeLift g) = freeLift (f.toLinearMap ∘ₗ g) :=
  free_hom_ext fun m ↦ by
    rw [comp_apply, freeLift_one_tmul, freeLift_one_tmul, LinearMap.comp_apply, coe_toLinearMap]

/-- The morphism of free comodules induced by a linear map, `φ ⊗ m ↦ φ ⊗ f m`. -/
def freeMap (f : M →ₗ[R] N) :
    Hom R C (WithConv (Module.Dual R C) ⊗[R] M) (WithConv (Module.Dual R C) ⊗[R] N) where
  toLinearMap := f.lTensor _
  map_coact := by
    refine TensorProduct.ext' fun ψ m ↦ TensorProduct.tensor_eq_of_forall_tensorComponent_eq
      fun φ ↦ ?_
    simp [LinearMap.tensorComponent_map, TensorProduct.smul_tmul']

/-- The underlying linear map of `freeMap f` is `id ⊗ f`. -/
@[simp]
theorem freeMap_toLinearMap (f : M →ₗ[R] N) :
    (freeMap (C := C) f).toLinearMap = f.lTensor _ := (rfl)

/-- `freeMap f` acts as `id ⊗ f`. -/
@[simp]
theorem freeMap_apply (f : M →ₗ[R] N) (z : WithConv (Module.Dual R C) ⊗[R] M) :
    freeMap f z = f.lTensor _ z := (rfl)

/-- The free comodule construction preserves identities. -/
@[simp]
theorem freeMap_id :
    freeMap (LinearMap.id : M →ₗ[R] M) = Hom.id R C (WithConv (Module.Dual R C) ⊗[R] M) :=
  free_hom_ext fun m ↦ by
    rw [freeMap_apply, LinearMap.lTensor_id_apply, id_apply]

/-- The free comodule construction preserves composition. -/
@[simp]
theorem freeMap_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    freeMap (C := C) (g ∘ₗ f) = comp (freeMap g) (freeMap f) :=
  free_hom_ext fun m ↦ by simp

/-- Precomposing the free lift of `g` with `freeMap f` gives the free lift of `g ∘ₗ f`. -/
theorem freeLift_comp_freeMap (g : N →ₗ[R] V) (f : M →ₗ[R] N) :
    comp (freeLift (C := C) g) (freeMap f) = freeLift (g ∘ₗ f) :=
  free_hom_ext fun m ↦ by
    rw [comp_apply, freeMap_apply, LinearMap.lTensor_tmul, freeLift_one_tmul, freeLift_one_tmul,
      LinearMap.comp_apply]

variable (R C V) in
/-- The cover `φ ⊗ v ↦ Σ φ(v₁) v₀` of a comodule by the free comodule on its underlying module: the
counit of the adjunction between free comodules and the forgetful functor. -/
def freeCounit : Hom R C (WithConv (Module.Dual R C) ⊗[R] V) V :=
  freeLift LinearMap.id

/-- The cover by a free comodule contracts the coaction. -/
@[simp]
theorem freeCounit_tmul (φ : WithConv (Module.Dual R C)) (v : V) :
    freeCounit R C V (φ ⊗ₜ v) = LinearMap.tensorComponent φ.ofConv (coact (R := R) (C := C) v) :=
  freeLift_tmul _ φ v

/-- The cover by a free comodule takes the value `v` on the generator `1 ⊗ v`. As a simp lemma it
has priority over `freeCounit_tmul`, which also applies to `1 ⊗ v`. -/
@[simp high]
theorem freeCounit_one_tmul (v : V) : freeCounit R C V (1 ⊗ₜ v) = v :=
  freeLift_one_tmul _ v

/-- Every comodule over a finite projective coalgebra is a quotient of a free one. -/
theorem freeCounit_surjective : Function.Surjective (freeCounit R C V) :=
  fun v ↦ ⟨1 ⊗ₜ v, freeCounit_one_tmul v⟩

/-- The cover by a free comodule is natural in the comodule. -/
theorem freeCounit_naturality (f : Hom R C V W) :
    comp (freeCounit R C W) (freeMap f.toLinearMap) = comp f (freeCounit R C V) := by
  rw [freeCounit, freeCounit, freeLift_comp_freeMap, comp_freeLift, LinearMap.id_comp,
    LinearMap.comp_id]

end Hom

end TauCeti.Comodule

namespace TauCeti.ComoduleCat

universe u v w

variable (R : Type u) [CommSemiring R] (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Module.Projective R C] [Module.Finite R C]
  {M N : Type w} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

attribute [local instance] Comodule.free

/-- Linearly equivalent modules have isomorphic free comodules. -/
def freeIsoOfLinearEquiv (e : M ≃ₗ[R] N) :
    of R C (WithConv (Module.Dual R C) ⊗[R] M) ≅ of R C (WithConv (Module.Dual R C) ⊗[R] N) where
  hom := ofHom R C (Comodule.Hom.freeMap e.toLinearMap)
  inv := ofHom R C (Comodule.Hom.freeMap e.symm.toLinearMap)
  hom_inv_id := by
    rw [← ofHom_comp, ← Comodule.Hom.freeMap_comp, e.symm_comp, Comodule.Hom.freeMap_id, ofHom_id]
  inv_hom_id := by
    rw [← ofHom_comp, ← Comodule.Hom.freeMap_comp, e.comp_symm, Comodule.Hom.freeMap_id, ofHom_id]

/-- The forward map of `freeIsoOfLinearEquiv e` is `freeMap e`. -/
@[simp]
theorem freeIsoOfLinearEquiv_hom (e : M ≃ₗ[R] N) :
    (freeIsoOfLinearEquiv R C e).hom = ofHom R C (Comodule.Hom.freeMap e.toLinearMap) := (rfl)

/-- The inverse map of `freeIsoOfLinearEquiv e` is `freeMap e.symm`. -/
@[simp]
theorem freeIsoOfLinearEquiv_inv (e : M ≃ₗ[R] N) :
    (freeIsoOfLinearEquiv R C e).inv = ofHom R C (Comodule.Hom.freeMap e.symm.toLinearMap) :=
  (rfl)

/-- The functor sending a comodule to the free comodule on its underlying module. -/
@[expose] def freeOnUnderlying :
    ComoduleCat.{u, v, max u v w} R C ⥤ ComoduleCat.{u, v, max u v w} R C where
  obj V := of R C (WithConv (Module.Dual R C) ⊗[R] V)
  map f := ofHom R C (Comodule.Hom.freeMap f.toLinearMap)
  map_id _ := Comodule.Hom.freeMap_id
  map_comp f g := Comodule.Hom.freeMap_comp g.toLinearMap f.toLinearMap

/-- The object map of `freeOnUnderlying` is the free comodule. -/
@[simp]
theorem freeOnUnderlying_obj (V : ComoduleCat.{u, v, max u v w} R C) :
    (freeOnUnderlying.{u, v, w} R C).obj V = of R C (WithConv (Module.Dual R C) ⊗[R] V) := (rfl)

/-- On underlying modules, `freeOnUnderlying` sends `f` to `id ⊗ f`. -/
@[simp]
theorem freeOnUnderlying_map_toLinearMap {V W : ComoduleCat.{u, v, max u v w} R C} (f : V ⟶ W) :
    ((freeOnUnderlying.{u, v, w} R C).map f).toLinearMap = f.toLinearMap.lTensor _ :=
  Comodule.Hom.freeMap_toLinearMap _

/-- The free comodule on the underlying module of a finite comodule is finite. -/
instance (V : ComoduleCat.{u, v, max u v w} R C) [Module.Finite R V] :
    Module.Finite R ((freeOnUnderlying.{u, v, w} R C).obj V) := by
  rw [freeOnUnderlying_obj]
  infer_instance

/-- The free comodule on the underlying module of a projective comodule is projective. -/
instance (V : ComoduleCat.{u, v, max u v w} R C) [Module.Projective R V] :
    Module.Projective R ((freeOnUnderlying.{u, v, w} R C).obj V) := by
  rw [freeOnUnderlying_obj]
  infer_instance

variable {R C} in
/-- The cover of a comodule by the free comodule on its underlying module. -/
def freeCounit (V : ComoduleCat.{u, v, max u v w} R C) :
    (freeOnUnderlying.{u, v, w} R C).obj V ⟶ V :=
  ofHom R C (Comodule.Hom.freeCounit R C V)

variable {R C} in
/-- The cover of a comodule contracts the coaction. -/
@[simp]
theorem freeCounit_tmul (V : ComoduleCat.{u, v, max u v w} R C)
    (φ : WithConv (Module.Dual R C)) (v : V) :
    hom R C (freeCounit.{u, v, w} V) (φ ⊗ₜ v) =
      LinearMap.tensorComponent φ.ofConv (Comodule.coact (R := R) (C := C) v) :=
  Comodule.Hom.freeCounit_tmul φ v

variable {R C} in
/-- The cover of a comodule takes the value `v` on the generator `1 ⊗ v`. As a simp lemma it has
priority over `freeCounit_tmul`, which also applies to `1 ⊗ v`. -/
@[simp high]
theorem freeCounit_one_tmul (V : ComoduleCat.{u, v, max u v w} R C) (v : V) :
    hom R C (freeCounit.{u, v, w} V) (1 ⊗ₜ v) = v :=
  Comodule.Hom.freeCounit_one_tmul v

/-- The cover of a comodule by a free comodule is an epimorphism. -/
instance (V : ComoduleCat.{u, v, max u v w} R C) : Epi (freeCounit.{u, v, w} V) :=
  ConcreteCategory.epi_of_surjective _ Comodule.Hom.freeCounit_surjective

variable {R C} in
/-- The cover of a comodule by a free comodule is natural in the comodule. -/
@[reassoc (attr := simp)]
theorem freeOnUnderlying_map_comp_freeCounit {V W : ComoduleCat.{u, v, max u v w} R C}
    (f : V ⟶ W) :
    (freeOnUnderlying.{u, v, w} R C).map f ≫ freeCounit.{u, v, w} W =
      freeCounit.{u, v, w} V ≫ f :=
  Comodule.Hom.freeCounit_naturality f

end TauCeti.ComoduleCat
