/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Base change of linear maps and equivalences between scalar extensions

Let `M` and `N` be modules over a commutative semiring `R`, and let `f : A →ₐ[R] B` be a morphism
from an `R`-algebra `A` to a commutative `R`-algebra `B`. Scalar extension of `M` is compared by
the `f`-semilinear map

```text
LinearMap.rTensor M f.toLinearMap : A ⊗[R] M → B ⊗[R] M,
```

and scalar extension of `N` by the same map with `N` in place of `M`.

An `A`-linear map `A ⊗[R] M → A ⊗[R] N` transports along these comparisons to a unique
`B`-linear map `B ⊗[R] M → B ⊗[R] N`. This file constructs that transport, `LinearMap.mapValue`,
proves that the transport square characterizes it, and records that it is functorial in the map
and in the value algebra, additive, and compatible with scalar extension of linear maps and with
naturality in the modules. Semilinearity requires `A` to be commutative. It then gives the same
transport for linear equivalences, `LinearEquiv.mapValue`. Endomorphisms and automorphisms of a
scalar extension are treated in `TauCeti.LinearAlgebra.End.ScalarExtension` and
`TauCeti.LinearAlgebra.End.ScalarExtension.Automorphism`.

The name follows `AlgHom.mapValue`, which transports an algebra-valued point along a
morphism of value algebras; the two are compatible in
`TauCeti.Comodule.rTensor_comp_endOfPoint`.

## Main declarations

* `LinearMap.mapValue`: the transported linear map.
* `LinearMap.mapValue_comp_rTensor`: the defining transport square.
* `LinearMap.eq_mapValue`: the transport square characterizes the transport.
* `LinearMap.mapValue_linearMap_comp`, `LinearMap.mapValue_linearMap_id`,
  `LinearMap.mapValue_comp`, `LinearMap.mapValue_id`: functoriality in the linear map and in the
  value algebra.
* `LinearMap.mapValue_zero`, `LinearMap.mapValue_add`, `LinearMap.mapValue_smul`: the transport is
  additive and semilinear along the map of value algebras.
* `LinearMap.mapValue_injective`: the transport along an injective map is injective, if the target
  module is flat.
* `LinearMap.mapValue_baseChange`: transport of the scalar extension of a linear map.
* `LinearMap.baseChange_comp_mapValue`: transport preserves naturality in the modules.
* `LinearMap.mapsTo_mapValue_baseChange`: if a linear map sends the scalar extension of `P` into
  that of `Q`, so does its transport.
* `LinearEquiv.mapValue`: the extension of a linear equivalence `A ⊗[R] M ≃ A ⊗[R] N`, with
  underlying linear map `LinearMap.mapValue` (`LinearEquiv.coe_mapValue`), and inverse the
  extension of the inverse (`LinearEquiv.coe_mapValue_symm`).
* `LinearEquiv.mapValue_refl`, `LinearEquiv.mapValue_symm`, `LinearEquiv.mapValue_trans`,
  `LinearEquiv.mapValue_id`, `LinearEquiv.mapValue_comp`: functoriality in the equivalence and in
  the value algebra.
* `LinearEquiv.eq_mapValue_iff`: the extension is characterized by its values on the image of
  `A ⊗[R] M`.
* `LinearEquiv.eq_of_forall_apply_rTensor`: two equivalences extending the same equivalence are
  equal.
-/

public section

open scoped TensorProduct

namespace LinearMap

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

/-- If `N` is flat, then base change of linear maps to `A ⊗[R] N` along an injective morphism of
value algebras is injective. -/
theorem mapValue_injective [Module.Flat R N] {f : A →ₐ[R] B} (hf : Function.Injective f) :
    Function.Injective (mapValue f : (A ⊗[R] M →ₗ[A] A ⊗[R] N) → _) := fun φ ψ h ↦
  LinearMap.ext fun x ↦ Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf <| by
    rw [← mapValue_rTensor_apply, ← mapValue_rTensor_apply, h]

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

namespace LinearEquiv

variable {R A B C M N P : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B] [CommSemiring C]
  [Algebra R C] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P]
  [Module R P]

section Semiring

variable [Semiring A] [Algebra R A]

/-- The `B`-linear extension `B ⊗[R] M ≃ B ⊗[R] N` of an `A`-linear equivalence
`e : A ⊗[R] M ≃ A ⊗[R] N`, along an `R`-algebra map `f : A → B`: the extension
`LinearMap.mapValue` of `e` and of its inverse. -/
noncomputable def mapValue (f : A →ₐ[R] B) (e : A ⊗[R] M ≃ₗ[A] A ⊗[R] N) :
    B ⊗[R] M ≃ₗ[B] B ⊗[R] N :=
  .ofLinearMap (LinearMap.mapValue f e.toLinearMap) (LinearMap.mapValue f e.symm.toLinearMap)
    (by rw [← LinearMap.mapValue_linearMap_comp, comp_symm, LinearMap.mapValue_linearMap_id])
    (by rw [← LinearMap.mapValue_linearMap_comp, symm_comp, LinearMap.mapValue_linearMap_id])

@[simp]
theorem coe_mapValue (f : A →ₐ[R] B) (e : A ⊗[R] M ≃ₗ[A] A ⊗[R] N) :
    (e.mapValue f : B ⊗[R] M →ₗ[B] B ⊗[R] N) = LinearMap.mapValue f e.toLinearMap :=
  (rfl)

@[simp]
theorem mapValue_apply (f : A →ₐ[R] B) (e : A ⊗[R] M ≃ₗ[A] A ⊗[R] N) (x : B ⊗[R] M) :
    e.mapValue f x = LinearMap.mapValue f e.toLinearMap x :=
  (rfl)

@[simp]
theorem mapValue_symm (f : A →ₐ[R] B) (e : A ⊗[R] M ≃ₗ[A] A ⊗[R] N) :
    e.symm.mapValue f = (e.mapValue f).symm :=
  (rfl)

@[simp]
theorem coe_mapValue_symm (f : A →ₐ[R] B) (e : A ⊗[R] M ≃ₗ[A] A ⊗[R] N) :
    ((e.mapValue f).symm : B ⊗[R] N →ₗ[B] B ⊗[R] M) = LinearMap.mapValue f e.symm.toLinearMap :=
  (rfl)

@[simp]
theorem mapValue_symm_apply (f : A →ₐ[R] B) (e : A ⊗[R] M ≃ₗ[A] A ⊗[R] N) (x : B ⊗[R] N) :
    (e.mapValue f).symm x = LinearMap.mapValue f e.symm.toLinearMap x :=
  (rfl)

/-- **The extension is characterized by its values on the image of `A ⊗[R] M`.** -/
theorem eq_mapValue_iff {f : A →ₐ[R] B} {e : A ⊗[R] M ≃ₗ[A] A ⊗[R] N}
    {e' : B ⊗[R] M ≃ₗ[B] B ⊗[R] N} :
    e' = e.mapValue f ↔ ∀ x, e' (f.toLinearMap.rTensor M x) = f.toLinearMap.rTensor N (e x) :=
  ⟨fun h x ↦ h ▸ LinearMap.mapValue_rTensor_apply f e.toLinearMap x,
    fun h ↦ toLinearMap_injective (LinearMap.eq_mapValue f _ _ (LinearMap.ext h))⟩

/-- **Uniqueness of the extension**: two equivalences `B ⊗[R] M ≃ B ⊗[R] N` that extend the same
equivalence `A ⊗[R] M ≃ A ⊗[R] N` along `φ : A →ₐ[R] B` are equal. The algebra `A` need not be
commutative. -/
theorem eq_of_forall_apply_rTensor {φ : A →ₐ[R] B}
    {g : (A ⊗[R] M) ≃ₗ[A] (A ⊗[R] N)}
    {g₁ g₂ : (B ⊗[R] M) ≃ₗ[B] (B ⊗[R] N)}
    (h₁ : ∀ x, g₁ (φ.toLinearMap.rTensor M x) = φ.toLinearMap.rTensor N (g x))
    (h₂ : ∀ x, g₂ (φ.toLinearMap.rTensor M x) = φ.toLinearMap.rTensor N (g x)) : g₁ = g₂ :=
  toLinearMap_injective <|
    (LinearMap.eq_mapValue φ g.toLinearMap g₁.toLinearMap (LinearMap.ext h₁)).trans
      (LinearMap.eq_mapValue φ g.toLinearMap g₂.toLinearMap (LinearMap.ext h₂)).symm

@[simp]
theorem mapValue_refl (f : A →ₐ[R] B) :
    (refl A (A ⊗[R] M)).mapValue f = refl B (B ⊗[R] M) :=
  toLinearMap_injective <| by
    rw [coe_mapValue, refl_toLinearMap, LinearMap.mapValue_linearMap_id, refl_toLinearMap]

@[simp]
theorem mapValue_trans (f : A →ₐ[R] B) (e : A ⊗[R] M ≃ₗ[A] A ⊗[R] N)
    (e' : A ⊗[R] N ≃ₗ[A] A ⊗[R] P) :
    (e.trans e').mapValue f = (e.mapValue f).trans (e'.mapValue f) :=
  toLinearMap_injective <| by
    rw [coe_mapValue, coe_trans, LinearMap.mapValue_linearMap_comp, coe_trans, coe_mapValue,
      coe_mapValue]

/-- Extension along a composite of morphisms of value algebras is the composite of extensions. -/
@[simp]
theorem mapValue_comp (f : A →ₐ[R] B) (g : B →ₐ[R] C) (e : A ⊗[R] M ≃ₗ[A] A ⊗[R] N) :
    e.mapValue (g.comp f) = (e.mapValue f).mapValue g :=
  toLinearMap_injective <| by
    rw [coe_mapValue, coe_mapValue, coe_mapValue, LinearMap.mapValue_comp]

/-- The extension of the scalar extension to `A` of an `R`-linear equivalence `u : M ≃ N` is its
scalar extension to `B`. -/
@[simp]
theorem mapValue_baseChange (f : A →ₐ[R] B) (u : M ≃ₗ[R] N) :
    (u.baseChange R A M N).mapValue f = u.baseChange R B M N :=
  toLinearMap_injective <| by
    rw [coe_mapValue, coe_baseChange, coe_baseChange, LinearMap.mapValue_baseChange]

end Semiring

section CommSemiring

variable [CommSemiring A] [Algebra R A]

@[simp]
theorem mapValue_id (e : A ⊗[R] M ≃ₗ[A] A ⊗[R] N) : e.mapValue (AlgHom.id R A) = e :=
  toLinearMap_injective <| by rw [coe_mapValue, LinearMap.mapValue_id]

end CommSemiring

end LinearEquiv
