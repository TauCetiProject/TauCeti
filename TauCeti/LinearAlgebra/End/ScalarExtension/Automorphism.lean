/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.ScalarExtension
import TauCeti.LinearAlgebra.End.ScalarExtension.Equiv

/-!
# Base change of linear equivalences and automorphisms of a scalar extension

For `R`-modules `M` and `N` and an `R`-algebra map `f : A → B`, `Module.End.mapValue` extends an
`A`-linear map `A ⊗[R] M → A ⊗[R] N` to a `B`-linear map `B ⊗[R] M → B ⊗[R] N`. This file gives the
same extension for linear equivalences, and for `M = N` the homomorphism of automorphism groups,
the form in which groups of isometries and similitudes are defined. It is the functor of points of
`GL(M)` on commutative `R`-algebras.

## Main declarations

* `LinearEquiv.mapValue`: the extension of a linear equivalence `A ⊗[R] M ≃ A ⊗[R] N`, with
  underlying linear map `Module.End.mapValue` (`LinearEquiv.coe_mapValue`).
* `LinearEquiv.mapValue_refl`, `LinearEquiv.mapValue_symm`, `LinearEquiv.mapValue_trans`,
  `LinearEquiv.mapValue_id`, `LinearEquiv.mapValue_comp`: functoriality in the equivalence and in
  the value algebra.
* `Module.End.mapValueAut`: the group homomorphism `Aut_A (A ⊗[R] M) → Aut_B (B ⊗[R] M)`.
* `Module.End.mapValueAut_tmul`: its values on pure tensors.
* `Module.End.mapValueAut_rTensor`: the extension agrees with `g` on the image of `A ⊗[R] M`.
* `Module.End.eq_mapValueAut_iff`: this property characterizes the extension.
* `Module.End.mapValueAut_id` and `Module.End.mapValueAut_comp`: functoriality.
-/

public section

open scoped TensorProduct

namespace LinearEquiv

variable {R A B C M N P : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B] [CommSemiring C]
  [Algebra R C] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P]
  [Module R P]

section Semiring

variable [Semiring A] [Algebra R A]

/-- The `B`-linear extension `B ⊗[R] M ≃ B ⊗[R] N` of an `A`-linear equivalence
`e : A ⊗[R] M ≃ A ⊗[R] N`, along an `R`-algebra map `f : A → B`: the extension
`Module.End.mapValue` of `e` and of its inverse. -/
noncomputable def mapValue (f : A →ₐ[R] B) (e : A ⊗[R] M ≃ₗ[A] A ⊗[R] N) :
    B ⊗[R] M ≃ₗ[B] B ⊗[R] N :=
  .ofLinearMap (Module.End.mapValue f e.toLinearMap) (Module.End.mapValue f e.symm.toLinearMap)
    (by rw [← Module.End.mapValue_linearMap_comp, comp_symm, Module.End.mapValue_linearMap_id])
    (by rw [← Module.End.mapValue_linearMap_comp, symm_comp, Module.End.mapValue_linearMap_id])

@[simp]
theorem coe_mapValue (f : A →ₐ[R] B) (e : A ⊗[R] M ≃ₗ[A] A ⊗[R] N) :
    (e.mapValue f : B ⊗[R] M →ₗ[B] B ⊗[R] N) = Module.End.mapValue f e.toLinearMap :=
  (rfl)

@[simp]
theorem mapValue_apply (f : A →ₐ[R] B) (e : A ⊗[R] M ≃ₗ[A] A ⊗[R] N) (x : B ⊗[R] M) :
    e.mapValue f x = Module.End.mapValue f e.toLinearMap x :=
  (rfl)

@[simp]
theorem mapValue_symm (f : A →ₐ[R] B) (e : A ⊗[R] M ≃ₗ[A] A ⊗[R] N) :
    (e.mapValue f).symm = e.symm.mapValue f :=
  (rfl)

@[simp]
theorem mapValue_refl (f : A →ₐ[R] B) :
    (refl A (A ⊗[R] M)).mapValue f = refl B (B ⊗[R] M) :=
  toLinearMap_injective <| by
    rw [coe_mapValue, refl_toLinearMap, Module.End.mapValue_linearMap_id, refl_toLinearMap]

@[simp]
theorem mapValue_trans (f : A →ₐ[R] B) (e : A ⊗[R] M ≃ₗ[A] A ⊗[R] N)
    (e' : A ⊗[R] N ≃ₗ[A] A ⊗[R] P) :
    (e.trans e').mapValue f = (e.mapValue f).trans (e'.mapValue f) :=
  toLinearMap_injective <| by
    rw [coe_mapValue, coe_trans, Module.End.mapValue_linearMap_comp, coe_trans, coe_mapValue,
      coe_mapValue]

/-- Extension along a composite of morphisms of value algebras is the composite of extensions. -/
@[simp]
theorem mapValue_comp (f : A →ₐ[R] B) (g : B →ₐ[R] C) (e : A ⊗[R] M ≃ₗ[A] A ⊗[R] N) :
    e.mapValue (g.comp f) = (e.mapValue f).mapValue g :=
  toLinearMap_injective <| by
    rw [coe_mapValue, coe_mapValue, coe_mapValue, Module.End.mapValue_comp]

end Semiring

section CommSemiring

variable [CommSemiring A] [Algebra R A]

@[simp]
theorem mapValue_id (e : A ⊗[R] M ≃ₗ[A] A ⊗[R] N) : e.mapValue (AlgHom.id R A) = e :=
  toLinearMap_injective <| by rw [coe_mapValue, Module.End.mapValue_id]

/-- The extension of the scalar extension to `A` of an `R`-linear equivalence `u : M ≃ N` is its
scalar extension to `B`. -/
@[simp]
theorem mapValue_baseChange (f : A →ₐ[R] B) (u : M ≃ₗ[R] N) :
    (u.baseChange R A M N).mapValue f = u.baseChange R B M N :=
  toLinearMap_injective <| by
    rw [coe_mapValue, coe_baseChange, coe_baseChange, Module.End.mapValue_baseChange]

end CommSemiring

end LinearEquiv

namespace Module.End

variable {R A B C M : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B] [CommSemiring C]
  [Algebra R C] [AddCommMonoid M] [Module R M]

section Semiring

variable [Semiring A] [Algebra R A]

/-- The `B`-linear extension to `B ⊗[R] M` of an `A`-linear automorphism of `A ⊗[R] M`, along an
`R`-algebra map `A → B`, as a homomorphism of automorphism groups: `LinearEquiv.mapValue` on
automorphisms. It is `Module.End.mapValueGL` on linear equivalences. -/
noncomputable def mapValueAut (f : A →ₐ[R] B) :
    (A ⊗[R] M ≃ₗ[A] A ⊗[R] M) →* (B ⊗[R] M ≃ₗ[B] B ⊗[R] M) where
  toFun := LinearEquiv.mapValue f
  map_one' := LinearEquiv.mapValue_refl f
  map_mul' g g' := LinearEquiv.mapValue_trans f g' g

/-- The endomorphism underlying the extended automorphism is the extended endomorphism. -/
@[simp]
theorem coe_mapValueAut (f : A →ₐ[R] B) (g : A ⊗[R] M ≃ₗ[A] A ⊗[R] M) :
    (mapValueAut f g).toLinearMap = mapValue f g.toLinearMap :=
  (rfl)

/-- Evaluation of the extended automorphism on a pure tensor. -/
@[simp]
theorem mapValueAut_tmul (f : A →ₐ[R] B) (g : A ⊗[R] M ≃ₗ[A] A ⊗[R] M) (b : B) (m : M) :
    mapValueAut f g (b ⊗ₜ[R] m) = b • f.toLinearMap.rTensor M (g (1 ⊗ₜ[R] m)) :=
  (LinearMap.congr_fun (coe_mapValueAut f g) _).trans (mapValue_tmul f g.toLinearMap b m)

/-- The extended automorphism agrees with the original one on the image of `A ⊗[R] M`. -/
@[simp]
theorem mapValueAut_rTensor (f : A →ₐ[R] B) (g : A ⊗[R] M ≃ₗ[A] A ⊗[R] M) (x : A ⊗[R] M) :
    mapValueAut f g (f.toLinearMap.rTensor M x) = f.toLinearMap.rTensor M (g x) :=
  (LinearMap.congr_fun (coe_mapValueAut f g) _).trans (mapValue_rTensor_apply f g.toLinearMap x)

/-- **The extended automorphism is characterized by its values on the image of `A ⊗[R] M`.** -/
theorem eq_mapValueAut_iff {f : A →ₐ[R] B} {g : A ⊗[R] M ≃ₗ[A] A ⊗[R] M}
    {g' : B ⊗[R] M ≃ₗ[B] B ⊗[R] M} :
    g' = mapValueAut f g ↔
      ∀ x, g' (f.toLinearMap.rTensor M x) = f.toLinearMap.rTensor M (g x) :=
  ⟨fun h x ↦ h ▸ mapValueAut_rTensor f g x,
    fun h ↦ LinearEquiv.eq_of_forall_apply_rTensor h (mapValueAut_rTensor f g)⟩

theorem mapValueAut_comp (f : A →ₐ[R] B) (f' : B →ₐ[R] C) :
    mapValueAut (M := M) (f'.comp f) = (mapValueAut f').comp (mapValueAut f) :=
  MonoidHom.ext fun g ↦ LinearEquiv.toLinearMap_injective <| by
    rw [MonoidHom.comp_apply, coe_mapValueAut, coe_mapValueAut, coe_mapValueAut, mapValue_comp]

end Semiring

@[simp]
theorem mapValueAut_id [CommSemiring A] [Algebra R A] :
    mapValueAut (AlgHom.id R A) = MonoidHom.id (A ⊗[R] M ≃ₗ[A] A ⊗[R] M) :=
  MonoidHom.ext fun g ↦ LinearEquiv.toLinearMap_injective <| by
    rw [coe_mapValueAut, mapValue_id, MonoidHom.id_apply]

end Module.End
