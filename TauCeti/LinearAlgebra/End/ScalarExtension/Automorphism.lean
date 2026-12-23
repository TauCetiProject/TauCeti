/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.ScalarExtension

/-!
# Base change of linear automorphisms of a scalar extension

For an `R`-module `M` and an `R`-algebra map `f : A → B`, `Module.End.mapValueGL` extends the units
of the endomorphism ring of `A ⊗[R] M` to `B ⊗[R] M`. This file gives the same homomorphism on
linear equivalences `A ⊗[R] M ≃ₗ[A] A ⊗[R] M`, the form in which groups of isometries and
similitudes are defined. It is the functor of points of `GL(M)` on commutative `R`-algebras.

## Main declarations

* `Module.End.mapValueAut`: the group homomorphism `Aut_A (A ⊗[R] M) → Aut_B (B ⊗[R] M)`, with
  underlying endomorphism `Module.End.mapValue` (`Module.End.coe_mapValueAut`).
* `Module.End.mapValueAut_tmul`: its values on pure tensors.
* `Module.End.mapValueAut_rTensor`: the extension agrees with `g` on the image of `A ⊗[R] M`.
* `Module.End.eq_mapValueAut_iff`: this property characterizes the extension.
* `Module.End.mapValueAut_id` and `Module.End.mapValueAut_comp`: functoriality.
-/

public section

open scoped TensorProduct

namespace Module.End

variable {R A B C M : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B] [CommSemiring C]
  [Algebra R C] [AddCommMonoid M] [Module R M]

section Semiring

variable [Semiring A] [Algebra R A]

/-- The `B`-linear extension to `B ⊗[R] M` of an `A`-linear automorphism of `A ⊗[R] M`, along an
`R`-algebra map `A → B`, as a homomorphism of automorphism groups. This is `Module.End.mapValueGL`
on linear equivalences. -/
noncomputable def mapValueAut (f : A →ₐ[R] B) :
    (A ⊗[R] M ≃ₗ[A] A ⊗[R] M) →* (B ⊗[R] M ≃ₗ[B] B ⊗[R] M) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv B (B ⊗[R] M)).toMonoidHom.comp
    ((mapValueGL f).comp
      (LinearMap.GeneralLinearGroup.generalLinearEquiv A (A ⊗[R] M)).symm.toMonoidHom)

/-- The endomorphism underlying the extended automorphism is the extended endomorphism. -/
@[simp]
theorem coe_mapValueAut (f : A →ₐ[R] B) (g : A ⊗[R] M ≃ₗ[A] A ⊗[R] M) :
    (mapValueAut f g).toLinearMap = mapValue f g.toLinearMap := by
  have hg : ((LinearMap.GeneralLinearGroup.generalLinearEquiv A (A ⊗[R] M)).symm g :
      Module.End A (A ⊗[R] M)) = g.toLinearMap := by
    rw [← LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap, MulEquiv.apply_symm_apply]
  simp [mapValueAut, hg]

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
  ⟨fun h x ↦ h ▸ mapValueAut_rTensor f g x, fun h ↦ LinearEquiv.toLinearMap_injective <|
    (eq_mapValue f g.toLinearMap g'.toLinearMap (LinearMap.ext h)).trans
      (coe_mapValueAut f g).symm⟩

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
