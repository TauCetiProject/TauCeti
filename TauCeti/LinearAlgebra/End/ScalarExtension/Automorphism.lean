/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.ScalarExtension

/-!
# Base change of automorphisms of a scalar extension

For an `R`-module `M` and an `R`-algebra map `f : A → B`, `LinearEquiv.mapValue`
(`TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.MapValue`) extends an `A`-linear equivalence
`A ⊗[R] M ≃ A ⊗[R] N` to a `B`-linear equivalence `B ⊗[R] M ≃ B ⊗[R] N`. This file gives, for
`M = N`, the resulting homomorphism of automorphism groups, the form in which groups of isometries
and similitudes are defined. It is the functor of points of `GL(M)` on commutative `R`-algebras.

## Main declarations

* `Module.End.mapValueAut`: the group homomorphism `Aut_A (A ⊗[R] M) → Aut_B (B ⊗[R] M)`, given by
  `LinearEquiv.mapValue` (`Module.End.mapValueAut_apply`).
* `Module.End.mapValueAut_tmul`: its values on pure tensors.
* `Module.End.mapValueAut_rTensor`: the extension agrees with `g` on the image of `A ⊗[R] M`.
* `Module.End.eq_mapValueAut_iff`: this property characterizes the extension.
* `Module.End.mem_range_mapValueAut_iff`: when `A ⊗[R] M → B ⊗[R] M` is injective, an automorphism
  of `B ⊗[R] M` is extended from `A` exactly when it preserves the image of `A ⊗[R] M`.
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
`R`-algebra map `A → B`, as a homomorphism of automorphism groups: `LinearEquiv.mapValue` on
automorphisms. It is `Module.End.mapValueGL` on linear equivalences. -/
noncomputable def mapValueAut (f : A →ₐ[R] B) :
    (A ⊗[R] M ≃ₗ[A] A ⊗[R] M) →* (B ⊗[R] M ≃ₗ[B] B ⊗[R] M) where
  toFun := LinearEquiv.mapValue f
  map_one' := LinearEquiv.mapValue_refl f
  map_mul' g g' := LinearEquiv.mapValue_trans f g' g

/-- The extended automorphism is `LinearEquiv.mapValue`. -/
theorem mapValueAut_apply (f : A →ₐ[R] B) (g : A ⊗[R] M ≃ₗ[A] A ⊗[R] M) :
    mapValueAut f g = g.mapValue f :=
  (rfl)

/-- The endomorphism underlying the extended automorphism is the extended endomorphism. -/
@[simp]
theorem coe_mapValueAut (f : A →ₐ[R] B) (g : A ⊗[R] M ≃ₗ[A] A ⊗[R] M) :
    (mapValueAut f g).toLinearMap = LinearMap.mapValue f g.toLinearMap :=
  LinearEquiv.coe_mapValue f g

/-- Evaluation of the extended automorphism on a pure tensor. -/
@[simp]
theorem mapValueAut_tmul (f : A →ₐ[R] B) (g : A ⊗[R] M ≃ₗ[A] A ⊗[R] M) (b : B) (m : M) :
    mapValueAut f g (b ⊗ₜ[R] m) = b • f.toLinearMap.rTensor M (g (1 ⊗ₜ[R] m)) :=
  (LinearMap.congr_fun (coe_mapValueAut f g) _).trans (LinearMap.mapValue_tmul f g.toLinearMap b m)

/-- The extended automorphism agrees with the original one on the image of `A ⊗[R] M`. -/
@[simp]
theorem mapValueAut_rTensor (f : A →ₐ[R] B) (g : A ⊗[R] M ≃ₗ[A] A ⊗[R] M) (x : A ⊗[R] M) :
    mapValueAut f g (f.toLinearMap.rTensor M x) = f.toLinearMap.rTensor M (g x) :=
  (LinearMap.congr_fun (coe_mapValueAut f g) _).trans
    (LinearMap.mapValue_rTensor_apply f g.toLinearMap x)

/-- **The extended automorphism is characterized by its values on the image of `A ⊗[R] M`.** -/
theorem eq_mapValueAut_iff {f : A →ₐ[R] B} {g : A ⊗[R] M ≃ₗ[A] A ⊗[R] M}
    {g' : B ⊗[R] M ≃ₗ[B] B ⊗[R] M} :
    g' = mapValueAut f g ↔
      ∀ x, g' (f.toLinearMap.rTensor M x) = f.toLinearMap.rTensor M (g x) :=
  LinearEquiv.eq_mapValue_iff

/-- **Descent of automorphisms.** If `A ⊗[R] M → B ⊗[R] M` is injective, a `B`-linear automorphism
of `B ⊗[R] M` is the extension of an `A`-linear automorphism of `A ⊗[R] M` exactly when it maps the
image of `A ⊗[R] M` onto itself. -/
theorem mem_range_mapValueAut_iff {f : A →ₐ[R] B}
    (hf : Function.Injective (f.toLinearMap.rTensor M)) {g : B ⊗[R] M ≃ₗ[B] B ⊗[R] M} :
    g ∈ (mapValueAut (M := M) f).range ↔
      ∀ x, g x ∈ LinearMap.range (f.toLinearMap.rTensor M) ↔
        x ∈ LinearMap.range (f.toLinearMap.rTensor M) := by
  constructor
  · rintro ⟨g, rfl⟩ x
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨g.symm y, (mapValueAut f g).injective ?_⟩
      rw [mapValueAut_rTensor, LinearEquiv.apply_symm_apply, hy]
    · rintro ⟨y, rfl⟩
      exact ⟨g y, (mapValueAut_rTensor f g y).symm⟩
  · intro h
    let i := f.toLinearMap.rTensor M
    have hi (a : A) (x : A ⊗[R] M) : i (a • x) = f a • i x := f.rTensor_toLinearMap_apply_smul a x
    let e : A ⊗[R] M ≃ A ⊗[R] M := (Equiv.ofInjective i hf).trans <|
      (g.toEquiv.subtypeEquiv fun x ↦ (h x).symm).trans (Equiv.ofInjective i hf).symm
    have he (x : A ⊗[R] M) : i (e x) = g (i x) :=
      Equiv.apply_ofInjective_symm hf _
    have hadd (x y : A ⊗[R] M) : e (x + y) = e x + e y :=
      hf (show i (e (x + y)) = i (e x + e y) by rw [he, map_add, map_add, map_add, he, he])
    have hsmul (a : A) (x : A ⊗[R] M) : e (a • x) = a • e x :=
      hf (show i (e (a • x)) = i (a • e x) by rw [he, hi, hi, map_smul, he])
    exact ⟨{ e with map_add' := hadd, map_smul' := hsmul },
      (eq_mapValueAut_iff.mpr fun x ↦ (he x).symm).symm⟩

theorem mapValueAut_comp (f : A →ₐ[R] B) (f' : B →ₐ[R] C) :
    mapValueAut (M := M) (f'.comp f) = (mapValueAut f').comp (mapValueAut f) :=
  MonoidHom.ext fun g ↦ LinearEquiv.mapValue_comp f f' g

end Semiring

@[simp]
theorem mapValueAut_id [CommSemiring A] [Algebra R A] :
    mapValueAut (AlgHom.id R A) = MonoidHom.id (A ⊗[R] M ≃ₗ[A] A ⊗[R] M) :=
  MonoidHom.ext fun g ↦ LinearEquiv.mapValue_id g

end Module.End
