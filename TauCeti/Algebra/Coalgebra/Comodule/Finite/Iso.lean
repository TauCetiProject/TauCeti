/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Isomorphisms of finitely generated comodules from bijective maps

The inverse of a bijective morphism of comodules is a morphism of comodules. So a bijective morphism
of finitely generated comodules is an isomorphism in the category `TauCeti.FGComoduleCat`. Over a
bialgebra, a comodule with coaction `x ↦ x ⊗ 1` whose underlying module is isomorphic to `R` is
isomorphic to the unit comodule.

## Main declarations

* `TauCeti.FGComoduleCat.isoOfBijective`: a bijective comodule morphism as an isomorphism.
* `TauCeti.FGComoduleCat.nonempty_iso_iff_exists_hom_bijective`: two finitely generated comodules
  are isomorphic objects exactly when there is a bijective comodule morphism between them.
* `LinearEquiv.toFGComoduleCatTensorUnitIso`: a linear equivalence from a comodule with
  trivial coaction to `R`, as an isomorphism to the unit comodule.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v w

section Coalgebra

variable {R : Type u} {C : Type v} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- A bijective morphism of finitely generated comodules, as an isomorphism of
`TauCeti.FGComoduleCat`. -/
noncomputable def isoOfBijective {M N : FGComoduleCat.{u, v, w} R C} (f : Comodule.Hom R C M N)
    (hf : Function.Bijective f) : M ≅ N :=
  isoOfLinearEquiv (LinearEquiv.ofBijective f.toLinearMap hf) f.map_coact

/-- The forward morphism of `FGComoduleCat.isoOfBijective` is the given one. -/
@[simp]
theorem isoOfBijective_hom {M N : FGComoduleCat.{u, v, w} R C} (f : Comodule.Hom R C M N)
    (hf : Function.Bijective f) : (isoOfBijective f hf).hom = ofHom f := by
  ext m
  exact LinearMap.congr_fun
    (isoOfLinearEquiv_hom_toLinearMap (LinearEquiv.ofBijective f.toLinearMap hf) f.map_coact) m

/-- Two finitely generated comodules are isomorphic objects exactly when there is a bijective
comodule morphism between them. -/
theorem nonempty_iso_iff_exists_hom_bijective {M N : FGComoduleCat.{u, v, w} R C} :
    Nonempty (M ≅ N) ↔ ∃ f : Comodule.Hom R C M N, Function.Bijective f :=
  ⟨fun ⟨e⟩ ↦ ⟨e.hom.hom, ConcreteCategory.bijective_of_isIso e.hom⟩,
    fun ⟨f, hf⟩ ↦ ⟨isoOfBijective f hf⟩⟩

end Coalgebra

section Bialgebra

variable {R : Type u} [CommSemiring R] {C : Type v} [Semiring C] [Bialgebra R C]
  {X : FGComoduleCat.{u, v, u} R C}

/-- A comodule with coaction `x ↦ x ⊗ 1` and a linear equivalence to `R` is isomorphic to the unit
comodule. -/
noncomputable def _root_.LinearEquiv.toFGComoduleCatTensorUnitIso (e : X ≃ₗ[R] R)
    (hX : ∀ x : X, Comodule.coact (R := R) (C := C) x = x ⊗ₜ 1) :
    X ≅ 𝟙_ (FGComoduleCat.{u, v, u} R C) :=
  isoOfLinearEquiv (N := 𝟙_ (FGComoduleCat.{u, v, u} R C)) e <| LinearMap.ext fun x ↦
    (congrArg (TensorProduct.map e.toLinearMap .id) (hX x)).trans
      (tensorUnit_coact_apply (e x)).symm

/-- The forward map of `LinearEquiv.toFGComoduleCatTensorUnitIso` is the given linear
equivalence. -/
@[simp]
theorem _root_.LinearEquiv.toFGComoduleCatTensorUnitIso_hom_apply (e : X ≃ₗ[R] R)
    (hX : ∀ x : X, Comodule.coact (R := R) (C := C) x = x ⊗ₜ 1) (x : X) :
    (e.toFGComoduleCatTensorUnitIso hX).hom x = e x :=
  isoOfLinearEquiv_hom_apply ..

/-- The inverse map of `LinearEquiv.toFGComoduleCatTensorUnitIso` is the inverse linear
equivalence. -/
@[simp]
theorem _root_.LinearEquiv.toFGComoduleCatTensorUnitIso_inv_apply (e : X ≃ₗ[R] R)
    (hX : ∀ x : X, Comodule.coact (R := R) (C := C) x = x ⊗ₜ 1) (r : R) :
    (e.toFGComoduleCatTensorUnitIso hX).inv r = e.symm r :=
  isoOfLinearEquiv_inv_apply ..

end Bialgebra

end TauCeti.FGComoduleCat
