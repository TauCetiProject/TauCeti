/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Isomorphisms of finitely generated comodules from bijective morphisms

The inverse of a bijective morphism of comodules is a morphism of comodules. So a bijective morphism
of finitely generated comodules is an isomorphism in the category `TauCeti.FGComoduleCat`.

## Main declarations

* `TauCeti.FGComoduleCat.isoOfBijective`: a bijective comodule morphism as an isomorphism.
* `TauCeti.FGComoduleCat.nonempty_iso_iff_exists_hom_bijective`: two finitely generated comodules
  are isomorphic objects exactly when there is a bijective comodule morphism between them.
* `TauCeti.FGComoduleCat.forget_reflectsIsomorphisms`: the forgetful functor reflects isomorphisms.
-/

public section

open CategoryTheory

namespace TauCeti.FGComoduleCat

universe u v w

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

/-- A morphism of finite comodules whose underlying function is an isomorphism is an isomorphism. -/
instance forget_reflectsIsomorphisms :
    (forget (FGComoduleCat.{u, v, w} R C)).ReflectsIsomorphisms :=
  -- The forgetful functor factors through the inclusion into all comodules, by definition.
  inferInstanceAs (incl ⋙ forget (ComoduleCat.{u, v, w} R C)).ReflectsIsomorphisms

end TauCeti.FGComoduleCat
