/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Identity
public import TauCeti.CategoryTheory.Bicategory.Functor.Cat.Monoidal

/-!
# The tensor product of modules on schemes and its pullbacks

Pullback of modules on schemes is a pseudofunctor, `modulesPseudofunctor`, and each pullback functor
is strong monoidal. We record that the pseudofunctor is monoidal
(`CategoryTheory.Pseudofunctor.IsMonoidal`): the isomorphisms `(𝟙 X)^* M ≅ M` and
`(f ≫ g)^* M ≅ f^* g^* M` are compatible with tensor products. The same holds for the pseudofunctor
of quasi-coherent modules, `qcohPseudofunctor`.

## Main results

* `TauCeti.AlgebraicGeometry.Descent.isMonoidal_modulesPseudofunctor` and
  `TauCeti.AlgebraicGeometry.Descent.isMonoidal_qcohPseudofunctor`: the two pseudofunctors are
  monoidal.
-/

public section

noncomputable section

universe u

open CategoryTheory Opposite MonoidalCategory AlgebraicGeometry
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

namespace TauCeti.AlgebraicGeometry.Descent

/-- The monoidal category of modules on a scheme, as a value of `modulesPseudofunctor`. -/
instance monoidalCategoryModulesPseudofunctorObj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    MonoidalCategory (modulesPseudofunctor.obj T) :=
  inferInstanceAs (MonoidalCategory T.as.unop.Modules)

/-- Pullback of modules is strong monoidal, as a value of `modulesPseudofunctor`. -/
instance monoidalModulesPseudofunctorMap {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') :
    (modulesPseudofunctor.map f).toFunctor.Monoidal :=
  inferInstanceAs (Scheme.Modules.pullback f.as.unop).Monoidal

/-- The unit comparison of `modulesPseudofunctor.map f` is that of the pullback functor. -/
@[simp]
lemma modulesPseudofunctor_map_ε {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') :
    ε (modulesPseudofunctor.map f).toFunctor = ε (Scheme.Modules.pullback f.as.unop) :=
  (rfl)

/-- The inverse unit comparison of `modulesPseudofunctor.map f` is that of the pullback functor. -/
@[simp]
lemma modulesPseudofunctor_map_η {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') :
    η (modulesPseudofunctor.map f).toFunctor = η (Scheme.Modules.pullback f.as.unop) :=
  (rfl)

/-- The tensor comparison of `modulesPseudofunctor.map f` is that of the pullback functor. -/
@[simp]
lemma modulesPseudofunctor_map_μ {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T')
    (M N : T.as.unop.Modules) :
    μ (modulesPseudofunctor.map f).toFunctor M N =
      μ (Scheme.Modules.pullback f.as.unop) M N :=
  (rfl)

/-- The inverse tensor comparison of `modulesPseudofunctor.map f` is that of the pullback
functor. -/
@[simp]
lemma modulesPseudofunctor_map_δ {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T')
    (M N : T.as.unop.Modules) :
    δ (modulesPseudofunctor.map f).toFunctor M N =
      δ (Scheme.Modules.pullback f.as.unop) M N :=
  (rfl)

/-- The pseudofunctor of modules on schemes is monoidal. -/
instance isMonoidal_modulesPseudofunctor : modulesPseudofunctor.{u}.IsMonoidal :=
  -- The monoidal structures on `modulesPseudofunctor.map` are those of the pullback functors, by
  -- definition of the instance `monoidalModulesPseudofunctorMap`.
  .of_natTrans
    (fun T ↦ by
      rw [modulesPseudofunctor_mapId_hom_toNatTrans]
      exact inferInstanceAs (Scheme.Modules.pullbackId T.as.unop).hom.IsMonoidal)
    (fun f g ↦ by
      rw [modulesPseudofunctor_mapComp_hom_toNatTrans]
      exact inferInstanceAs (Scheme.Modules.pullbackComp g.as.unop f.as.unop).inv.IsMonoidal)

/-- Quasi-coherent modules are closed under tensor products and contain the unit. -/
instance isMonoidal_isQuasicoherent_prop (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (isQuasicoherent.{u}.prop T).IsMonoidal :=
  inferInstanceAs (ObjectProperty.IsMonoidal (C := T.as.unop.Modules)
    (SheafOfModules.isQuasicoherent T.as.unop.ringCatSheaf))

/-- The monoidal category of quasi-coherent modules on a scheme, as a value of
`qcohPseudofunctor`. -/
instance monoidalCategoryQcohPseudofunctorObj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    MonoidalCategory (qcohPseudofunctor.obj T) :=
  inferInstanceAs (MonoidalCategory (isQuasicoherent.fullsubcategory.obj T))

/-- Pullback of quasi-coherent modules is strong monoidal, as a value of `qcohPseudofunctor`. -/
instance monoidalQcohPseudofunctorMap {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') :
    (qcohPseudofunctor.map f).toFunctor.Monoidal :=
  inferInstanceAs (isQuasicoherent.fullsubcategory.map f).toFunctor.Monoidal

/-- The pseudofunctor of quasi-coherent modules on schemes is monoidal. -/
instance isMonoidal_qcohPseudofunctor : qcohPseudofunctor.{u}.IsMonoidal :=
  inferInstanceAs isQuasicoherent.{u}.fullsubcategory.IsMonoidal

/-- The unit comparison of the pullback of quasi-coherent modules is that of the pullback of
modules. -/
@[simp]
lemma qcohPseudofunctor_map_ε_hom {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') :
    (ε (qcohPseudofunctor.map f).toFunctor).hom = ε (Scheme.Modules.pullback f.as.unop) :=
  -- `qcohPseudofunctor` is this full sub-pseudofunctor by definition.
  isQuasicoherent.fullsubcategory_map_ε_hom f

/-- The tensor comparison of the pullback of quasi-coherent modules is that of the pullback of
modules. -/
@[simp]
lemma qcohPseudofunctor_map_μ_hom {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T')
    (M N : QuasicoherentSheaf T.as.unop) :
    (μ (qcohPseudofunctor.map f).toFunctor M N).hom =
      μ (Scheme.Modules.pullback f.as.unop) M.obj N.obj :=
  -- `qcohPseudofunctor` is this full sub-pseudofunctor by definition.
  isQuasicoherent.fullsubcategory_map_μ_hom f M N

/-- The inverse unit comparison of the pullback of quasi-coherent modules is that of the pullback of
modules. -/
@[simp]
lemma qcohPseudofunctor_map_η_hom {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') :
    (η (qcohPseudofunctor.map f).toFunctor).hom = η (Scheme.Modules.pullback f.as.unop) :=
  -- `qcohPseudofunctor` is this full sub-pseudofunctor by definition.
  isQuasicoherent.fullsubcategory_map_η_hom f

/-- The inverse tensor comparison of the pullback of quasi-coherent modules is that of the pullback
of modules. -/
@[simp]
lemma qcohPseudofunctor_map_δ_hom {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T')
    (M N : QuasicoherentSheaf T.as.unop) :
    (δ (qcohPseudofunctor.map f).toFunctor M N).hom =
      δ (Scheme.Modules.pullback f.as.unop) M.obj N.obj :=
  -- `qcohPseudofunctor` is this full sub-pseudofunctor by definition.
  isQuasicoherent.fullsubcategory_map_δ_hom f M N

end TauCeti.AlgebraicGeometry.Descent
