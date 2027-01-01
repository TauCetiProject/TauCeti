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

* `TauCeti.AlgebraicGeometry.Descent.monoidalCompQcohPseudofunctorObj`: if `F` and
  `G : D ⥤ QuasicoherentSheaf X` are strong monoidal, then so is `F ⋙ G` with values in the fibre of
  `qcohPseudofunctor` over `X`. The instances `laxMonoidalCompQcohPseudofunctorObj` and
  `oplaxMonoidalCompQcohPseudofunctorObj` are for lax and oplax monoidal `F` and `G`. The lemmas
  `comp_qcohPseudofunctor_obj_ε`, `comp_qcohPseudofunctor_obj_μ`, `comp_qcohPseudofunctor_obj_η`
  and `comp_qcohPseudofunctor_obj_δ` express the comparison maps by those of `F` and `G`.
* `TauCeti.AlgebraicGeometry.Descent.isMonoidal_modulesPseudofunctor` and
  `TauCeti.AlgebraicGeometry.Descent.isMonoidal_qcohPseudofunctor`: the two pseudofunctors are
  monoidal.
* `TauCeti.AlgebraicGeometry.Descent.monoidalCompQcohPseudofunctorMap`: a strong monoidal functor to
  quasi-coherent modules, followed by pullback, is strong monoidal. The instances
  `laxMonoidalCompQcohPseudofunctorMap` and `oplaxMonoidalCompQcohPseudofunctorMap` are for lax and
  oplax monoidal functors.
* `TauCeti.AlgebraicGeometry.Descent.comp_qcohPseudofunctor_map_ε` and
  `TauCeti.AlgebraicGeometry.Descent.comp_qcohPseudofunctor_map_μ` for lax monoidal functors, and
  `comp_qcohPseudofunctor_map_η` and `comp_qcohPseudofunctor_map_δ` for oplax monoidal functors: the
  comparison maps of this composite.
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

section Composite

-- The fibre `qcohPseudofunctor.obj (.mk (op X))` is `QuasicoherentSheaf X` by definition, but `rw`,
-- `simp` and instance search do not identify the two. Descent data and representations have their
-- underlying objects in the fibre, so this section treats `F ⋙ G` as a functor to the fibre.

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  {X : Scheme.{u}} (F : C ⥤ D) (G : D ⥤ QuasicoherentSheaf X)

/-- If `F` and `G : D ⥤ QuasicoherentSheaf X` are lax monoidal, then so is `F ⋙ G` with values in
the fibre of `qcohPseudofunctor` over `X`. -/
instance laxMonoidalCompQcohPseudofunctorObj [F.LaxMonoidal] [G.LaxMonoidal] :
    (F ⋙ G : C ⥤ qcohPseudofunctor.{u}.obj (.mk (op X))).LaxMonoidal :=
  inferInstanceAs (F ⋙ G).LaxMonoidal

/-- If `F` and `G : D ⥤ QuasicoherentSheaf X` are oplax monoidal, then so is `F ⋙ G` with values in
the fibre of `qcohPseudofunctor` over `X`. -/
instance oplaxMonoidalCompQcohPseudofunctorObj [F.OplaxMonoidal] [G.OplaxMonoidal] :
    (F ⋙ G : C ⥤ qcohPseudofunctor.{u}.obj (.mk (op X))).OplaxMonoidal :=
  inferInstanceAs (F ⋙ G).OplaxMonoidal

/-- If `F` and `G : D ⥤ QuasicoherentSheaf X` are strong monoidal, then so is `F ⋙ G` with values in
the fibre of `qcohPseudofunctor` over `X`. -/
instance monoidalCompQcohPseudofunctorObj [F.Monoidal] [G.Monoidal] :
    (F ⋙ G : C ⥤ qcohPseudofunctor.{u}.obj (.mk (op X))).Monoidal :=
  inferInstanceAs (F ⋙ G).Monoidal

-- After the identification of the fibre with `QuasicoherentSheaf X`, the next four statements are
-- `Functor.LaxMonoidal.comp_ε` and its analogues.

/-- The unit comparison of `F ⋙ G`, with values in the fibre of `qcohPseudofunctor`, is that of `G`
followed by the image under `G` of that of `F`. -/
@[simp]
theorem comp_qcohPseudofunctor_obj_ε [F.LaxMonoidal] [G.LaxMonoidal] :
    ε (F ⋙ G : C ⥤ qcohPseudofunctor.{u}.obj (.mk (op X))) = ε G ≫ G.map (ε F) :=
  Functor.LaxMonoidal.comp_ε F G

/-- The tensor comparison of `F ⋙ G`, with values in the fibre of `qcohPseudofunctor`, is that of
`G` followed by the image under `G` of that of `F`. -/
@[simp]
theorem comp_qcohPseudofunctor_obj_μ [F.LaxMonoidal] [G.LaxMonoidal] (Y Z : C) :
    μ (F ⋙ G : C ⥤ qcohPseudofunctor.{u}.obj (.mk (op X))) Y Z =
      μ G (F.obj Y) (F.obj Z) ≫ G.map (μ F Y Z) :=
  Functor.LaxMonoidal.comp_μ F G Y Z

/-- The oplax unit comparison of `F ⋙ G`, with values in the fibre of `qcohPseudofunctor`, is the
image under `G` of that of `F` followed by that of `G`. -/
@[simp]
theorem comp_qcohPseudofunctor_obj_η [F.OplaxMonoidal] [G.OplaxMonoidal] :
    η (F ⋙ G : C ⥤ qcohPseudofunctor.{u}.obj (.mk (op X))) = G.map (η F) ≫ η G :=
  Functor.OplaxMonoidal.comp_η F G

/-- The oplax tensor comparison of `F ⋙ G`, with values in the fibre of `qcohPseudofunctor`, is
the image under `G` of that of `F` followed by that of `G`. -/
@[simp]
theorem comp_qcohPseudofunctor_obj_δ [F.OplaxMonoidal] [G.OplaxMonoidal] (Y Z : C) :
    δ (F ⋙ G : C ⥤ qcohPseudofunctor.{u}.obj (.mk (op X))) Y Z =
      G.map (δ F Y Z) ≫ δ G (F.obj Y) (F.obj Z) :=
  Functor.OplaxMonoidal.comp_δ F G Y Z

end Composite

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

section Composite

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y : Scheme.{u}}
  (A : C ⥤ QuasicoherentSheaf Y) (f : X ⟶ Y)

-- Instance search for composites doesn't identify the categories `QuasicoherentSheaf Y` and
-- `qcohPseudofunctor.obj (.mk (op Y))`, which agree by definition. For a morphism of
-- `LocallyDiscrete Schemeᵒᵖ` in place of `f`, it doesn't find the next three instances either.

/-- The composite of a lax monoidal functor to `QuasicoherentSheaf Y` with pullback along
`f : X ⟶ Y` is lax monoidal. -/
instance laxMonoidalCompQcohPseudofunctorMap [A.LaxMonoidal] :
    (A ⋙ (qcohPseudofunctor.map f.op.toLoc).toFunctor).LaxMonoidal :=
  @Functor.LaxMonoidal.comp _ _ _ _ _ _ _ _ _ A (qcohPseudofunctor.map f.op.toLoc).toFunctor _
    (monoidalQcohPseudofunctorMap f.op.toLoc).toLaxMonoidal

/-- The composite of an oplax monoidal functor to `QuasicoherentSheaf Y` with pullback along
`f : X ⟶ Y` is oplax monoidal. -/
instance oplaxMonoidalCompQcohPseudofunctorMap [A.OplaxMonoidal] :
    (A ⋙ (qcohPseudofunctor.map f.op.toLoc).toFunctor).OplaxMonoidal :=
  @Functor.OplaxMonoidal.comp _ _ _ _ _ _ _ _ _ A (qcohPseudofunctor.map f.op.toLoc).toFunctor _
    (monoidalQcohPseudofunctorMap f.op.toLoc).toOplaxMonoidal

/-- The composite of a strong monoidal functor to `QuasicoherentSheaf Y` with pullback along
`f : X ⟶ Y` is strong monoidal. -/
instance monoidalCompQcohPseudofunctorMap [A.Monoidal] :
    (A ⋙ (qcohPseudofunctor.map f.op.toLoc).toFunctor).Monoidal :=
  @Functor.Monoidal.instComp _ _ _ _ _ _ _ _ _ A (qcohPseudofunctor.map f.op.toLoc).toFunctor _
    (monoidalQcohPseudofunctorMap f.op.toLoc)

-- `rw` and `simp` don't apply `Functor.LaxMonoidal.comp_ε` and its analogues to these composites,
-- since the two names of the middle category agree only by definition.
-- After this identification the four statements are those lemmas, which hold by definition.

/-- The unit comparison of a composite with pullback along `f`. -/
@[simp]
lemma comp_qcohPseudofunctor_map_ε [A.LaxMonoidal] :
    ε (A ⋙ (qcohPseudofunctor.map f.op.toLoc).toFunctor) =
      ε (qcohPseudofunctor.map f.op.toLoc).toFunctor ≫
        (qcohPseudofunctor.map f.op.toLoc).toFunctor.map (ε A) :=
  (rfl)

/-- The tensor comparison of a composite with pullback along `f`. -/
@[simp]
lemma comp_qcohPseudofunctor_map_μ [A.LaxMonoidal] (V W : C) :
    μ (A ⋙ (qcohPseudofunctor.map f.op.toLoc).toFunctor) V W =
      μ (qcohPseudofunctor.map f.op.toLoc).toFunctor (A.obj V) (A.obj W) ≫
        (qcohPseudofunctor.map f.op.toLoc).toFunctor.map (μ A V W) :=
  (rfl)

/-- The oplax unit comparison of a composite with pullback along `f`. -/
@[simp]
lemma comp_qcohPseudofunctor_map_η [A.OplaxMonoidal] :
    η (A ⋙ (qcohPseudofunctor.map f.op.toLoc).toFunctor) =
      (qcohPseudofunctor.map f.op.toLoc).toFunctor.map (η A) ≫
        η (qcohPseudofunctor.map f.op.toLoc).toFunctor :=
  (rfl)

/-- The oplax tensor comparison of a composite with pullback along `f`. -/
@[simp]
lemma comp_qcohPseudofunctor_map_δ [A.OplaxMonoidal] (V W : C) :
    δ (A ⋙ (qcohPseudofunctor.map f.op.toLoc).toFunctor) V W =
      (qcohPseudofunctor.map f.op.toLoc).toFunctor.map (δ A V W) ≫
        δ (qcohPseudofunctor.map f.op.toLoc).toFunctor (A.obj V) (A.obj W) :=
  (rfl)

end Composite

end TauCeti.AlgebraicGeometry.Descent
