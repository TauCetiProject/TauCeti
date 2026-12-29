/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Action.Sheaf
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.ToAction

/-!
# Sheaves of equivariant functions into a representation

For a functor `F` to `G`-sets, sections on `S` are the invariants of `ρ.funLeft (F.obj S).V`.
The finite continuous site uses `F = ContAction.toAction G` and the smooth site uses
`F = (Action.isSmooth G).ι`. The forgetful isomorphism identifies them with
equivariant maps into `ρ.toAction`.
Descent for those maps therefore gives descent for the modules of sections.

## Main declarations

* `Functor.modulePresheaf` restricts sections by precomposition.
* `Functor.modulePresheafMap` acts by postcomposition with an intertwiner.
* `Functor.moduleSheaf` bundles the presheaf when the underlying maps form a sheaf.
* `Functor.moduleSheafFunctor` makes this construction functorial in the representation.
-/

public section

open CategoryTheory Opposite

universe u

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {G : Type*} [Group G] (F : C ⥤ Action (Type u) G)
  {Λ : Type*} [CommRing Λ] {M : Type u} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ G M)

/-- The presheaf of equivariant functions, with restriction by precomposition. -/
noncomputable def modulePresheaf : Cᵒᵖ ⥤ ModuleCat.{u} Λ where
  obj S := ModuleCat.of Λ (ρ.funLeft (F.obj S.unop).V).invariants
  map f := ModuleCat.ofHom <|
    (LinearMap.funLeft Λ M (F.map f.unop).toMulActionHom).restrict fun φ hφ ↦
      (Representation.mem_invariants_funLeft_iff ρ).2 fun g s ↦ by
        rw [LinearMap.funLeft_apply, LinearMap.funLeft_apply,
          (F.map f.unop).toMulActionHom.map_smul]
        exact (Representation.mem_invariants_funLeft_iff ρ).1 hφ g _
  map_id S := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply Subtype.ext
    funext s
    -- Evaluate the action map before applying the section, avoiding transport of invariance.
    exact congrArg (fun a : F.obj S.unop ⟶ F.obj S.unop ↦ φ.val (a.hom s))
      ((congrArg F.map (unop_id (X := S))).trans (F.map_id S.unop))
  map_comp {S T U} f k := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply Subtype.ext
    funext s
    -- The composite action map evaluates by applying the two maps in reverse site order.
    exact congrArg (fun a : F.obj U.unop ⟶ F.obj S.unop ↦ φ.val (a.hom s))
      ((congrArg F.map (unop_comp (f := f) (g := k))).trans (F.map_comp k.unop f.unop))

/-- The sections over a site object as equivariant functions. -/
noncomputable def modulePresheafObjEquiv (S : C) :
    (modulePresheaf F ρ).obj (op S) ≃ₗ[Λ] (ρ.funLeft (F.obj S).V).invariants :=
  LinearEquiv.refl _ _

/-- Restricting a section evaluates it at the image of the point. -/
@[simp]
theorem modulePresheafObjEquiv_map_apply {S T : C} (f : T ⟶ S)
    (φ : (modulePresheaf F ρ).obj (op S)) (t : (F.obj T).V) :
    (modulePresheafObjEquiv F ρ T ((modulePresheaf F ρ).map f.op φ)).val t =
      (modulePresheafObjEquiv F ρ S φ).val ((F.map f).hom t) :=
  (rfl)

/-- Sections are determined by their values. -/
theorem modulePresheafObj_ext {S : C} {φ ψ : (modulePresheaf F ρ).obj (op S)}
    (h : ∀ s, (modulePresheafObjEquiv F ρ S φ).val s = (modulePresheafObjEquiv F ρ S ψ).val s) :
    φ = ψ :=
  (modulePresheafObjEquiv F ρ S).injective (Subtype.ext (funext h))

/-- Forgetting the module structure gives the presheaf of maps to the underlying action. -/
noncomputable def modulePresheafCompForgetIso :
    modulePresheaf F ρ ⋙ forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u} ⋙
      CategoryTheory.forget AddCommGrpCat.{u} ≅ (Presheaf.restrictedYoneda F).obj ρ.toAction :=
  -- The action on M in ρ.toAction is MulAction.compHom M ρ, so g acts by ρ g.
  -- Both directions and restriction keep the same function.
  NatIso.ofComponents (fun S ↦ Equiv.toIso
    { toFun φ := Action.Hom.ofMulActionHom
        (⟨φ.val, (Representation.mem_invariants_funLeft_iff ρ).1 φ.property⟩ :
          (F.obj S.unop).V →[G] ρ.toAction.V)
      invFun φ :=
        let ψ : (F.obj S.unop).V →[G] ρ.toAction.V := φ.toMulActionHom
        ⟨ψ, (Representation.mem_invariants_funLeft_iff ρ).2 ψ.map_smul'⟩
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ ↦ rfl

/-- Under `modulePresheafCompForgetIso`, a section keeps its values. -/
-- Use this evaluation explicitly: simp first rewrites the source of the composite
-- forgetful functor by Functor.comp_obj and ModuleCat.forget₂_obj.
theorem homEquivMulActionHom_modulePresheafCompForgetIso (S : C)
    (φ : (modulePresheaf F ρ).obj (op S)) (s : (F.obj S).V) :
    Action.homEquivMulActionHom (X := F.obj S) (Y := ρ.toAction)
        ((modulePresheafCompForgetIso F ρ).hom.app (op S) φ) s =
      (modulePresheafObjEquiv F ρ S φ).val s := by
  rw [Action.homEquivMulActionHom_apply, Action.Hom.toMulActionHom_apply]
  -- The comparison uses ofMulActionHom on the same underlying function.
  exact Action.Hom.ofMulActionHom_hom_apply _ s

variable {J : GrothendieckTopology C}

/-- Descent for equivariant maps implies descent for equivariant functions as modules. -/
theorem isSheaf_modulePresheaf
    (h : Presheaf.IsSheaf J ((Presheaf.restrictedYoneda F).obj ρ.toAction)) :
    Presheaf.IsSheaf J (modulePresheaf F ρ) :=
  Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
    (Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{u})
      ((Presheaf.isSheaf_of_iso_iff (modulePresheafCompForgetIso F ρ)).2 h))

/-- The sheaf of equivariant functions when the underlying maps form a sheaf. -/
-- The public map_hom equality needs the underlying presheaf of each sheaf
-- in its source and target types, before the equality can be stated.
@[expose]
noncomputable def moduleSheaf
    (h : Presheaf.IsSheaf J ((Presheaf.restrictedYoneda F).obj ρ.toAction)) :
    Sheaf J (ModuleCat.{u} Λ) :=
  ⟨modulePresheaf F ρ, isSheaf_modulePresheaf F ρ h⟩

/-- The underlying presheaf of the sheaf of equivariant functions. -/
@[simp]
theorem moduleSheaf_obj (h : Presheaf.IsSheaf J ((Presheaf.restrictedYoneda F).obj ρ.toAction)) :
    (moduleSheaf F ρ h).obj = modulePresheaf F ρ :=
  (rfl)

section Map

variable {ρ} {N : Type u} {P : Type u} [AddCommGroup N] [Module Λ N] [AddCommGroup P] [Module Λ P]
  {ρ' : Representation Λ G N} {ρ'' : Representation Λ G P}

/-- An intertwining map acts by postcomposition on equivariant sections. -/
noncomputable def modulePresheafMap (f : ρ.IntertwiningMap ρ') :
    modulePresheaf F ρ ⟶ modulePresheaf F ρ' :=
  { app S := ModuleCat.ofHom <|
      (f.toLinearMap.compLeft _).restrict fun φ hφ ↦
        (Representation.mem_invariants_funLeft_iff ρ').2 fun g s ↦ by
          simp only [LinearMap.compLeft_apply, Function.comp_apply,
            (Representation.mem_invariants_funLeft_iff ρ).1 hφ]
          exact f.isIntertwining _ _ g (φ s)
    naturality _ _ _ := rfl }

/-- Evaluation of the induced map of presheaves. -/
@[simp]
theorem modulePresheafObjEquiv_modulePresheafMap_app (f : ρ.IntertwiningMap ρ') (S : C)
    (φ : (modulePresheaf F ρ).obj (op S)) (s : (F.obj S).V) :
    (modulePresheafObjEquiv F ρ' S ((modulePresheafMap F f).app (op S) φ)).val s =
      f ((modulePresheafObjEquiv F ρ S φ).val s) :=
  (rfl)

variable (ρ) in
/-- The identity intertwiner induces the identity on sections. -/
@[simp]
theorem modulePresheafMap_id :
    modulePresheafMap F (Representation.IntertwiningMap.id ρ) = 𝟙 (modulePresheaf F ρ) :=
  (rfl)

/-- Postcomposition preserves composition. -/
@[simp]
theorem modulePresheafMap_comp (f : ρ.IntertwiningMap ρ') (f' : ρ'.IntertwiningMap ρ'') :
    modulePresheafMap F (f'.comp f) = modulePresheafMap F f ≫ modulePresheafMap F f' :=
  (rfl)

end Map

variable (Λ) in
/-- Representations give module sheaves when maps into their underlying actions satisfy descent. -/
-- The finite-site equivalence states its unit directly on the presheaves
-- of equivariant functions. Its type needs the functor's object formula.
@[expose]
noncomputable def moduleSheafFunctor
   
    (h : ∀ V : Rep.{u} Λ G, Presheaf.IsSheaf J ((Presheaf.restrictedYoneda F).obj V.ρ.toAction)) :
    Rep.{u} Λ G ⥤ Sheaf J (ModuleCat.{u} Λ) where
  obj V := moduleSheaf F V.ρ (h V)
  map f := ObjectProperty.homMk (modulePresheafMap F f.hom)
  map_id V := ObjectProperty.hom_ext _ (modulePresheafMap_id F V.ρ)
  map_comp f g := ObjectProperty.hom_ext _ (modulePresheafMap_comp F f.hom g.hom)

/-- The functor assigns the sheaf of equivariant functions to a representation. -/
@[simp]
theorem moduleSheafFunctor_obj
    (h : ∀ V : Rep.{u} Λ G, Presheaf.IsSheaf J ((Presheaf.restrictedYoneda F).obj V.ρ.toAction))
    (V : Rep.{u} Λ G) :
    (moduleSheafFunctor F Λ h).obj V = moduleSheaf F V.ρ (h V) :=
  (rfl)

/-- The map of sheaves acts by postcomposition with the intertwiner. -/
@[simp]
theorem moduleSheafFunctor_map_hom
    (h : ∀ V : Rep.{u} Λ G, Presheaf.IsSheaf J ((Presheaf.restrictedYoneda F).obj V.ρ.toAction))
    {V W : Rep.{u} Λ G} (f : V ⟶ W) :
    ((moduleSheafFunctor F Λ h).map f).hom = modulePresheafMap F f.hom :=
  (rfl)

end CategoryTheory.Functor
