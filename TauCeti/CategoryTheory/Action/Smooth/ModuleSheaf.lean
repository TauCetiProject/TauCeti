/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Action.ModuleSheaf
public import TauCeti.CategoryTheory.Action.Smooth.Site
public import TauCeti.RepresentationTheory.Smooth.Category
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory

/-!
# Sheaves of modules on smooth sets

Equivariant maps into any `G`-set form a sheaf on the jointly surjective site of smooth
`G`-sets. For any representation `ρ`, the presheaf `modulePresheaf ρ` assigns to each smooth
`G`-set `S` the `Λ`-module of equivariant maps from `S` into `ρ`. It is a sheaf even when
the representation is not smooth. On smooth representations this gives a functor to
module sheaves on the site that models the classifying stack of `G`.

## Main declarations

* `Action.SmoothSet.modulePresheaf` uses precomposition as restriction.
* `Action.SmoothSet.isSheaf_modulePresheaf` proves descent for the jointly surjective topology.
* `TauCeti.SmoothRep.moduleSheafFunctor` sends smooth representations to sheaves of modules.

The functor uses `Action.moduleSheaf` with the inclusion of smooth sets into `G`-sets.
-/

public section

open CategoryTheory Limits Opposite ConcreteCategory

universe u

namespace Action.SmoothSet

variable {G : Type u} [Group G] [TopologicalSpace G]
  {Λ : Type*} [CommRing Λ] {M : Type u} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ G M)

variable (G) in
/-- The presheaf of equivariant maps to a `G`-set, functorial in the target. -/
def homPresheaf : Action (Type u) G ⥤ (SmoothSet G)ᵒᵖ ⥤ Type u :=
  Action.homPresheaf (Action.isSmooth G).ι

/-- A section of `(homPresheaf G).obj X` over `S` is a `G`-map from `S` to `X`. -/
noncomputable def homPresheafObjEquiv (X : Action (Type u) G) (S : SmoothSet G) :
    ((homPresheaf G).obj X).obj (op S) ≃ (S.obj.V →[G] X.V) :=
  Action.homPresheafObjEquiv (Action.isSmooth G).ι X S

/-- Restriction of `G`-maps is precomposition. -/
@[simp]
theorem homPresheafObjEquiv_map (X : Action (Type u) G) {S T : SmoothSet G}
    (f : T ⟶ S) (φ : ((homPresheaf G).obj X).obj (op S)) (t : T.obj.V) :
    homPresheafObjEquiv X T (((homPresheaf G).obj X).map f.op φ) t =
      homPresheafObjEquiv X S φ (f.hom.toMulActionHom t) :=
  Action.homPresheafObjEquiv_map (Action.isSmooth G).ι X f φ t

/-- A morphism of `G`-sets acts on `G`-maps into its source by postcomposition. -/
@[simp]
theorem homPresheafObjEquiv_map_app {X Y : Action (Type u) G} (f : X ⟶ Y)
    (S : SmoothSet G) (φ : ((homPresheaf G).obj X).obj (op S))
    (s : S.obj.V) :
    homPresheafObjEquiv Y S (((homPresheaf G).map f).app (op S) φ) s =
      f.hom (homPresheafObjEquiv X S φ s) :=
  Action.homPresheafObjEquiv_map_app (Action.isSmooth G).ι f S φ s

/-- Sections of `(homPresheaf G).obj X` are determined by their values. -/
theorem homPresheafObj_ext {X : Action (Type u) G} {S : SmoothSet G}
    {φ ψ : ((homPresheaf G).obj X).obj (op S)}
    (h : ∀ s, homPresheafObjEquiv X S φ s = homPresheafObjEquiv X S ψ s) : φ = ψ :=
  Action.homPresheafObj_ext (Action.isSmooth G).ι h

/-- The concrete forgetful functor preserves pullbacks because it agrees with the site functor. -/
local instance {T U S : SmoothSet G} (f : T ⟶ S) (k : U ⟶ S) :
    PreservesLimit (cospan f k) (CategoryTheory.forget (SmoothSet G)) :=
  inferInstanceAs (PreservesLimit (cospan f k) (forgetToType G))

/-- Two points with equal images lift to their pullback. -/
private theorem exists_forgetToType_pullback {T U S : SmoothSet G} (f : T ⟶ S) (k : U ⟶ S)
    (t : T.obj.V) (v : U.obj.V) (h : (forgetToType G).map f t = (forgetToType G).map k v) :
    ∃ p : (forgetToType G).obj (pullback f k),
      (forgetToType G).map (pullback.fst f k) p = t ∧
      (forgetToType G).map (pullback.snd f k) p = v := by
  have fst := Concrete.pullbackMk_fst f k (x₁ := t) (x₂ := v) (h := h)
  have snd := Concrete.pullbackMk_snd f k (x₁ := t) (x₂ := v) (h := h)
  exact ⟨Concrete.pullbackMk f k t v h, fst, snd⟩

/-- Equivariant maps to any `G`-set form a sheaf on smooth sets. -/
theorem isSheaf_homPresheaf (X : Action (Type u) G) :
    Presheaf.IsSheaf (jointlySurjectivePretopology G).toGrothendieck
      ((homPresheaf G).obj X) :=
  Action.isSheaf_homPresheaf (Action.isSmooth G).ι
    (fun h ↦ mem_toGrothendieck_jointlySurjectivePretopology_iff.1 h)
    (fun f k t v h ↦ exists_forgetToType_pullback f k t v h) X

/-- The presheaf of equivariant functions, with restriction by precomposition. -/
noncomputable def modulePresheaf : (SmoothSet G)ᵒᵖ ⥤ ModuleCat.{u} Λ :=
  Action.modulePresheaf (Action.isSmooth G).ι ρ

/-- The sections over a smooth set as equivariant functions. -/
noncomputable def modulePresheafObjEquiv (S : SmoothSet G) :
    (modulePresheaf ρ).obj (op S) ≃ₗ[Λ] (ρ.funLeft S.obj.V).invariants :=
  Action.modulePresheafObjEquiv (Action.isSmooth G).ι ρ S

/-- Restricting a section evaluates it at the image of the point. -/
@[simp]
theorem modulePresheafObjEquiv_map_apply {S T : SmoothSet G} (f : T ⟶ S)
    (φ : (modulePresheaf ρ).obj (op S)) (t : T.obj.V) :
    (modulePresheafObjEquiv ρ T ((modulePresheaf ρ).map f.op φ)).val t =
      (modulePresheafObjEquiv ρ S φ).val (f.hom.toMulActionHom t) :=
  Action.modulePresheafObjEquiv_map_apply (Action.isSmooth G).ι ρ f φ t

/-- Sections are determined by their values. -/
theorem modulePresheafObj_ext {S : SmoothSet G} {φ ψ : (modulePresheaf ρ).obj (op S)}
    (h : ∀ s, (modulePresheafObjEquiv ρ S φ).val s = (modulePresheafObjEquiv ρ S ψ).val s) :
    φ = ψ :=
  Action.modulePresheafObj_ext (Action.isSmooth G).ι ρ h

/-- Forgetting the module structure gives the presheaf of maps to the underlying action. -/
noncomputable def modulePresheafCompForgetIso :
    modulePresheaf ρ ⋙ forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u} ⋙
      CategoryTheory.forget AddCommGrpCat.{u} ≅ (homPresheaf G).obj ρ.toAction :=
  Action.modulePresheafCompForgetIso (Action.isSmooth G).ι ρ

/-- Under `modulePresheafCompForgetIso`, a section keeps its values. -/
-- Use this evaluation explicitly: simp first rewrites the source of the composite
-- forgetful functor by Functor.comp_obj and ModuleCat.forget₂_obj.
theorem homPresheafObjEquiv_modulePresheafCompForgetIso (S : SmoothSet G)
    (φ : (modulePresheaf ρ).obj (op S)) (s : S.obj.V) :
    homPresheafObjEquiv ρ.toAction S ((modulePresheafCompForgetIso ρ).hom.app (op S) φ) s =
      (modulePresheafObjEquiv ρ S φ).val s :=
  Action.homPresheafObjEquiv_modulePresheafCompForgetIso (Action.isSmooth G).ι ρ S φ s

/-- Equivariant functions form a sheaf of modules for the jointly surjective topology. -/
theorem isSheaf_modulePresheaf :
    Presheaf.IsSheaf (jointlySurjectivePretopology G).toGrothendieck (modulePresheaf ρ) :=
  Action.isSheaf_modulePresheaf (Action.isSmooth G).ι ρ (isSheaf_homPresheaf ρ.toAction)

/-- The sheaf of equivariant functions with values in a representation. -/
-- The formula for the action on sections unfolds the underlying presheaf.
@[expose]
noncomputable def moduleSheaf :
    Sheaf (jointlySurjectivePretopology G).toGrothendieck (ModuleCat.{u} Λ) :=
  ⟨modulePresheaf ρ, isSheaf_modulePresheaf ρ⟩

/-- The underlying presheaf of the sheaf of equivariant functions. -/
@[simp]
theorem moduleSheaf_obj : (moduleSheaf ρ).obj = modulePresheaf ρ :=
  (rfl)

section Map

variable {ρ} {N : Type u} {P : Type u} [AddCommGroup N] [Module Λ N] [AddCommGroup P] [Module Λ P]
  {ρ' : Representation Λ G N} {ρ'' : Representation Λ G P}

/-- An intertwining map acts by postcomposition on equivariant sections. -/
noncomputable def modulePresheafMap (f : ρ.IntertwiningMap ρ') :
    modulePresheaf ρ ⟶ modulePresheaf ρ' :=
  Action.modulePresheafMap (Action.isSmooth G).ι f

/-- Evaluation of the induced map of presheaves. -/
@[simp]
theorem modulePresheafMap_app_apply (f : ρ.IntertwiningMap ρ') (S : SmoothSet G)
    (φ : (modulePresheaf ρ).obj (op S)) (s : S.obj.V) :
    (modulePresheafObjEquiv ρ' S ((modulePresheafMap f).app (op S) φ)).val s =
      f ((modulePresheafObjEquiv ρ S φ).val s) :=
  Action.modulePresheafMap_app_apply (Action.isSmooth G).ι f S φ s

variable (ρ) in
/-- The identity intertwiner induces the identity on sections. -/
@[simp]
theorem modulePresheafMap_id :
    modulePresheafMap (Representation.IntertwiningMap.id ρ) = 𝟙 (modulePresheaf ρ) :=
  Action.modulePresheafMap_id (Action.isSmooth G).ι ρ

/-- Postcomposition preserves composition. -/
@[simp]
theorem modulePresheafMap_comp (f : ρ.IntertwiningMap ρ') (f' : ρ'.IntertwiningMap ρ'') :
    modulePresheafMap (f'.comp f) = modulePresheafMap f ≫ modulePresheafMap f' :=
  Action.modulePresheafMap_comp (Action.isSmooth G).ι f f'

end Map

end Action.SmoothSet

namespace TauCeti.SmoothRep

open Action.SmoothSet

variable (Λ : Type*) [CommRing Λ] (G : Type u) [Group G] [TopologicalSpace G]

/-- The functor from smooth representations to sheaves of modules on smooth sets.
An intertwining map acts by postcomposition. -/
-- The formula for the action on sections unfolds the functor on objects.
@[expose]
noncomputable def moduleSheafFunctor :
    SmoothRep.{u} Λ G ⥤
      Sheaf (jointlySurjectivePretopology G).toGrothendieck (ModuleCat.{u} Λ) where
  obj V := moduleSheaf V.obj.ρ
  map f := ObjectProperty.homMk (modulePresheafMap f.hom.hom)
  map_id V := ObjectProperty.hom_ext _ (modulePresheafMap_id V.obj.ρ)
  map_comp f g := ObjectProperty.hom_ext _ (modulePresheafMap_comp f.hom.hom g.hom.hom)

variable {Λ G}

/-- The functor assigns the sheaf of equivariant functions to each smooth representation. -/
@[simp]
theorem moduleSheafFunctor_obj (V : SmoothRep.{u} Λ G) :
    (moduleSheafFunctor Λ G).obj V = moduleSheaf V.obj.ρ :=
  (rfl)

/-- The map of sheaves is induced by the underlying intertwiner. -/
@[simp]
theorem moduleSheafFunctor_map_hom {V W : SmoothRep.{u} Λ G} (f : V ⟶ W) :
    ((moduleSheafFunctor Λ G).map f).hom = modulePresheafMap f.hom.hom :=
  (rfl)

end TauCeti.SmoothRep
