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
`G`-sets. The inclusion of smooth sets gives a functor from representations to sheaves
of modules. Restricting its source gives `TauCeti.SmoothRep.moduleSheafFunctor`.
-/

public section

open CategoryTheory Limits Opposite ConcreteCategory

universe u

namespace Action.SmoothSet

variable {G : Type u} [Group G] [TopologicalSpace G]
  {Λ : Type*} [CommRing Λ] {M : Type u} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ G M)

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
      ((Action.homPresheaf (Action.isSmooth G).ι).obj X) :=
  -- SmoothSet.forgetToType forgets the action after the inclusion. Its map on
  -- points is therefore the action map used in both the cover and the lift.
  Action.isSheaf_homPresheaf (Action.isSmooth G).ι
    (fun h ↦ mem_toGrothendieck_jointlySurjectivePretopology_iff.1 h)
    (fun f k t v h ↦ exists_forgetToType_pullback f k t v h) X

/-- Equivariant functions form a sheaf of modules for the jointly surjective topology. -/
theorem isSheaf_modulePresheaf :
    Presheaf.IsSheaf (jointlySurjectivePretopology G).toGrothendieck
      (Action.modulePresheaf (Action.isSmooth G).ι ρ) :=
  Action.isSheaf_modulePresheaf (Action.isSmooth G).ι ρ (isSheaf_homPresheaf ρ.toAction)

/-- The sheaf of equivariant functions with values in a representation. -/
noncomputable def moduleSheaf :
    Sheaf (jointlySurjectivePretopology G).toGrothendieck (ModuleCat.{u} Λ) :=
  Action.moduleSheaf (Action.isSmooth G).ι ρ (isSheaf_homPresheaf ρ.toAction)

/-- The underlying presheaf of equivariant functions on smooth sets. -/
@[simp]
theorem moduleSheaf_obj :
    (moduleSheaf ρ).obj = Action.modulePresheaf (Action.isSmooth G).ι ρ :=
  Action.moduleSheaf_obj (Action.isSmooth G).ι ρ (isSheaf_homPresheaf ρ.toAction)

end Action.SmoothSet

namespace TauCeti.SmoothRep

open Action.SmoothSet

variable (Λ : Type*) [CommRing Λ] (G : Type u) [Group G] [TopologicalSpace G]

/-- The functor from smooth representations to sheaves of modules on smooth sets.
An intertwining map acts by postcomposition. -/
noncomputable def moduleSheafFunctor :
    SmoothRep.{u} Λ G ⥤
      Sheaf (jointlySurjectivePretopology G).toGrothendieck (ModuleCat.{u} Λ) :=
  (isSmoothProperty Λ G).ι ⋙
    Action.moduleSheafFunctor (Action.isSmooth G).ι Λ isSheaf_homPresheaf

variable {Λ G}

/-- The functor assigns the sheaf of equivariant functions to each smooth representation. -/
@[simp]
theorem moduleSheafFunctor_obj (V : SmoothRep.{u} Λ G) :
    (moduleSheafFunctor Λ G).obj V = moduleSheaf V.obj.ρ :=
  (rfl)

/-- The map of sheaves is induced by the underlying intertwiner. -/
@[simp]
theorem moduleSheafFunctor_map_hom {V W : SmoothRep.{u} Λ G} (f : V ⟶ W) :
    ((moduleSheafFunctor Λ G).map f).hom =
      eqToHom ((congrArg (fun S ↦ S.obj) (moduleSheafFunctor_obj V)).trans
        (moduleSheaf_obj V.obj.ρ)) ≫
      Action.modulePresheafMap (Action.isSmooth G).ι f.hom.hom ≫
      eqToHom (((congrArg (fun S ↦ S.obj) (moduleSheafFunctor_obj W)).trans
        (moduleSheaf_obj W.obj.ρ)).symm) := by
  -- Both object equalities reduce to reflexivity, so the transports are identities.
  let m := Action.modulePresheafMap (Action.isSmooth G).ι f.hom.hom
  exact (Category.comp_id m).symm.trans (Category.id_comp (m ≫ 𝟙 _)).symm

end TauCeti.SmoothRep
