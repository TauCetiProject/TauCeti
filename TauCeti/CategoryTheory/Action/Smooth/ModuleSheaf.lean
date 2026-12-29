/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Action.ModuleSheaf
public import TauCeti.CategoryTheory.Action.Smooth.Sheaf
public import TauCeti.RepresentationTheory.Smooth.Category

/-!
# Sheaves of modules on smooth sets

A representation `ρ` gives a sheaf of `Λ`-modules on the jointly surjective site of smooth
`G`-sets. Its sections on `S` are the equivariant maps from `S` to `ρ`. For a topological group
`G`, sheaves on this site are meant to model sheaves on the classifying stack of `G`, as in
`Action.Smooth.Site`. On smooth representations the construction gives
`TauCeti.SmoothRep.moduleSheafFunctor`. Its section equivalence computes restriction by
precomposition and the action of intertwiners by postcomposition.
-/

public section

open CategoryTheory Opposite

universe u

namespace Action.SmoothSet

variable {G : Type u} [Group G] [TopologicalSpace G]
  {Λ : Type*} [CommRing Λ] {M : Type u} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ G M)

/-- Equivariant functions form a sheaf of modules for the jointly surjective topology. -/
theorem isSheaf_modulePresheaf :
    Presheaf.IsSheaf (jointlySurjectivePretopology G).toGrothendieck
      (Functor.modulePresheaf (Action.isSmooth G).ι ρ) :=
  Functor.isSheaf_modulePresheaf (Action.isSmooth G).ι ρ (isSheaf_restrictedYoneda_obj ρ.toAction)

/-- The sheaf of equivariant functions with values in a representation. -/
noncomputable def moduleSheaf :
    Sheaf (jointlySurjectivePretopology G).toGrothendieck (ModuleCat.{u} Λ) :=
  Functor.moduleSheaf (Action.isSmooth G).ι ρ (isSheaf_restrictedYoneda_obj ρ.toAction)

/-- The underlying presheaf of equivariant functions on smooth sets. -/
@[simp]
theorem moduleSheaf_obj :
    (moduleSheaf ρ).obj = Functor.modulePresheaf (Action.isSmooth G).ι ρ :=
  Functor.moduleSheaf_obj (Action.isSmooth G).ι ρ (isSheaf_restrictedYoneda_obj ρ.toAction)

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
    Functor.moduleSheafFunctor (Action.isSmooth G).ι Λ
      (fun V ↦ isSheaf_restrictedYoneda_obj V.ρ.toAction)

variable {Λ G}

/-- The functor assigns the sheaf of equivariant functions to each smooth representation. -/
@[simp]
theorem moduleSheafFunctor_obj (V : SmoothRep.{u} Λ G) :
    (moduleSheafFunctor Λ G).obj V = moduleSheaf V.obj.ρ :=
  (rfl)

/-- Sections of the sheaf of a smooth representation are equivariant functions. -/
noncomputable def moduleSheafFunctorObjEquiv (V : SmoothRep.{u} Λ G) (S : Action.SmoothSet G) :
    ((moduleSheafFunctor Λ G).obj V).obj.obj (op S) ≃ₗ[Λ] (V.obj.ρ.funLeft S.obj.V).invariants :=
  Functor.modulePresheafObjEquiv (Action.isSmooth G).ι V.obj.ρ S

/-- Sections on a smooth set are determined by their values. -/
theorem moduleSheafFunctorObj_ext (V : SmoothRep.{u} Λ G) {S : Action.SmoothSet G}
    {φ ψ : ((moduleSheafFunctor Λ G).obj V).obj.obj (op S)}
    (h : ∀ s, (moduleSheafFunctorObjEquiv V S φ).val s =
      (moduleSheafFunctorObjEquiv V S ψ).val s) : φ = ψ :=
  (moduleSheafFunctorObjEquiv V S).injective (Subtype.ext (funext h))

/-- Restriction of a section is precomposition with the map of smooth sets. -/
@[simp]
theorem moduleSheafFunctorObjEquiv_map_apply (V : SmoothRep.{u} Λ G) {S T : Action.SmoothSet G}
    (f : T ⟶ S) (φ : ((moduleSheafFunctor Λ G).obj V).obj.obj (op S)) (t : T.obj.V) :
    (moduleSheafFunctorObjEquiv V T (((moduleSheafFunctor Λ G).obj V).obj.map f.op φ)).val t =
      (moduleSheafFunctorObjEquiv V S φ).val (f.hom.hom t) :=
  Functor.modulePresheafObjEquiv_map_apply (Action.isSmooth G).ι V.obj.ρ f φ t

/-- An intertwiner acts on sections by postcomposition. -/
@[simp]
theorem moduleSheafFunctorObjEquiv_map_app {V W : SmoothRep.{u} Λ G} (f : V ⟶ W)
    (S : Action.SmoothSet G) (φ : ((moduleSheafFunctor Λ G).obj V).obj.obj (op S)) (s : S.obj.V) :
    (moduleSheafFunctorObjEquiv W S (((moduleSheafFunctor Λ G).map f).hom.app (op S) φ)).val s =
      f.hom.hom ((moduleSheafFunctorObjEquiv V S φ).val s) :=
  Functor.modulePresheafObjEquiv_modulePresheafMap_app (Action.isSmooth G).ι f.hom.hom S φ s

end TauCeti.SmoothRep
