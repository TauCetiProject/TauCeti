/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Sites.Sheaf
public import TauCeti.CategoryTheory.Action.Smooth.Site
public import TauCeti.RepresentationTheory.Smooth.Category
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory

/-!
# Sheaves of modules on smooth sets

For a group `G` with a topology and a representation `ρ` over `Λ`, the sections over a smooth
`G`-set are the equivariant maps into `ρ`. A covering sieve supplies a lift of every point.
Two lifts with the same image give the same value by compatibility on their pullback.
This proves descent even for a representation with non-open stabilizers.

## Main declarations

* `Action.SmoothSet.modulePresheaf` uses precomposition as restriction.
* `Action.SmoothSet.isSheaf_modulePresheaf` proves descent for the jointly surjective topology.
* `TauCeti.SmoothRep.moduleSheafFunctor` sends smooth representations to sheaves of modules.

Compare `ContAction.moduleSheaf` on finite continuous sets.
-/

public section

open CategoryTheory Limits Opposite ConcreteCategory

universe u

namespace Action.SmoothSet

variable {G : Type u} [Group G] [TopologicalSpace G]
  {Λ : Type*} [CommRing Λ] {M : Type u} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ G M)

/-- Equivariant functions on a smooth set with values in a representation, under pointwise
addition and scalar multiplication. -/
def equivariantMaps (S : SmoothSet G) : Submodule Λ (S.obj.V → M) where
  carrier := {φ | ∀ (g : G) s, φ (g • s) = ρ g (φ s)}
  add_mem' {φ ψ} hφ hψ g s := by simp [hφ g s, hψ g s]
  zero_mem' g s := by simp
  smul_mem' c φ hφ g s := by simp [hφ g s]

/-- Membership in the submodule of equivariant functions. -/
@[simp]
theorem mem_equivariantMaps {S : SmoothSet G} (φ : S.obj.V → M) :
    φ ∈ equivariantMaps ρ S ↔ ∀ (g : G) s, φ (g • s) = ρ g (φ s) :=
  Iff.rfl

/-- The presheaf of equivariant functions, with restriction by precomposition. -/
-- The section equivalence uses the object of this presheaf definitionally.
@[expose]
def modulePresheaf : (SmoothSet G)ᵒᵖ ⥤ ModuleCat.{u} Λ where
  obj S := ModuleCat.of Λ (equivariantMaps ρ S.unop)
  map f := ModuleCat.ofHom
    { toFun φ := ⟨φ.val ∘ f.unop.hom.toMulActionHom,
        (mem_equivariantMaps ρ _).2 fun g s ↦ by
          simp only [Function.comp_apply, map_smul, (mem_equivariantMaps ρ _).1 φ.property]⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- The sections over a smooth set as equivariant functions. -/
noncomputable def modulePresheafObjEquiv (S : SmoothSet G) :
    (modulePresheaf ρ).obj (op S) ≃ₗ[Λ] equivariantMaps ρ S :=
  LinearEquiv.refl _ _

/-- Restricting a section evaluates it at the image of the point. -/
@[simp]
theorem modulePresheafObjEquiv_map {S T : SmoothSet G} (f : T ⟶ S)
    (φ : (modulePresheaf ρ).obj (op S)) (t : T.obj.V) :
    (modulePresheafObjEquiv ρ T ((modulePresheaf ρ).map f.op φ)).val t =
      (modulePresheafObjEquiv ρ S φ).val (f.hom.toMulActionHom t) :=
  (rfl)

/-- Sections are determined by their values. -/
theorem modulePresheafObj_ext {S : SmoothSet G} {φ ψ : (modulePresheaf ρ).obj (op S)}
    (h : ∀ s, (modulePresheafObjEquiv ρ S φ).val s = (modulePresheafObjEquiv ρ S ψ).val s) :
    φ = ψ :=
  (modulePresheafObjEquiv ρ S).injective (Subtype.ext (funext h))

/-- Points with equal images lift to a point of the pullback of smooth sets. -/
theorem exists_pullback_point {S T U : SmoothSet G} (f : T ⟶ S) (k : U ⟶ S)
    (t : T.obj.V) (v : U.obj.V) (h : f.hom.toMulActionHom t = k.hom.toMulActionHom v) :
    ∃ p : (pullback f k).obj.V, (pullback.fst f k).hom.toMulActionHom p = t ∧
      (pullback.snd f k).hom.toMulActionHom p = v := by
  let F := forgetToType G
  let e := PreservesPullback.iso F f k
  let a := Types.pullbackIsoPullback (F.map f) (F.map k)
  let x := a.inv ⟨(t, v), h⟩
  refine ⟨e.inv x, ?_, ?_⟩
  · exact (congr_hom (PreservesPullback.iso_inv_fst F f k) x).trans
      (congr_hom (Types.pullbackIsoPullback_inv_fst (F.map f) (F.map k)) _)
  · exact (congr_hom (PreservesPullback.iso_inv_snd F f k) x).trans
      (congr_hom (Types.pullbackIsoPullback_inv_snd (F.map f) (F.map k)) _)

/-- Equivariant functions form a sheaf of modules for the jointly surjective topology. -/
theorem isSheaf_modulePresheaf :
    Presheaf.IsSheaf (jointlySurjectivePretopology G).toGrothendieck (modulePresheaf ρ) := by
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
    (Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{u}) ?_)
  rw [isSheaf_iff_isSheaf_of_type]
  intro S R hR x hx
  have key {T U : SmoothSet G} (f : T ⟶ S) (k : U ⟶ S) (hf : R f) (hk : R k)
      (t : T.obj.V) (v : U.obj.V) (h : f.hom.toMulActionHom t = k.hom.toMulActionHom v) :
      (modulePresheafObjEquiv ρ T (x f hf)).val t =
        (modulePresheafObjEquiv ρ U (x k hk)).val v := by
    obtain ⟨p, hp, hp'⟩ := exists_pullback_point f k t v h
    have e := hx (pullback.fst f k) (pullback.snd f k) hf hk pullback.condition
    -- The family uses the composite with the forgetful functors, so the restriction lemma
    -- cannot match until we view the equality in the module presheaf.
    change (modulePresheaf ρ).map (pullback.fst f k).op (x f hf) =
      (modulePresheaf ρ).map (pullback.snd f k).op (x k hk) at e
    have := congr((modulePresheafObjEquiv ρ _ $e).val p)
    rw [modulePresheafObjEquiv_map, modulePresheafObjEquiv_map, hp, hp'] at this
    exact this
  choose T f hf ht using fun s ↦ mem_toGrothendieck_jointlySurjectivePretopology_iff.1 hR s
  choose t ht using ht
  -- The covering criterion uses the underlying-set functor, while equivariance uses
  -- the action on the underlying object. These expressions agree definitionally.
  change ∀ s, (f s).hom.toMulActionHom (t s) = s at ht
  let y s := modulePresheafObjEquiv ρ (T s) (x (f s) (hf s))
  refine ⟨(modulePresheafObjEquiv ρ S).symm ⟨fun s ↦ (y s).val (t s), fun g s ↦ ?_⟩,
    fun U k hk ↦ ?_, fun b hb ↦ ?_⟩
  · let pt : (T s).obj.V := t s
    refine (key (f (g • s)) (f s) (hf _) (hf s) (t (g • s)) (g • pt) ?_).trans
      ((mem_equivariantMaps ρ _).1 (y s).property g pt)
    rw [map_smul]
    exact (ht _).trans (congrArg (g • ·) (ht s).symm)
  · refine modulePresheafObj_ext ρ fun v ↦ ?_
    exact key (f _) k (hf _) hk (t _) v (ht _)
  · refine modulePresheafObj_ext ρ fun s ↦ ?_
    have e := hb (f s) (hf s)
    -- As for compatibility above, pass through the forgetful functors by definitional equality.
    change (modulePresheaf ρ).map (f s).op b = x (f s) (hf s) at e
    have := congr((modulePresheafObjEquiv ρ (T s) $e).val (t s))
    rw [modulePresheafObjEquiv_map] at this
    exact (congrArg (modulePresheafObjEquiv ρ S b).val (ht s).symm).trans this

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
  map {V W} f := ObjectProperty.homMk
    { app S := ModuleCat.ofHom
        { toFun φ := ⟨f.hom.hom ∘ φ.val,
            (mem_equivariantMaps W.obj.ρ _).2 fun g s ↦ by
              simp only [Function.comp_apply, (mem_equivariantMaps V.obj.ρ _).1 φ.property]
              exact f.hom.hom.isIntertwining _ _ g (φ.val s)⟩
          map_add' φ ψ := Subtype.ext (funext fun s ↦ map_add _ _ _)
          map_smul' c φ := Subtype.ext (funext fun s ↦ map_smul _ _ _) }
      naturality _ _ _ := rfl }
  map_id _ := ObjectProperty.hom_ext _ rfl
  map_comp _ _ := ObjectProperty.hom_ext _ rfl

variable {Λ G}

/-- The functor assigns the sheaf of equivariant functions to each smooth representation. -/
@[simp]
theorem moduleSheafFunctor_obj (V : SmoothRep.{u} Λ G) :
    (moduleSheafFunctor Λ G).obj V = moduleSheaf V.obj.ρ :=
  (rfl)

/-- On sections, a morphism acts by postcomposition. -/
theorem moduleSheafFunctor_map_app {V W : SmoothRep.{u} Λ G} (f : V ⟶ W)
    (S : Action.SmoothSet G)
    (φ : (modulePresheaf V.obj.ρ).obj (op S)) (s : S.obj.V) :
    (modulePresheafObjEquiv W.obj.ρ S (((moduleSheafFunctor Λ G).map f).hom.app (op S) φ)).val s =
      f.hom.hom ((modulePresheafObjEquiv V.obj.ρ S φ).val s) :=
  (rfl)

end TauCeti.SmoothRep
