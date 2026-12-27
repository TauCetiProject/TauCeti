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
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.Smooth.Category
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import TauCeti.CategoryTheory.Sites.JointlySurjective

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

/-- The presheaf of equivariant functions, with restriction by precomposition. -/
-- The section equivalence uses the object of this presheaf definitionally.
@[expose]
noncomputable def modulePresheaf : (SmoothSet G)ᵒᵖ ⥤ ModuleCat.{u} Λ where
  obj S := ModuleCat.of Λ (ρ.funLeft S.unop.obj.V).invariants
  map f := ModuleCat.ofHom
    { toFun φ := ⟨φ.val ∘ f.unop.hom.toMulActionHom,
        (Representation.mem_invariants_funLeft_iff ρ).2 fun g s ↦ by
          simp only [Function.comp_apply, map_smul,
            (Representation.mem_invariants_funLeft_iff ρ).1 φ.property]⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- The sections over a smooth set as equivariant functions. -/
noncomputable def modulePresheafObjEquiv (S : SmoothSet G) :
    (modulePresheaf ρ).obj (op S) ≃ₗ[Λ] (ρ.funLeft S.obj.V).invariants :=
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

/-- Equivariant functions form a sheaf of modules for the jointly surjective topology. -/
theorem isSheaf_modulePresheaf :
    Presheaf.IsSheaf (jointlySurjectivePretopology G).toGrothendieck (modulePresheaf ρ) := by
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
    (Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{u}) ?_)
  rw [isSheaf_iff_isSheaf_of_type]
  intro S R hR x hx
  have cover := mem_toGrothendieck_jointlySurjectivePretopology_iff.1 hR
  obtain ⟨y, hy, unique⟩ := Types.existsUnique_glue_of_jointlySurjective
    (F := forgetToType G) (R := R) (M := M) cover
    (by
      intro T U f k t v h
      -- The site uses the composite forgetful functor, definitionally the concrete one.
      have hlim : PreservesLimit (cospan f k) (CategoryTheory.forget (SmoothSet G)) :=
        inferInstanceAs (PreservesLimit (cospan f k) (forgetToType G))
      -- Pass the preservation proof explicitly to both projection lemmas.
      exact ⟨Concrete.pullbackMk f k t v h,
        @Concrete.pullbackMk_fst _ _ _ _ _ _ T U S f k _ hlim t v h,
        @Concrete.pullbackMk_snd _ _ _ _ _ _ T U S f k _ hlim t v h⟩)
    (fun f hf ↦ (modulePresheafObjEquiv ρ _ (x f hf)).val) (by
      intro T U f k hf hk p
      have e := hx (pullback.fst f k) (pullback.snd f k) hf hk pullback.condition
      -- Unfold the forgetful functors so that the restriction lemma matches.
      change (modulePresheaf ρ).map (pullback.fst f k).op (x f hf) =
        (modulePresheaf ρ).map (pullback.snd f k).op (x k hk) at e
      have := congr((modulePresheafObjEquiv ρ _ $e).val p)
      rw [modulePresheafObjEquiv_map, modulePresheafObjEquiv_map] at this
      exact this)
  refine ⟨(modulePresheafObjEquiv ρ S).symm ⟨y,
    (Representation.mem_invariants_funLeft_iff ρ).2 fun g s ↦ ?_⟩,
    fun T f hf ↦ modulePresheafObj_ext ρ fun t ↦ hy T f hf t, fun b hb ↦ ?_⟩
  · obtain ⟨T, f, hf, t, ht⟩ := cover s
    -- The covering criterion uses the forgetful functor. Expose the action map for map_smul.
    change f.hom.toMulActionHom t = s at ht
    -- The same conversion lets us evaluate the glued function after moving a lift.
    change ∀ T (f : T ⟶ S) (hf : R f) (t : T.obj.V),
      y (f.hom.toMulActionHom t) = (modulePresheafObjEquiv ρ T (x f hf)).val t at hy
    rw [← ht, ← map_smul, hy, hy]
    exact (Representation.mem_invariants_funLeft_iff ρ).1
      (modulePresheafObjEquiv ρ T (x f hf)).property g t
  · have eq : (modulePresheafObjEquiv ρ S b).val = y := by
      apply unique
      intro T f hf t
      have e := hb f hf
      -- Unfold the forgetful functors so that the restriction lemma matches.
      change (modulePresheaf ρ).map f.op b = x f hf at e
      have := congr((modulePresheafObjEquiv ρ T $e).val t)
      rw [modulePresheafObjEquiv_map] at this
      exact this
    exact modulePresheafObj_ext ρ fun s ↦ congrFun eq s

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
            (Representation.mem_invariants_funLeft_iff W.obj.ρ).2 fun g s ↦ by
              simp only [Function.comp_apply,
                (Representation.mem_invariants_funLeft_iff V.obj.ρ).1 φ.property]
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
