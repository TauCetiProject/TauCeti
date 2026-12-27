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
public import TauCeti.RepresentationTheory.ToAction
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import TauCeti.CategoryTheory.Sites.JointlySurjective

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

Compare `ContAction.moduleSheaf` on finite continuous sets.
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
def homPresheaf : Action (Type u) G ⥤ (SmoothSet G)ᵒᵖ ⥤ Type u where
  obj X :=
    { obj S := S.unop.obj.V →[G] X.V
      map f := TypeCat.ofHom fun φ ↦ φ.comp f.unop.hom.toMulActionHom
      map_id _ := rfl
      map_comp _ _ := rfl }
  map f := { app S := TypeCat.ofHom fun φ ↦ f.toMulActionHom.comp φ }
  map_id _ := rfl
  map_comp _ _ := rfl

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
      ((homPresheaf G).obj X) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro S R hR x hx
  have cover := mem_toGrothendieck_jointlySurjectivePretopology_iff.1 hR
  let y (T : SmoothSet G) (f : T ⟶ S) (hf : R f) : T.obj.V →[G] X.V := x f hf
  obtain ⟨z, hz, unique⟩ := Types.existsUnique_glue_of_jointlySurjective
    (F := forgetToType G) (R := R) (M := X.V) cover
    (fun f k t v h ↦ exists_forgetToType_pullback f k t v h)
    (fun f hf t ↦ y _ f hf t) (by
      intro T U f k hf hk p
      exact congrArg (fun φ : (pullback f k).obj.V →[G] X.V ↦ φ p)
        (hx (pullback.fst f k) (pullback.snd f k) hf hk pullback.condition))
  refine ⟨(⟨z, fun g s ↦ ?_⟩ : S.obj.V →[G] X.V),
    fun T f hf ↦ MulActionHom.ext fun t ↦ hz T f hf t, fun b hb ↦ ?_⟩
  · obtain ⟨T, f, hf, t, ht⟩ := cover s
    rw [← ht, hz, forgetToType_map_apply, ← forgetToType_map_smul, hz]
    exact (y T f hf).map_smul g t
  · let b' : S.obj.V →[G] X.V := b
    have e : (fun s ↦ b' s) = z := by
      apply unique
      intro T f hf t
      exact congrArg (fun φ : T.obj.V →[G] X.V ↦ φ t) (hb f hf)
    exact MulActionHom.ext fun s ↦ congrFun e s

/-- The presheaf of equivariant functions, with restriction by precomposition. -/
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
theorem modulePresheafObjEquiv_map_apply {S T : SmoothSet G} (f : T ⟶ S)
    (φ : (modulePresheaf ρ).obj (op S)) (t : T.obj.V) :
    (modulePresheafObjEquiv ρ T ((modulePresheaf ρ).map f.op φ)).val t =
      (modulePresheafObjEquiv ρ S φ).val (f.hom.toMulActionHom t) :=
  (rfl)

/-- Sections are determined by their values. -/
theorem modulePresheafObj_ext {S : SmoothSet G} {φ ψ : (modulePresheaf ρ).obj (op S)}
    (h : ∀ s, (modulePresheafObjEquiv ρ S φ).val s = (modulePresheafObjEquiv ρ S ψ).val s) :
    φ = ψ :=
  (modulePresheafObjEquiv ρ S).injective (Subtype.ext (funext h))

/-- Forgetting the module structure gives the presheaf of maps to the underlying action. -/
noncomputable def modulePresheafCompForgetIso :
    modulePresheaf ρ ⋙ forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u} ⋙
      CategoryTheory.forget AddCommGrpCat.{u} ≅ (homPresheaf G).obj ρ.toAction :=
  NatIso.ofComponents (fun S ↦ Equiv.toIso
    { toFun φ := (⟨φ.val, (Representation.mem_invariants_funLeft_iff ρ).1 φ.property⟩ :
        S.unop.obj.V →[G] ρ.toAction.V)
      invFun φ :=
        let ψ : S.unop.obj.V →[G] ρ.toAction.V := φ
        ⟨ψ, (Representation.mem_invariants_funLeft_iff ρ).2 ψ.map_smul'⟩
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ ↦ rfl

/-- Equivariant functions form a sheaf of modules for the jointly surjective topology. -/
theorem isSheaf_modulePresheaf :
    Presheaf.IsSheaf (jointlySurjectivePretopology G).toGrothendieck (modulePresheaf ρ) :=
  Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
    (Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{u})
      ((Presheaf.isSheaf_of_iso_iff (modulePresheafCompForgetIso ρ)).2
        (isSheaf_homPresheaf ρ.toAction)))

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

variable {ρ} {N P : Type u} [AddCommGroup N] [Module Λ N] [AddCommGroup P] [Module Λ P]
  {ρ' : Representation Λ G N} {ρ'' : Representation Λ G P}

/-- An intertwining map acts by postcomposition on equivariant sections. -/
noncomputable def modulePresheafMap (f : ρ.IntertwiningMap ρ') :
    modulePresheaf ρ ⟶ modulePresheaf ρ' :=
    { app S := ModuleCat.ofHom
        { toFun φ := ⟨f ∘ φ.val,
            (Representation.mem_invariants_funLeft_iff ρ').2 fun g s ↦ by
              simp only [Function.comp_apply,
                (Representation.mem_invariants_funLeft_iff ρ).1 φ.property]
              exact f.isIntertwining _ _ g (φ.val s)⟩
          map_add' φ ψ := Subtype.ext (funext fun s ↦ map_add _ _ _)
          map_smul' c φ := Subtype.ext (funext fun s ↦ map_smul _ _ _) }
      naturality _ _ _ := rfl }

/-- Evaluation of the induced map of presheaves. -/
@[simp]
theorem modulePresheafMap_app_apply (f : ρ.IntertwiningMap ρ') (S : SmoothSet G)
    (φ : (modulePresheaf ρ).obj (op S)) (s : S.obj.V) :
    (modulePresheafObjEquiv ρ' S ((modulePresheafMap f).app (op S) φ)).val s =
      f ((modulePresheafObjEquiv ρ S φ).val s) :=
  (rfl)

variable (ρ) in
/-- The identity intertwiner induces the identity on sections. -/
@[simp]
theorem modulePresheafMap_id :
    modulePresheafMap (Representation.IntertwiningMap.id ρ) = 𝟙 (modulePresheaf ρ) :=
  (rfl)

/-- Postcomposition preserves composition. -/
@[simp]
theorem modulePresheafMap_comp (f : ρ.IntertwiningMap ρ') (f' : ρ'.IntertwiningMap ρ'') :
    modulePresheafMap (f'.comp f) = modulePresheafMap f ≫ modulePresheafMap f' :=
  (rfl)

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

/-- On sections, a morphism acts by postcomposition. -/
theorem moduleSheafFunctor_map_app_apply {V W : SmoothRep.{u} Λ G} (f : V ⟶ W)
    (S : Action.SmoothSet G)
    (φ : (modulePresheaf V.obj.ρ).obj (op S)) (s : S.obj.V) :
    (modulePresheafObjEquiv W.obj.ρ S (((moduleSheafFunctor Λ G).map f).hom.app (op S) φ)).val s =
      f.hom.hom ((modulePresheafObjEquiv V.obj.ρ S φ).val s) :=
  modulePresheafMap_app_apply f.hom.hom S φ s

end TauCeti.SmoothRep
