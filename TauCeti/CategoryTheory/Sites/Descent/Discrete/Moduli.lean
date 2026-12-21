/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import TauCeti.CategoryTheory.Sites.Descent.Moduli

/-!
# Isomorphism classes and transformations to discrete pseudofunctors

The isomorphism classes of the fibres of the discrete pseudofunctor `ofPresheaf P` of a presheaf of
types `P` are the sections of `P` (`ofPresheaf.moduliFunctorIso`). Consequently a strong
transformation `q : X ⟶ ofPresheaf P` from a `Cat`-valued pseudofunctor `X`, which sends isomorphic
objects to the same section of `P`, amounts to a natural map from the presheaf of isomorphism
classes of `X` to `P` (`StrongTrans.moduliToPresheaf`): two such transformations are isomorphic
exactly when these maps agree, and composing with the transformation induced by a morphism of
presheaves composes these maps with it. This is how morphisms from a stack to a sheaf, such as the
morphism from a gerbe to its base, are compared.

When the isomorphism classes of a groupoid-valued pseudofunctor are `w`-small, it has a
comparison to the discrete pseudofunctor of its shrunk moduli presheaf. This comparison is
full and essentially surjective, and is an equivalence on each thin fibre
([Stacks Project, Section 4.39](https://stacks.math.columbia.edu/tag/04S9)).

## Main declarations

* `CategoryTheory.Pseudofunctor.toModuliPresheaf`: the comparison of a groupoid-valued
  pseudofunctor with the discrete pseudofunctor of its small presheaf of isomorphism classes.
* `CategoryTheory.Pseudofunctor.StrongTrans.existsUnique_comp_toModuliPresheaf`: the universal
  factorization of transformations to discrete pseudofunctors through this comparison.
* `CategoryTheory.Pseudofunctor.ofPresheaf.moduliFunctorIso`: the isomorphism classes of the
  fibres of `ofPresheaf P` are the sections of `P`.
* `CategoryTheory.Pseudofunctor.StrongTrans.moduliToPresheaf`: the map from isomorphism classes
  of `X` to `P` induced by `q : X ⟶ ofPresheaf P`.
* `CategoryTheory.Pseudofunctor.StrongTrans.nonempty_iso_iff_moduliToPresheaf_eq`: two
  transformations to a discrete pseudofunctor are isomorphic iff they induce the same map.
* `CategoryTheory.Pseudofunctor.StrongTrans.nonempty_comp_ofPresheafMap_iso_iff`: a factorisation
  through the transformation induced by a morphism of presheaves, up to isomorphism, is a
  factorisation of the induced maps.
-/

public section

universe w' w v u

open CategoryTheory Opposite

namespace CategoryTheory.Pseudofunctor

open scoped StrongTrans

attribute [local instance] uliftCategory

variable {C : Type u} [Category.{v} C]

section

variable (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, max w w'})
  [FunctorToTypes.Small.{w} X.moduliFunctor]

/-- The comparison functor from a groupoid fibre to the discrete category of its shrunk
isomorphism classes. -/
private noncomputable def toModuliApp (a : LocallyDiscrete Cᵒᵖ) [IsGroupoid (X.obj a)] :
    X.obj a ⥤ (ofPresheaf.{w'} (FunctorToTypes.shrink.{w} X.moduliFunctor)).obj a where
  obj x := (ofPresheaf.objEquiv a.as).symm (equivShrink _ (X.moduliClass x))
  map f := ofPresheaf.homMk (X := a.as) (by
    simp only [Equiv.apply_symm_apply]
    exact congrArg (equivShrink _) ((X.moduliClass_eq_iff).2 ⟨asIso f⟩))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private lemma objEquiv_toModuliApp_obj (a : LocallyDiscrete Cᵒᵖ) [IsGroupoid (X.obj a)]
    (x : X.obj a) :
    ofPresheaf.objEquiv a.as ((toModuliApp X a).obj x) =
      equivShrink.{w} (X.moduliFunctor.obj a.as) (X.moduliClass x) :=
  Equiv.apply_symm_apply _ _

variable [∀ a, IsGroupoid (X.obj a)]

/-- The strong transformation from a groupoid-valued pseudofunctor to the discrete pseudofunctor
of its `w`-small moduli presheaf, sending an object to its isomorphism class (Stacks, Section
4.39, Tag 04S9). The target is obtained using Mathlib's `FunctorToTypes.shrink`. -/
noncomputable def toModuliPresheaf :
    X ⟶ ofPresheaf.{w'} (FunctorToTypes.shrink.{w} X.moduliFunctor) where
  app a := (toModuliApp X a).toCatHom
  naturality {a b} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x ↦ ofPresheaf.isoMk (X := b.as) (by
      change ofPresheaf.objEquiv b.as ((toModuliApp X b).obj ((X.map f).toFunctor.obj x)) =
        ofPresheaf.objEquiv b.as (((ofPresheaf.{w'} _).map f).toFunctor.obj
          ((toModuliApp X a).obj x))
      rw [ofPresheaf.objEquiv_map_toFunctor_obj, objEquiv_toModuliApp_obj,
        objEquiv_toModuliApp_obj]
      simp [FunctorToTypes.shrink_map]
      rfl))
    (fun _ ↦ Subsingleton.elim _ _))
  naturality_naturality _ := by ext; exact Subsingleton.elim _ _
  naturality_id _ := by ext; exact Subsingleton.elim _ _
  naturality_comp _ _ := by ext; exact Subsingleton.elim _ _

/-- The comparison to the shrunk moduli presheaf sends each object to its isomorphism class. -/
@[simp]
lemma objEquiv_toModuliPresheaf_app_obj {U : Cᵒᵖ} (x : X.obj (.mk U)) :
    ofPresheaf.objEquiv U (((toModuliPresheaf X).app (.mk U)).toFunctor.obj x) =
      equivShrink.{w} (X.moduliFunctor.obj U) (X.moduliClass x) :=
  objEquiv_toModuliApp_obj X (.mk U) x

/-- For a groupoid-valued pseudofunctor with `w`-small isomorphism classes, the comparison to
the discrete pseudofunctor of its shrunk moduli presheaf is essentially surjective on fibres. -/
instance essSurj_toModuliPresheaf_app (a : LocallyDiscrete Cᵒᵖ) :
    ((toModuliPresheaf X).app a).toFunctor.EssSurj := by
  refine ⟨fun c ↦ ?_⟩
  obtain ⟨x, hx⟩ := X.moduliClass_surjective a.as
    ((equivShrink.{w} (X.moduliFunctor.obj a.as)).symm (ofPresheaf.objEquiv a.as c))
  exact ⟨x, ⟨ofPresheaf.isoMk (X := a.as) (by
    rw [objEquiv_toModuliPresheaf_app_obj, hx, Equiv.apply_symm_apply])⟩⟩

/-- The comparison to the shrunk moduli presheaf is full on groupoid fibres. -/
instance full_toModuliPresheaf_app (a : LocallyDiscrete Cᵒᵖ) :
    ((toModuliPresheaf X).app a).toFunctor.Full := by
  refine ⟨fun {x y} φ ↦ ?_⟩
  have h := ofPresheaf.eq_of_hom (X := a.as) φ
  rw [objEquiv_toModuliPresheaf_app_obj, objEquiv_toModuliPresheaf_app_obj] at h
  obtain ⟨e⟩ := (X.moduliClass_eq_iff).1 ((equivShrink _).injective h)
  exact ⟨e.hom, Subsingleton.elim _ _⟩

/-- For thin groupoid fibres with `w`-small isomorphism classes, the comparison to the
discrete pseudofunctor of the shrunk moduli presheaf is a componentwise equivalence. -/
instance isEquivalence_toModuliPresheaf_app (a : LocallyDiscrete Cᵒᵖ) [Quiver.IsThin (X.obj a)] :
    ((toModuliPresheaf X).app a).toFunctor.IsEquivalence where

end

namespace ofPresheaf

variable (P : Cᵒᵖ ⥤ Type w)

/-- The isomorphism classes of the fibre over `U` of the discrete pseudofunctor of `P` are the
sections of `P` over `U`, lifted to the universe of the objects of the fibre. -/
def moduliFunctorObjEquiv (U : Cᵒᵖ) :
    (ofPresheaf.{w'} P).moduliFunctor.obj U ≃ ULift.{w'} (P.obj U) where
  toFun := (ofPresheaf.{w'} P).moduliLift (fun M ↦ ULift.up (objEquiv U M))
    fun _ _ ⟨e⟩ ↦ congrArg ULift.up (eq_of_hom e.hom)
  invFun p := (ofPresheaf.{w'} P).moduliClass ((objEquiv U).symm p.down)
  left_inv c := by
    obtain ⟨M, rfl⟩ := (ofPresheaf.{w'} P).moduliClass_surjective U c
    simp
  right_inv _ := by simp

/-- The equivalence `ofPresheaf.moduliFunctorObjEquiv` sends the class of an object to its
underlying section. -/
@[simp]
lemma moduliFunctorObjEquiv_moduliClass {U : Cᵒᵖ} (M : (ofPresheaf.{w'} P).obj (.mk U)) :
    moduliFunctorObjEquiv P U ((ofPresheaf.{w'} P).moduliClass M) = ULift.up (objEquiv U M) := by
  simp [moduliFunctorObjEquiv]

/-- The isomorphism classes of the fibres of the discrete pseudofunctor of `P` are the sections
of `P`, lifted to the universe of the objects of the fibres. -/
def moduliFunctorIso : (ofPresheaf.{w'} P).moduliFunctor ≅ P ⋙ uliftFunctor.{w'} :=
  NatIso.ofComponents (fun U ↦ (moduliFunctorObjEquiv P U).toIso) fun {U V} f ↦ by
    apply ConcreteCategory.hom_ext
    intro c
    obtain ⟨M, rfl⟩ := (ofPresheaf.{w'} P).moduliClass_surjective U c
    -- Both composites send the class of `M` to the restriction along `f` of its section.
    simp only [types_comp_apply, moduliFunctor_map_moduliClass, Equiv.toIso_hom_hom_apply]
    rw [moduliFunctorObjEquiv_moduliClass, moduliFunctorObjEquiv_moduliClass]
    exact congrArg ULift.up (objEquiv_map_toFunctor_obj f.toLoc M)

/-- The isomorphism `ofPresheaf.moduliFunctorIso` sends the class of an object to its underlying
section. The codomain is written as `ULift (P.obj U)`, the simp normal form of
`(P ⋙ uliftFunctor).obj U`. -/
@[simp]
lemma moduliFunctorIso_hom_app_moduliClass {U : Cᵒᵖ} (M : (ofPresheaf.{w'} P).obj (.mk U)) :
    ConcreteCategory.hom (Y := ULift.{w'} (P.obj U)) ((moduliFunctorIso P).hom.app U)
      ((ofPresheaf.{w'} P).moduliClass M) = ULift.up (objEquiv U M) :=
  moduliFunctorObjEquiv_moduliClass P M

end ofPresheaf

open ofPresheaf

namespace StrongTrans

variable {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, max w w'}} {P Q : Cᵒᵖ ⥤ Type w}

/-- The map from isomorphism classes of objects of `X` to sections of `P` induced by a strong
transformation `q : X ⟶ ofPresheaf P`: the class of `x` goes to the section underlying `q x`. -/
def moduliToPresheaf (q : X ⟶ ofPresheaf.{w'} P) : X.moduliFunctor ⟶ P ⋙ uliftFunctor.{w'} :=
  q.moduliFunctorMap ≫ (moduliFunctorIso P).hom

/-- The map induced by `q` is the map `q.moduliFunctorMap` of isomorphism classes followed by the
identification of the isomorphism classes of `ofPresheaf P` with `P`. -/
lemma moduliToPresheaf_def (q : X ⟶ ofPresheaf.{w'} P) :
    q.moduliToPresheaf = q.moduliFunctorMap ≫ (moduliFunctorIso P).hom :=
  (rfl)

/-- The map induced by `q` sends the class of `x` to the section underlying `q x`. The codomain is
written as `ULift (P.obj U)`, the simp normal form of `(P ⋙ uliftFunctor).obj U`. -/
@[simp]
lemma moduliToPresheaf_app_moduliClass (q : X ⟶ ofPresheaf.{w'} P) {U : Cᵒᵖ}
    (x : X.obj (.mk U)) :
    ConcreteCategory.hom (Y := ULift.{w'} (P.obj U)) (q.moduliToPresheaf.app U) (X.moduliClass x) =
      ULift.up (objEquiv U ((q.app (.mk U)).toFunctor.obj x)) := by
  rw [moduliToPresheaf_def, NatTrans.comp_app, types_comp_apply, moduliFunctorMap_app_moduliClass]
  exact moduliFunctorIso_hom_app_moduliClass P _

/-- Composing with the transformation induced by a morphism of presheaves `φ` composes the
induced map with `φ`. -/
@[simp]
lemma moduliToPresheaf_comp_ofPresheafMap (q : X ⟶ ofPresheaf.{w'} P) (φ : P ⟶ Q) :
    (q ≫ ofPresheafMap.{w'} φ).moduliToPresheaf =
      q.moduliToPresheaf ≫ Functor.whiskerRight φ uliftFunctor.{w'} := by
  ext U : 2
  apply ConcreteCategory.hom_ext
  intro c
  obtain ⟨x, rfl⟩ := X.moduliClass_surjective U c
  simp only [NatTrans.comp_app, types_comp_apply, Functor.whiskerRight_app, uliftFunctor_map,
    Functor.comp_obj, uliftFunctor_obj, moduliToPresheaf_app_moduliClass]
  exact congrArg ULift.up (objEquiv_ofPresheafMap_app_toFunctor_obj φ _)

/-- Two strong transformations to the discrete pseudofunctor of a presheaf are isomorphic exactly
when they induce the same map on isomorphism classes, that is when they send every object to the
same section. -/
theorem nonempty_iso_iff_moduliToPresheaf_eq {q q' : X ⟶ ofPresheaf.{w'} P} :
    Nonempty (q ≅ q') ↔ q.moduliToPresheaf = q'.moduliToPresheaf := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ ⟨?_⟩⟩
  · ext U : 2
    apply ConcreteCategory.hom_ext
    intro c
    obtain ⟨x, rfl⟩ := X.moduliClass_surjective U c
    simp only [Functor.comp_obj, uliftFunctor_obj, moduliToPresheaf_app_moduliClass]
    -- The components of `e` are morphisms in discrete fibres, hence equalities.
    exact congrArg ULift.up (eq_of_hom ((e.hom.as.app (.mk U)).toNatTrans.app x))
  · -- Objectwise the two transformations agree, and all coherence conditions hold because the
    -- fibres are discrete.
    have hx (U : Cᵒᵖ) (x : X.obj (.mk U)) :
        objEquiv U ((q.app (.mk U)).toFunctor.obj x) =
          objEquiv U ((q'.app (.mk U)).toFunctor.obj x) := by
      have h' := congrArg (fun α ↦ α.app U (X.moduliClass x)) h
      simp only [Functor.comp_obj, uliftFunctor_obj, moduliToPresheaf_app_moduliClass] at h'
      exact congrArg ULift.down h'
    exact isoMk
      (fun a ↦ Cat.Hom.isoMk (NatIso.ofComponents
        (fun x ↦ ofPresheaf.isoMk (X := a.as) (hx a.as x))
        (fun _ ↦ Subsingleton.elim (α := (_ : ULift.{w'} (Discrete _)) ⟶ _) _ _)))
      (fun _ ↦ by ext; exact Subsingleton.elim _ _)

variable {J : GrothendieckTopology C}

/-- A locally essentially surjective transformation to a discrete pseudofunctor is locally
surjective on isomorphism classes. -/
instance isLocallySurjective_moduliToPresheaf (q : X ⟶ ofPresheaf.{w'} P)
    [q.IsLocallyEssSurj J] : Presheaf.IsLocallySurjective J q.moduliToPresheaf := by
  rw [moduliToPresheaf_def]
  infer_instance

/-- A transformation `g` to the discrete pseudofunctor of `Q` factors as `q` followed by the
transformation induced by `φ : P ⟶ Q`, up to isomorphism, exactly when the maps they induce on
isomorphism classes factor through `φ`. -/
theorem nonempty_comp_ofPresheafMap_iso_iff (q : X ⟶ ofPresheaf.{w'} P) (φ : P ⟶ Q)
    (g : X ⟶ ofPresheaf.{w'} Q) :
    Nonempty (q ≫ ofPresheafMap.{w'} φ ≅ g) ↔
      q.moduliToPresheaf ≫ Functor.whiskerRight φ uliftFunctor.{w'} = g.moduliToPresheaf := by
  rw [nonempty_iso_iff_moduliToPresheaf_eq, moduliToPresheaf_comp_ofPresheafMap]

end StrongTrans

namespace StrongTrans

variable {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, max w w'}}
  [FunctorToTypes.Small.{w} X.moduliFunctor] [∀ a, IsGroupoid (X.obj a)]
  {P : Cᵒᵖ ⥤ Type w}

/-- A strong transformation from a groupoid-valued pseudofunctor to a discrete pseudofunctor
factors, up to isomorphism, through the comparison to its shrunk moduli presheaf, by a unique
morphism of presheaves. -/
theorem existsUnique_comp_toModuliPresheaf (q : X ⟶ ofPresheaf.{w'} P) :
    ∃! α : FunctorToTypes.shrink.{w} X.moduliFunctor ⟶ P,
      Nonempty (toModuliPresheaf X ≫ ofPresheafMap.{w'} α ≅ q) := by
  let α : FunctorToTypes.shrink.{w} X.moduliFunctor ⟶ P :=
    { app U := ↾fun c ↦ (q.moduliToPresheaf.app U ((equivShrink _).symm c)).down
      naturality U V f := by
        apply ConcreteCategory.hom_ext
        intro c
        change Shrink.{w} (X.moduliFunctor.obj U) at c
        simp [FunctorToTypes.shrink_map] }
  have hα (U : Cᵒᵖ) (x : X.obj (.mk U)) :
      α.app U (equivShrink.{w} (X.moduliFunctor.obj U) (X.moduliClass x)) =
        ofPresheaf.objEquiv U ((q.app (.mk U)).toFunctor.obj x) := by
    simp [α, StrongTrans.moduliToPresheaf_app_moduliClass]
  refine ⟨α, ?_, fun β hβ ↦ ?_⟩
  · apply (StrongTrans.nonempty_comp_ofPresheafMap_iso_iff _ _ _).2
    ext U : 2
    apply ConcreteCategory.hom_ext
    intro c
    obtain ⟨x, rfl⟩ := X.moduliClass_surjective U c
    simp only [NatTrans.comp_app, types_comp_apply, Functor.whiskerRight_app,
      uliftFunctor_map, Functor.comp_obj, uliftFunctor_obj,
      StrongTrans.moduliToPresheaf_app_moduliClass, objEquiv_toModuliPresheaf_app_obj]
    exact congrArg ULift.up (hα U x)
  · obtain ⟨e⟩ := hβ
    ext U : 2
    apply ConcreteCategory.hom_ext
    intro c
    change Shrink.{w} (X.moduliFunctor.obj U) at c
    obtain ⟨z, rfl⟩ := (equivShrink.{w} (X.moduliFunctor.obj U)).surjective c
    obtain ⟨x, rfl⟩ := X.moduliClass_surjective U z
    have h := ofPresheaf.eq_of_hom ((e.hom.as.app (.mk U)).toNatTrans.app x)
    rw [StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_obj,
      ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj, objEquiv_toModuliPresheaf_app_obj] at h
    exact h.trans (hα U x).symm

end StrongTrans

end CategoryTheory.Pseudofunctor
