/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import TauCeti.AlgebraicGeometry.Modules.Pullback.Free
import TauCeti.CategoryTheory.Bicategory.Functor.Cat
import TauCeti.CategoryTheory.EqToHom

/-!
# The trivial vector bundle as a point of the stack of vector bundles

The free sheaves `𝒪_X^n` form a point of the stack of vector bundles of rank `n` and their
isomorphisms, the core of `TauCeti.AlgebraicGeometry.Descent.vectorBundlePseudofunctor n`: the
pullback of `𝒪_Y^n` along `f : X ⟶ Y` is `𝒪_X^n`, compatibly with composition. The automorphism
group of this point over `X` is `GL_n(Γ(X, 𝒪_X))`, compatibly with pullback.

## Main declarations

* `TauCeti.AlgebraicGeometry.Descent.freeVectorBundle n X`: the free sheaf of rank `n` on `X`, as an
  object of the stack over `X`;
* `TauCeti.AlgebraicGeometry.Descent.mapFreeVectorBundleIso n f`: its pullback along `f`, with
  `TauCeti.AlgebraicGeometry.Descent.mapFreeVectorBundleIso_id_hom` for an identity and
  `TauCeti.AlgebraicGeometry.Descent.mapFreeVectorBundleIso_comp` for a composite. On sheaves it
  is `FixedRank.pullbackFreeIso`
  (`vectorBundlePseudofunctorEquiv_map_map_comp_mapFreeVectorBundleIso`);
* `TauCeti.AlgebraicGeometry.Descent.freeVectorBundlePoint n Φ`: for a functor `Φ : C ⥤ Scheme`, the
  free sheaves on the schemes `Φ T` as a morphism from the terminal pseudofunctor on `C`, with
  `TauCeti.AlgebraicGeometry.Descent.freeVectorBundlePointIso` for pullback along a natural
  transformation;
* `TauCeti.AlgebraicGeometry.Descent.autFreeVectorBundleMulEquiv n X`: its automorphism group, with
  `TauCeti.AlgebraicGeometry.Descent.map_autFreeVectorBundleMulEquiv` for pullback.
-/

public section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.Descent

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

variable (n : ℕ) {X Y Z : Scheme.{u}}

-- Exposed so that its underlying module is definitionally Mathlib's free sheaf, on which the
-- morphisms of the statements below are defined.
/-- The free sheaf of rank `n` on `X`, as an object over `X` of the stack of vector bundles of rank
`n` and their isomorphisms. -/
@[expose]
noncomputable def freeVectorBundle (X : Scheme.{u}) :
    (vectorBundlePseudofunctor n).core.obj (.mk (op X)) :=
  (vectorBundlePseudofunctorEquiv n X).core.inverse.obj ⟨FixedRank.free X n⟩

/-- The finite locally free sheaf corresponding to `freeVectorBundle n X` is the free sheaf of
rank `n`. -/
@[simp]
lemma vectorBundlePseudofunctorEquiv_functor_obj_freeVectorBundle (X : Scheme.{u}) :
    (vectorBundlePseudofunctorEquiv n X).functor.obj (freeVectorBundle n X).of =
      FixedRank.free X n :=
  (rfl)

/-- The pullback of the free sheaf of rank `n` is the free sheaf of rank `n`. -/
noncomputable def mapFreeVectorBundleIso (f : X ⟶ Y) :
    ((vectorBundlePseudofunctor n).core.map f.op.toLoc).toFunctor.obj (freeVectorBundle n Y) ≅
      freeVectorBundle n X :=
  Core.isoMk (ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin n)))))

/-- On underlying modules, `mapFreeVectorBundleIso n f` is Mathlib's identification of the pullback
of a free sheaf. -/
@[simp]
lemma mapFreeVectorBundleIso_hom_iso_hom_hom_hom (f : X ⟶ Y) :
    (mapFreeVectorBundleIso n f).hom.iso.hom.hom.hom =
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin n))).hom :=
  (rfl)

/-- On underlying modules, the inverse of `mapFreeVectorBundleIso n f` is the inverse of Mathlib's
identification of the pullback of a free sheaf. -/
@[simp]
lemma mapFreeVectorBundleIso_inv_iso_hom_hom_hom (f : X ⟶ Y) :
    (mapFreeVectorBundleIso n f).inv.iso.hom.hom.hom =
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin n))).inv :=
  (rfl)

/-- The identifications of the pullbacks of free sheaves are compatible with composition. -/
@[reassoc]
theorem mapFreeVectorBundleIso_comp (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (hh : f ≫ g = h) :
    ((vectorBundlePseudofunctor n).core.mapComp' g.op.toLoc f.op.toLoc h.op.toLoc
        (by rw [← hh]; rfl)).hom.toNatTrans.app (freeVectorBundle n Z) ≫
      ((vectorBundlePseudofunctor n).core.map f.op.toLoc).toFunctor.map
        (mapFreeVectorBundleIso n g).hom ≫ (mapFreeVectorBundleIso n f).hom =
      (mapFreeVectorBundleIso n h).hom := by
  subst hh
  rw [show (vectorBundlePseudofunctor n).core.mapComp' g.op.toLoc f.op.toLoc (f ≫ g).op.toLoc rfl =
    (vectorBundlePseudofunctor n).core.mapComp g.op.toLoc f.op.toLoc from
      Pseudofunctor.mapComp'_eq_mapComp _ _ _]
  refine Core.hom_ext (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ ?_))
  -- On underlying modules this is the compatibility of the pullbacks of `𝒪^n`: by definition, the
  -- composition comparison of the stack is `(Scheme.Modules.pullbackComp f g).inv`
  -- (`vectorBundlePseudofunctor_mapComp_hom_toNatTrans_app_hom_hom`) and its pullback functor is
  -- `Scheme.Modules.pullback f`. `rw` with the projection lemmas fails, because the modules of the
  -- goal are the free sheaves of the lemma only by definition.
  exact Scheme.Modules.pullbackObjFreeIso_comp f g (ULift.{u} (Fin n))

/-- For a morphism `f` equal to an identity, the identification of the pullback of the free sheaf
along `f` is the unit comparison of the stack of vector bundles. -/
theorem mapFreeVectorBundleIso_id_hom (f : X ⟶ X) (hf : f = 𝟙 X) :
    (mapFreeVectorBundleIso n f).hom =
      ((vectorBundlePseudofunctor n).core.mapId' f.op.toLoc (by rw [hf]; rfl)).hom.toNatTrans.app
        (freeVectorBundle n X) := by
  have hf' : f.op.toLoc = 𝟙 _ := by rw [hf]; rfl
  have h := mapFreeVectorBundleIso_comp n f f f (by rw [hf, Category.comp_id])
  rw [← Category.assoc, ← cancel_mono (mapFreeVectorBundleIso n f).inv, Category.assoc,
    Iso.hom_inv_id, Category.comp_id] at h
  refine (Pseudofunctor.map_inj_of_eq_id _ hf').1 ?_
  rw [← cancel_epi (((vectorBundlePseudofunctor n).core.mapComp' f.op.toLoc f.op.toLoc f.op.toLoc
    (by rw [hf', Bicategory.Strict.id_comp])).hom.toNatTrans.app (freeVectorBundle n X)), h,
    Pseudofunctor.mapComp'_hom_app_comp_map_mapId'_hom_app]

/-- The identifications of the pullbacks of free sheaves are compatible with the isomorphism that
the pseudofunctor assigns to a commutative square `f ≫ g = f' ≫ g'`. -/
@[reassoc]
theorem isoMapOfCommSq_hom_comp_mapFreeVectorBundleIso {Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (f' : X ⟶ Y') (g' : Y' ⟶ Z) (h : f ≫ g = f' ≫ g') :
    ((vectorBundlePseudofunctor n).core.isoMapOfCommSq
        (CommSq.mk h).op.flip.toLoc).hom.toNatTrans.app (freeVectorBundle n Z) ≫
      ((vectorBundlePseudofunctor n).core.map f'.op.toLoc).toFunctor.map
        (mapFreeVectorBundleIso n g').hom ≫ (mapFreeVectorBundleIso n f').hom =
      ((vectorBundlePseudofunctor n).core.map f.op.toLoc).toFunctor.map
        (mapFreeVectorBundleIso n g).hom ≫ (mapFreeVectorBundleIso n f).hom := by
  rw [Pseudofunctor.isoMapOfCommSq_eq _ _ (f' ≫ g').op.toLoc (by rw [← h]; rfl), Iso.trans_hom,
    Cat.Hom₂.comp_app, Category.assoc, mapFreeVectorBundleIso_comp n f' g' (f' ≫ g') rfl,
    ← mapFreeVectorBundleIso_comp n f g (f' ≫ g') h, Iso.symm_hom,
    Cat.Hom.inv_hom_id_toNatTrans_app_assoc]

/-- `mapFreeVectorBundleIso_comp` in terms of the inverses of the identifications. -/
lemma mapFreeVectorBundleIso_inv_comp_mapComp'_hom_app (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (hh : f ≫ g = h) :
    (mapFreeVectorBundleIso n h).inv ≫ ((vectorBundlePseudofunctor n).core.mapComp' g.op.toLoc
        f.op.toLoc h.op.toLoc (by rw [← hh]; rfl)).hom.toNatTrans.app (freeVectorBundle n Z) =
      (mapFreeVectorBundleIso n f).inv ≫ ((vectorBundlePseudofunctor n).core.map
        f.op.toLoc).toFunctor.map (mapFreeVectorBundleIso n g).inv := by
  rw [Iso.inv_comp_eq, ← mapFreeVectorBundleIso_comp n f g h hh]
  simp [← Functor.map_comp]

/-- `isoMapOfCommSq_hom_comp_mapFreeVectorBundleIso` in terms of the inverses of the identifications
for `g` and `f'`. -/
lemma mapFreeVectorBundleIso_hom_comp_mapFreeVectorBundleIso_inv {Y' : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (f' : X ⟶ Y') (g' : Y' ⟶ Z) (h : f ≫ g = f' ≫ g') :
    (mapFreeVectorBundleIso n f).hom ≫ (mapFreeVectorBundleIso n f').inv =
      (((vectorBundlePseudofunctor n).core.map f.op.toLoc).toFunctor.map
          (mapFreeVectorBundleIso n g).inv ≫
        ((vectorBundlePseudofunctor n).core.isoMapOfCommSq
          (CommSq.mk h).op.flip.toLoc).hom.toNatTrans.app (freeVectorBundle n Z)) ≫
      ((vectorBundlePseudofunctor n).core.map f'.op.toLoc).toFunctor.map
        (mapFreeVectorBundleIso n g').hom := by
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc,
    isoMapOfCommSq_hom_comp_mapFreeVectorBundleIso n f g f' g' h]
  simp [← Functor.map_comp_assoc]

section Point

universe v w

variable {C : Type w} [Category.{v} C] {Φ Ψ : C ⥤ Scheme.{u}}

variable (Φ) in
-- Exposed so that the components of `freeVectorBundlePointIso` can be stated.
/-- **The free sheaves as a point of the stack of vector bundles.** For a functor `Φ : C ⥤ Scheme`,
the free sheaves of rank `n` on the schemes `Φ T` form a point of the pullback along `Φ` of the
stack of vector bundles of rank `n`. -/
@[expose]
noncomputable def freeVectorBundlePoint :
    Stack.terminal.{u + 1, u} (C := C) ⟶
      Φ.op.toPseudofunctor.comp (vectorBundlePseudofunctor n).core :=
  -- In both compatibility conditions, the pullback functors and comparisons of the composite
  -- pseudofunctor are by definition those of the stack of vector bundles at the `Φ.map _`.
  Stack.terminal.point (fun T ↦ freeVectorBundle n (Φ.obj T.as.unop))
    (fun g ↦ (mapFreeVectorBundleIso n (Φ.map g.as.unop)).symm)
    (fun T ↦ by
      rw [Pseudofunctor.comp_mapId_eq_mapId']
      exact (Iso.inv_comp_eq _).mpr ((mapFreeVectorBundleIso_id_hom n _ (Φ.map_id _)).symm.trans
        (Category.comp_id _).symm))
    (fun f g ↦ by
      rw [Pseudofunctor.comp_mapComp_eq_mapComp']
      exact mapFreeVectorBundleIso_inv_comp_mapComp'_hom_app n _ _ _ (Φ.map_comp _ _).symm)

/-- Over `T`, the point `freeVectorBundlePoint n Φ` is the free sheaf of rank `n` on `Φ T`. -/
@[simp]
lemma freeVectorBundlePoint_app_toFunctor (T : LocallyDiscrete Cᵒᵖ) :
    ((freeVectorBundlePoint n Φ).app T).toFunctor =
      (Functor.const _).obj (freeVectorBundle n (Φ.obj T.as.unop)) :=
  Stack.terminal.point_app_toFunctor _ _ _ _ T

/-- The naturality isomorphisms of `freeVectorBundlePoint n Φ` are the inverses of the
identifications of the pullbacks of free sheaves. -/
@[simp]
lemma freeVectorBundlePoint_naturality_hom_app {T T' : LocallyDiscrete Cᵒᵖ} (g : T ⟶ T')
    (z : (Stack.terminal.{u + 1, u} (C := C)).obj T) :
    ((freeVectorBundlePoint n Φ).naturality g).hom.toNatTrans.app z =
      (mapFreeVectorBundleIso n (Φ.map g.as.unop)).inv :=
  Stack.terminal.point_naturality_hom_app _ _ _ _ g z

/-- The inverses of the naturality isomorphisms of `freeVectorBundlePoint n Φ` are the
identifications of the pullbacks of free sheaves. -/
@[simp]
lemma freeVectorBundlePoint_naturality_inv_app {T T' : LocallyDiscrete Cᵒᵖ} (g : T ⟶ T')
    (z : (Stack.terminal.{u + 1, u} (C := C)).obj T) :
    ((freeVectorBundlePoint n Φ).naturality g).inv.toNatTrans.app z =
      (mapFreeVectorBundleIso n (Φ.map g.as.unop)).hom :=
  Stack.terminal.point_naturality_inv_app _ _ _ _ g z

/-- **Pullback of the free sheaves along a natural transformation** `α : Ψ ⟶ Φ`: the pullbacks along
the morphisms `α T` of the free sheaves on the schemes `Φ T` are the free sheaves on the schemes
`Ψ T`. -/
noncomputable def freeVectorBundlePointIso (α : Ψ ⟶ Φ) :
    freeVectorBundlePoint n Φ ≫ (vectorBundlePseudofunctor n).core.mapNatTrans (NatTrans.op α) ≅
      freeVectorBundlePoint n Ψ :=
  -- Both points are constant functors, by definition of `Stack.terminal.point`.
  Stack.terminal.pointIso (fun T _ ↦ mapFreeVectorBundleIso n (α.app T.as.unop)) fun g _ ↦ by
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    -- The naturality isomorphisms of `mapNatTrans` are comparisons of commutative squares and those
    -- of the points are the terms of the lemma, by definition.
    exact mapFreeVectorBundleIso_hom_comp_mapFreeVectorBundleIso_inv n (α.app _)
      (Φ.map g.as.unop) (Ψ.map g.as.unop) (α.app _) (α.naturality g.as.unop).symm

/-- The components of `freeVectorBundlePointIso` are the identifications of the pullbacks of free
sheaves. -/
@[simp]
lemma freeVectorBundlePointIso_hom_as_app_toNatTrans_app (α : Ψ ⟶ Φ) (T : LocallyDiscrete Cᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := C)).obj T) :
    ((freeVectorBundlePointIso n α).hom.as.app T).toNatTrans.app z =
      (mapFreeVectorBundleIso n (α.app T.as.unop)).hom := (rfl)

/-- The components of the inverse of `freeVectorBundlePointIso` are the inverses of the
identifications of the pullbacks of free sheaves. -/
@[simp]
lemma freeVectorBundlePointIso_inv_as_app_toNatTrans_app (α : Ψ ⟶ Φ) (T : LocallyDiscrete Cᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := C)).obj T) :
    ((freeVectorBundlePointIso n α).inv.as.app T).toNatTrans.app z =
      (mapFreeVectorBundleIso n (α.app T.as.unop)).inv := (rfl)

end Point

/-- **Pullback of trivializations.** Let `φ : E ⟶ 𝒪_Y^n` be a trivialization of a point `E` of the
stack over `Y`. Under the fibre equivalences, its pullback along `f`, followed by the identification
of the pullback of `𝒪_Y^n` with `𝒪_X^n`, is the pullback of the corresponding trivialization of
sheaves. -/
theorem vectorBundlePseudofunctorEquiv_map_map_comp_mapFreeVectorBundleIso (f : X ⟶ Y)
    {E : (vectorBundlePseudofunctor n).core.obj (.mk (op Y))} (φ : E ⟶ freeVectorBundle n Y) :
    (vectorBundlePseudofunctorEquiv n X).functor.core.map
        (((vectorBundlePseudofunctor n).core.map f.op.toLoc).toFunctor.map φ ≫
          (mapFreeVectorBundleIso n f).hom) =
      (vectorBundlePseudofunctorCoreEquivPullbackIso n f).hom.app E ≫
        (FixedRank.pullback f).core.map ((vectorBundlePseudofunctorEquiv n Y).functor.core.map φ) ≫
          (Core.isoMk (FixedRank.pullbackFreeIso n f)).hom := by
  have h : (vectorBundlePseudofunctorEquivPullbackIso n f).hom.app (freeVectorBundle n Y).of ≫
      (FixedRank.pullbackFreeIso n f).hom =
        (vectorBundlePseudofunctorEquiv n X).functor.map
          (mapFreeVectorBundleIso n f).hom.iso.hom := by
    refine ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ ?_)
    have h₁ : ((vectorBundlePseudofunctorEquivPullbackIso n f).hom.app
        (freeVectorBundle n Y).of).hom.hom = eqToHom (congrArg (·.obj.obj)
          (vectorBundlePseudofunctorEquiv_functor_obj_map_obj n f _)) := by
      rw [vectorBundlePseudofunctorEquivPullbackIso_hom_app, ObjectProperty.eqToHom_hom,
        ObjectProperty.eqToHom_hom]
    -- Both identifications of modules are equalities, whose composite is an identity.
    exact (congrArg₂ (· ≫ ·) h₁ (FixedRank.pullbackFreeIso_hom_hom_hom n f)).trans
      ((eqToHom_trans_assoc _ _ _).trans (eqToHom_self_comp _ _))
  have h' : (vectorBundlePseudofunctorCoreEquivPullbackIso n f).hom.app (freeVectorBundle n Y) ≫
      (Core.isoMk (FixedRank.pullbackFreeIso n f)).hom =
        (vectorBundlePseudofunctorEquiv n X).functor.core.map (mapFreeVectorBundleIso n f).hom :=
    Core.hom_ext ((congrArg (· ≫ _)
      (vectorBundlePseudofunctorCoreEquivPullbackIso_hom_app_iso_hom n f _)).trans h)
  rw [Functor.map_comp, ← h']
  exact (vectorBundlePseudofunctorCoreEquivPullbackIso n f).hom.naturality_assoc φ _

/-- **Trivializations and composites.** Let `t` be a trivialization of the pullback of `E` along
`g`, corresponding to the trivialization `τ` of sheaves, and let `f ≫ g = h`. Under the fibre
equivalences, the trivialization of `h^* E` induced by `t` is the pullback of `τ` along `f`, through
the composition comparison `h^* = (f ≫ g)^* ≅ f^* g^*`. -/
theorem vectorBundlePseudofunctorEquiv_map_mapComp'_comp_iso_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : X ⟶ Z) (hh : f ≫ g = h) (E : (vectorBundlePseudofunctor n).core.obj (.mk (op Z)))
    (t : ((vectorBundlePseudofunctor n).core.map g.op.toLoc).toFunctor.obj E ⟶
      freeVectorBundle n Y)
    {τ : (FixedRank.pullback g).obj ((vectorBundlePseudofunctorEquiv n Z).functor.obj E.of) ⟶
      FixedRank.free Y n}
    (hτ : τ = ((vectorBundlePseudofunctorCoreEquivPullbackIso n g).inv.app E ≫
      (vectorBundlePseudofunctorEquiv n Y).functor.core.map t).iso.hom) :
    ((vectorBundlePseudofunctorCoreEquivPullbackIso n h).inv.app E ≫
      (vectorBundlePseudofunctorEquiv n X).functor.core.map
        (((vectorBundlePseudofunctor n).core.mapComp' g.op.toLoc f.op.toLoc h.op.toLoc
          (by rw [← hh]; rfl)).hom.toNatTrans.app E ≫
            ((vectorBundlePseudofunctor n).core.map f.op.toLoc).toFunctor.map t ≫
              (mapFreeVectorBundleIso n f).hom)).iso.hom =
      eqToHom (congrArg (fun p ↦ (FixedRank.pullback p).obj
          ((vectorBundlePseudofunctorEquiv n Z).functor.obj E.of)) hh.symm) ≫
        (FixedRank.pullbackComp f g).inv.app
          ((vectorBundlePseudofunctorEquiv n Z).functor.obj E.of) ≫
        (FixedRank.pullback f).map τ ≫ (FixedRank.pullbackFreeIso n f).hom := by
  subst hτ
  have h₁ := vectorBundlePseudofunctorCoreEquivPullbackIso_comp' n f g h hh E
  -- `FixedRank.pullbackFreeIso n f`, as a morphism between images under the fibre equivalences.
  obtain ⟨ρ, hρ, h₂⟩ : ∃ ρ : (FixedRank.pullback f).core.obj
      ((vectorBundlePseudofunctorEquiv n Y).functor.core.obj (freeVectorBundle n Y)) ⟶
        (vectorBundlePseudofunctorEquiv n X).functor.core.obj (freeVectorBundle n X),
      ρ.iso.hom = (FixedRank.pullbackFreeIso n f).hom ∧
        (vectorBundlePseudofunctorEquiv n X).functor.core.map
            (((vectorBundlePseudofunctor n).core.map f.op.toLoc).toFunctor.map t ≫
              (mapFreeVectorBundleIso n f).hom) =
          (vectorBundlePseudofunctorCoreEquivPullbackIso n f).hom.app _ ≫
            (FixedRank.pullback f).core.map
              ((vectorBundlePseudofunctorEquiv n Y).functor.core.map t) ≫ ρ :=
    ⟨(Core.isoMk (FixedRank.pullbackFreeIso n f)).hom, rfl,
      vectorBundlePseudofunctorEquiv_map_map_comp_mapFreeVectorBundleIso n f t⟩
  rw [← hρ, Functor.map_comp, h₂, ← Iso.hom_inv_id_app_assoc
    (vectorBundlePseudofunctorCoreEquivPullbackIso n g) E
      ((vectorBundlePseudofunctorEquiv n Y).functor.core.map t),
    Functor.map_comp, Category.assoc, reassoc_of% h₁, Iso.inv_hom_id_app_assoc,
    Iso.hom_inv_id_app_assoc]
  have hc : (((Functor.coreComp _ _).symm ≪≫ (FixedRank.pullbackComp f g).core).inv.app
      ((vectorBundlePseudofunctorEquiv n Z).functor.core.obj E)).iso.hom =
        (FixedRank.pullbackComp f g).inv.app
          ((vectorBundlePseudofunctorEquiv n Z).functor.obj E.of) := by simp
  simp only [coreCategory_comp_iso, Iso.trans_hom, Core.eqToHom_iso, eqToIso.hom, hc,
    Functor.core_map_iso_hom]
  -- The two sides differ in the spelling of the objects of the core, which agree by definition.
  rfl

/-- **Trivializations and commutative squares.** Let `f ≫ g = f' ≫ g'`, and let `t` be a
trivialization of the pullback of `E` along `g'`, corresponding to the trivialization `τ` of
sheaves. Under the fibre equivalences, the trivialization of `f^* g^* E` induced by `t` is the
pullback of `τ` along `f'`, through the composition comparisons
`f^* g^* ≅ (f ≫ g)^* = (f' ≫ g')^* ≅ f'^* g'^*`. -/
theorem vectorBundlePseudofunctorEquiv_map_isoMapOfCommSq_comp_iso_hom {Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X ⟶ Y') (g' : Y' ⟶ Z) (h : f ≫ g = f' ≫ g')
    (E : (vectorBundlePseudofunctor n).core.obj (.mk (op Z)))
    (t : ((vectorBundlePseudofunctor n).core.map g'.op.toLoc).toFunctor.obj E ⟶
      freeVectorBundle n Y')
    {τ : (FixedRank.pullback g').obj ((vectorBundlePseudofunctorEquiv n Z).functor.obj E.of) ⟶
      FixedRank.free Y' n}
    (hτ : τ = ((vectorBundlePseudofunctorCoreEquivPullbackIso n g').inv.app E ≫
      (vectorBundlePseudofunctorEquiv n Y').functor.core.map t).iso.hom) :
    ((vectorBundlePseudofunctorCoreEquivPullbackIso n f).inv.app _ ≫
      (vectorBundlePseudofunctorEquiv n X).functor.core.map
        (((vectorBundlePseudofunctor n).core.isoMapOfCommSq
            (CommSq.mk h).op.flip.toLoc).hom.toNatTrans.app E ≫
          ((vectorBundlePseudofunctor n).core.map f'.op.toLoc).toFunctor.map t ≫
            (mapFreeVectorBundleIso n f').hom)).iso.hom =
      (FixedRank.pullback f).map
          ((vectorBundlePseudofunctorCoreEquivPullbackIso n g).hom.app E).iso.hom ≫
        (FixedRank.pullbackComp f g).hom.app
          ((vectorBundlePseudofunctorEquiv n Z).functor.obj E.of) ≫
        eqToHom (congrArg (fun p ↦ (FixedRank.pullback p).obj
          ((vectorBundlePseudofunctorEquiv n Z).functor.obj E.of)) h) ≫
        (FixedRank.pullbackComp f' g').inv.app
          ((vectorBundlePseudofunctorEquiv n Z).functor.obj E.of) ≫
        (FixedRank.pullback f').map τ ≫ (FixedRank.pullbackFreeIso n f').hom := by
  let c := (vectorBundlePseudofunctor n).core.mapComp' g.op.toLoc f.op.toLoc (f ≫ g).op.toLoc rfl
  have h₁ : (vectorBundlePseudofunctorCoreEquivPullbackIso n f).inv.app _ ≫
      (vectorBundlePseudofunctorEquiv n X).functor.core.map (c.inv.toNatTrans.app E) =
        (FixedRank.pullback f).core.map
            ((vectorBundlePseudofunctorCoreEquivPullbackIso n g).hom.app E) ≫
          ((Functor.coreComp _ _).symm ≪≫ (FixedRank.pullbackComp f g).core).hom.app _ ≫
            (vectorBundlePseudofunctorCoreEquivPullbackIso n (f ≫ g)).inv.app E := by
    have h₂ := vectorBundlePseudofunctorCoreEquivPullbackIso_comp' n f g (f ≫ g) rfl E
    rw [eqToHom_refl, Category.id_comp] at h₂
    rw [← cancel_epi ((vectorBundlePseudofunctorCoreEquivPullbackIso n f).hom.app _),
      ← cancel_epi ((vectorBundlePseudofunctorEquiv n X).functor.core.map (c.hom.toNatTrans.app E)),
      Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Cat.Hom.hom_inv_id_toNatTrans_app,
      CategoryTheory.Functor.map_id, reassoc_of% h₂, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app]
    -- Both sides are the identity of the same object, spelled through the two pullback functors of
    -- the pseudofunctor and through `FixedRank.pullback`, which agree by definition.
    rfl
  have h₃ := vectorBundlePseudofunctorEquiv_map_mapComp'_comp_iso_hom n f' g' (f ≫ g) h.symm E t hτ
  rw [Pseudofunctor.isoMapOfCommSq_eq _ _ (f ≫ g).op.toLoc rfl, Iso.trans_hom, Iso.symm_hom,
    Cat.Hom₂.comp_app, Category.assoc, Functor.map_comp, reassoc_of% h₁]
  have hc : (((Functor.coreComp _ _).symm ≪≫ (FixedRank.pullbackComp f g).core).hom.app
      ((vectorBundlePseudofunctorEquiv n Z).functor.core.obj E)).iso.hom =
        (FixedRank.pullbackComp f g).hom.app
          ((vectorBundlePseudofunctorEquiv n Z).functor.obj E.of) := by simp
  rw [coreCategory_comp_iso, Iso.trans_hom, coreCategory_comp_iso,
    Iso.trans_hom, h₃, hc, Functor.core_map_iso_hom]
  -- As above, only the spelling of the objects of the core differs.
  rfl

/-- The automorphism group of the free sheaf of rank `n` on `X`, as an object of the stack of vector
bundles, is `GL_n(Γ(X, 𝒪_X))`. -/
noncomputable def autFreeVectorBundleMulEquiv (X : Scheme.{u}) :
    Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤) ≃* Aut (freeVectorBundle n X) :=
  (FixedRank.generalLinearGroupMulEquivAutFree X n).trans <|
    ((vectorBundlePseudofunctorEquiv n X).fullyFaithfulInverse.autMulEquivOfFullyFaithful
      (FixedRank.free X n)).trans (Core.autMulEquiv _).symm

/-- The automorphism of `𝒪_X^n` given by an invertible matrix `A` is the morphism with matrix
`A`. -/
@[simp]
lemma autFreeVectorBundleMulEquiv_apply_asIso_hom_iso_hom_hom_hom
    (A : Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤)) :
    (autFreeVectorBundleMulEquiv n X A).asIso.hom.iso.hom.hom.hom =
      (freeMatrixHom (A.val.submatrix ULift.down ULift.down)).hom := by
  -- The equivalences composed after `FixedRank.generalLinearGroupMulEquivAutFree` keep the
  -- morphism.
  refine (congrArg (fun e : freeVectorBundle n X ≅ freeVectorBundle n X ↦ e.hom.iso.hom.hom.hom)
    (Core.autMulEquiv_symm_apply_asIso (freeVectorBundle n X) _)).trans ?_
  exact congrArg (fun φ ↦ φ.hom) (FixedRank.generalLinearGroupMulEquivAutFree_apply_asIso_hom_hom A)

/-- The inverse of the automorphism of `𝒪_X^n` given by an invertible matrix `A` is the morphism
with matrix `A⁻¹`. -/
@[simp]
lemma autFreeVectorBundleMulEquiv_apply_asIso_inv_iso_hom_hom_hom
    (A : Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤)) :
    (autFreeVectorBundleMulEquiv n X A).asIso.inv.iso.hom.hom.hom =
      (freeMatrixHom ((A⁻¹).val.submatrix ULift.down ULift.down)).hom := by
  rw [← autFreeVectorBundleMulEquiv_apply_asIso_hom_iso_hom_hom_hom, map_inv,
    Aut.inv_asIso, Iso.symm_hom]

/-- An automorphism `a` of `𝒪_X^n` is the morphism given by its matrix. -/
@[simp]
lemma freeMatrixHom_autFreeVectorBundleMulEquiv_symm (a : Aut (freeVectorBundle n X)) :
    (freeMatrixHom (((autFreeVectorBundleMulEquiv n X).symm a).val.submatrix
      ULift.down.{u} ULift.down.{u})).hom = a.asIso.hom.iso.hom.hom.hom := by
  rw [← autFreeVectorBundleMulEquiv_apply_asIso_hom_iso_hom_hom_hom, MulEquiv.apply_symm_apply]

/-- **Pullback of automorphisms of the free sheaf.** Pulling back along `f : X ⟶ Y` the automorphism
of `𝒪_Y^n` given by an invertible matrix pulls back the entries of the matrix. -/
theorem map_autFreeVectorBundleMulEquiv (f : X ⟶ Y)
    (A : Matrix.GeneralLinearGroup (Fin n) Γ(Y, ⊤)) :
    ((vectorBundlePseudofunctor n).core.map f.op.toLoc).toFunctor.map
        (autFreeVectorBundleMulEquiv n Y A).asIso.hom ≫ (mapFreeVectorBundleIso n f).hom =
      (mapFreeVectorBundleIso n f).hom ≫
        (autFreeVectorBundleMulEquiv n X (A.map f.appTop.hom)).asIso.hom := by
  refine Core.hom_ext (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ ?_))
  have h := pullback_map_freeMatrixHom_comp_pullbackObjFreeIso_hom f
    (A.val.submatrix (ULift.down.{u}) ULift.down)
  rw [← autFreeVectorBundleMulEquiv_apply_asIso_hom_iso_hom_hom_hom] at h
  -- On modules, the pullback functor of the stack is `Scheme.Modules.pullback f` and composition in
  -- the core and in the full subcategories is that of modules, by definition. `rw` with the
  -- projection lemmas fails, because the modules of the goal are the free sheaves of `h` only by
  -- definition.
  exact h.trans (congrArg (_ ≫ ·)
    (autFreeVectorBundleMulEquiv_apply_asIso_hom_iso_hom_hom_hom n (A.map f.appTop.hom)).symm)

end TauCeti.AlgebraicGeometry.Descent
