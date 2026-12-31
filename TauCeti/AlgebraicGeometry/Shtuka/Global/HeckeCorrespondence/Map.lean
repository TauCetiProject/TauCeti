/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.HeckeCorrespondence.Basic
public import TauCeti.AlgebraicGeometry.Shtuka.Global.LocalExtension
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Map

/-!
# Functoriality of Hecke correspondences on global shtukas

Let `Φ` be a functor from global shtukas to global shtukas on `X`, for instance base change or the
partial Frobenius. If `Φ` also acts on isomorphisms over opens of `X`, in the sense of
`TauCeti.AlgebraicGeometry.GlobalShtuka.LocalExtension`, it sends a modification `E ⤳ F` over `U` to
a modification `Φ E ⤳ Φ F` over `U`. We obtain a functor between Hecke correspondences which lies
over `Φ` on the sources and on the targets.

This functor commutes with composition of modifications, with restriction to a smaller open, and
with the identity modifications. It respects identities and composites of functors, and an
isomorphism `Φ ≅ Ψ` which is natural for isomorphisms over `U` induces an isomorphism of functors.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.LocalExtension.onOpen`: the action on the groupoid of
  shtukas with isomorphisms over `U` as morphisms;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.map`: the action on the Hecke
  correspondence, with
  `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.mapId`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.mapComp` and
  `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.mapIso`;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.compCompMap`: compatibility with the
  composition of modifications.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Construction 2.20 and Section 3.
-/

public section

open CategoryTheory Limits
open scoped CategoricalPullback

universe u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S S' S'' : Over (Spec (.of k))}
  {I I' I'' : Type*} [Fintype I] [Fintype I'] [Fintype I''] {m m' m'' : ℕ}
  {ha : Nat.card k = p ^ a} {n : ℕ}
  {c : I → Fin m} {x : I → (S ⟶ Over.mk f)} {c' : I' → Fin m'} {x' : I' → (S' ⟶ Over.mk f)}
  {c'' : I'' → Fin m''} {x'' : I'' → (S'' ⟶ Over.mk f)}
  {Φ Ψ : GlobalShtuka ha c n x ⥤ GlobalShtuka ha c' n x'}
  {Θ : GlobalShtuka ha c' n x' ⥤ GlobalShtuka ha c'' n x''}

namespace LocalExtension

/-- A local extension of `Φ`, as a functor between the groupoids of shtukas with isomorphisms over
`U` as morphisms. On objects it is `Φ`. -/
@[expose, implicit_reducible, simps]
def onOpen (η : LocalExtension Φ) (U : X.Opens) : OnOpen ha c n x U ⥤ OnOpen ha c' n x' U where
  obj E := ⟨Φ.obj E.shtuka⟩
  map e := ⟨η.map e.isoOver⟩
  map_id E := OnOpen.hom_ext (by simp)
  map_comp e e' := OnOpen.hom_ext (by simp)

/-- Restricting isomorphisms of shtukas to `U` commutes with `Φ` and its local extension. -/
def toOnOpenCompOnOpen (η : LocalExtension Φ) (U : X.Opens) :
    toOnOpen ha c n x U ⋙ η.onOpen U ≅ Φ.core ⋙ toOnOpen ha c' n x' U :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun e ↦
    OnOpen.hom_ext (IsoOver.ext_of_app fun j ↦ by simp)

@[simp] theorem toOnOpenCompOnOpen_hom_app (η : LocalExtension Φ) (U : X.Opens)
    (E : Core (GlobalShtuka ha c n x)) : (η.toOnOpenCompOnOpen U).hom.app E = 𝟙 _ := (rfl)

@[simp] theorem toOnOpenCompOnOpen_inv_app (η : LocalExtension Φ) (U : X.Opens)
    (E : Core (GlobalShtuka ha c n x)) : (η.toOnOpenCompOnOpen U).inv.app E = 𝟙 _ := (rfl)

end LocalExtension

namespace HeckeCorrespondence

/-- The functor between Hecke correspondences induced by a functor `Φ` of global shtukas which acts
on isomorphisms over opens. It sends a modification `E ⤳ F` over `U` to `Φ E ⤳ Φ F`. -/
@[expose, implicit_reducible]
def map (η : LocalExtension Φ) (U : X.Opens) :
    HeckeCorrespondence ha c n x U ⥤ HeckeCorrespondence ha c' n x' U :=
  Comma.map (F₁ := Φ.core) (F₂ := Φ.core) (F := η.onOpen U)
    (η.toOnOpenCompOnOpen U).inv (η.toOnOpenCompOnOpen U).hom

section Map

variable (η : LocalExtension Φ) {U : X.Opens} {E F : HeckeCorrespondence ha c n x U}

@[simp] theorem map_obj_left : ((map η U).obj E).left = Φ.core.obj E.left := rfl

@[simp] theorem map_obj_right : ((map η U).obj E).right = Φ.core.obj E.right := rfl

@[simp] theorem map_obj_hom : ((map η U).obj E).hom = (η.onOpen U).map E.hom := by
  simp [map]

@[simp] theorem map_map_left (e : E ⟶ F) : ((map η U).map e).left = Φ.core.map e.left := rfl

@[simp] theorem map_map_right (e : E ⟶ F) : ((map η U).map e).right = Φ.core.map e.right := rfl

end Map

section Functoriality

variable {U U' : X.Opens}

/-! The two functors compared by `mapId`, `mapComp`, `restrictCompMap` and `diagonalCompMap` agree
by definition on the sources and the targets of modifications, so the components of these
isomorphisms are identities. The functor `map` applies `Φ.core` to the sources and the targets, also
by definition, so `mapIso` is natural by the naturality of `α.core`. -/

variable (ha c n x U) in
/-- The identity functor of shtukas induces the identity functor of the Hecke correspondence. -/
def mapId : map (.id ha n c x) U ≅ 𝟭 (HeckeCorrespondence ha c n x U) :=
  NatIso.ofComponents (fun E ↦ Comma.isoMk (Iso.refl E.left) (Iso.refl E.right)
    (OnOpen.hom_ext (IsoOver.ext_of_app fun j ↦ by simp)))
    (fun e ↦ Comma.hom_ext _ _ (Core.hom_ext (by simp)) (Core.hom_ext (by simp)))

@[simp] theorem mapId_hom_app_left (E : HeckeCorrespondence ha c n x U) :
    ((mapId ha n c x U).hom.app E).left = 𝟙 E.left := (rfl)

@[simp] theorem mapId_hom_app_right (E : HeckeCorrespondence ha c n x U) :
    ((mapId ha n c x U).hom.app E).right = 𝟙 E.right := (rfl)

@[simp] theorem mapId_inv_app_left (E : HeckeCorrespondence ha c n x U) :
    ((mapId ha n c x U).inv.app E).left = 𝟙 E.left := (rfl)

@[simp] theorem mapId_inv_app_right (E : HeckeCorrespondence ha c n x U) :
    ((mapId ha n c x U).inv.app E).right = 𝟙 E.right := (rfl)

/-- The functor induced by a composite is the composite of the induced functors. -/
def mapComp (η : LocalExtension Φ) (θ : LocalExtension Θ) (U : X.Opens) :
    map (η.comp θ) U ≅ map η U ⋙ map θ U :=
  NatIso.ofComponents (fun E ↦ Comma.isoMk (Iso.refl _) (Iso.refl _)
    (OnOpen.hom_ext (IsoOver.ext_of_app fun j ↦ by simp)))
    (fun e ↦ Comma.hom_ext _ _ (Core.hom_ext (by simp)) (Core.hom_ext (by simp)))

@[simp] theorem mapComp_hom_app_left (η : LocalExtension Φ) (θ : LocalExtension Θ)
    (E : HeckeCorrespondence ha c n x U) :
    ((mapComp η θ U).hom.app E).left = 𝟙 (((map η U ⋙ map θ U).obj E).left) := (rfl)

@[simp] theorem mapComp_hom_app_right (η : LocalExtension Φ) (θ : LocalExtension Θ)
    (E : HeckeCorrespondence ha c n x U) :
    ((mapComp η θ U).hom.app E).right = 𝟙 (((map η U ⋙ map θ U).obj E).right) := (rfl)

@[simp] theorem mapComp_inv_app_left (η : LocalExtension Φ) (θ : LocalExtension Θ)
    (E : HeckeCorrespondence ha c n x U) :
    ((mapComp η θ U).inv.app E).left = 𝟙 (((map η U ⋙ map θ U).obj E).left) := (rfl)

@[simp] theorem mapComp_inv_app_right (η : LocalExtension Φ) (θ : LocalExtension Θ)
    (E : HeckeCorrespondence ha c n x U) :
    ((mapComp η θ U).inv.app E).right = 𝟙 (((map η U ⋙ map θ U).obj E).right) := (rfl)

section MapIso

variable {η : LocalExtension Φ} {θ : LocalExtension Ψ} (α : Φ ≅ Ψ)
  (H : ∀ {E F : GlobalShtuka ha c n x} (e : IsoOver U E F),
    (η.map e).trans (.ofIso (α.app F) U) = (IsoOver.ofIso (α.app E) U).trans (θ.map e))

/-- An isomorphism of functors which is natural for isomorphisms over `U` induces an isomorphism
between the functors of Hecke correspondences. -/
def mapIso : map η U ≅ map θ U :=
  NatIso.ofComponents (fun E ↦ Comma.isoMk (α.core.app E.left) (α.core.app E.right)
    (OnOpen.hom_ext (IsoOver.ext_of_app fun j ↦ by
      simpa using congr((($(H E.hom.isoOver)).app j).hom).symm)))
    (fun e ↦ Comma.hom_ext _ _ (α.core.hom.naturality e.left) (α.core.hom.naturality e.right))

@[simp] theorem mapIso_hom_app_left (E : HeckeCorrespondence ha c n x U) :
    ((mapIso α H).hom.app E).left = α.core.hom.app E.left := (rfl)

@[simp] theorem mapIso_hom_app_right (E : HeckeCorrespondence ha c n x U) :
    ((mapIso α H).hom.app E).right = α.core.hom.app E.right := (rfl)

@[simp] theorem mapIso_inv_app_left (E : HeckeCorrespondence ha c n x U) :
    ((mapIso α H).inv.app E).left = α.core.inv.app E.left := (rfl)

@[simp] theorem mapIso_inv_app_right (E : HeckeCorrespondence ha c n x U) :
    ((mapIso α H).inv.app E).right = α.core.inv.app E.right := (rfl)

end MapIso

variable (η : LocalExtension Φ)

/-- The functors induced by `Φ` commute with restricting modifications to a smaller open. -/
def restrictCompMap (h : U' ≤ U) :
    restrict ha c n x h ⋙ map η U' ≅ map η U ⋙ restrict ha c' n x' h :=
  NatIso.ofComponents (fun E ↦ Comma.isoMk (Iso.refl _) (Iso.refl _)
    (OnOpen.hom_ext (IsoOver.ext_of_app fun j ↦ by simp)))
    (fun e ↦ Comma.hom_ext _ _ (by simp) (by simp))

@[simp] theorem restrictCompMap_hom_app_left (h : U' ≤ U) (E : HeckeCorrespondence ha c n x U) :
    ((restrictCompMap η h).hom.app E).left = 𝟙 (Φ.core.obj E.left) := (rfl)

@[simp] theorem restrictCompMap_hom_app_right (h : U' ≤ U) (E : HeckeCorrespondence ha c n x U) :
    ((restrictCompMap η h).hom.app E).right = 𝟙 (Φ.core.obj E.right) := (rfl)

@[simp] theorem restrictCompMap_inv_app_left (h : U' ≤ U) (E : HeckeCorrespondence ha c n x U) :
    ((restrictCompMap η h).inv.app E).left = 𝟙 (Φ.core.obj E.left) := (rfl)

@[simp] theorem restrictCompMap_inv_app_right (h : U' ≤ U) (E : HeckeCorrespondence ha c n x U) :
    ((restrictCompMap η h).inv.app E).right = 𝟙 (Φ.core.obj E.right) := (rfl)

/-- The functor induced by `Φ` sends the identity modification of `E` to that of `Φ E`. -/
def diagonalCompMap (U : X.Opens) :
    diagonal ha c n x U ⋙ map η U ≅ Φ.core ⋙ diagonal ha c' n x' U :=
  NatIso.ofComponents (fun E ↦ Comma.isoMk (Iso.refl _) (Iso.refl _)
    (OnOpen.hom_ext (IsoOver.ext_of_app fun j ↦ by simp)))
    (fun e ↦ Comma.hom_ext _ _ (by simp) (by simp))

@[simp] theorem diagonalCompMap_hom_app_left (E : Core (GlobalShtuka ha c n x)) :
    ((diagonalCompMap η U).hom.app E).left = 𝟙 (Φ.core.obj E) := (rfl)

@[simp] theorem diagonalCompMap_hom_app_right (E : Core (GlobalShtuka ha c n x)) :
    ((diagonalCompMap η U).hom.app E).right = 𝟙 (Φ.core.obj E) := (rfl)

@[simp] theorem diagonalCompMap_inv_app_left (E : Core (GlobalShtuka ha c n x)) :
    ((diagonalCompMap η U).inv.app E).left = 𝟙 (Φ.core.obj E) := (rfl)

@[simp] theorem diagonalCompMap_inv_app_right (E : Core (GlobalShtuka ha c n x)) :
    ((diagonalCompMap η U).inv.app E).right = 𝟙 (Φ.core.obj E) := (rfl)

end Functoriality

section Comp

variable (η : LocalExtension Φ) {U U' W : X.Opens}

/-- The functor induced by `Φ` on pairs of composable modifications. It applies `Φ` to the two
modifications and to the identification of the middle shtukas. -/
@[expose, implicit_reducible]
def composableMap (U U' : X.Opens) : Composable ha c n x U U' ⥤ Composable ha c' n x' U U' :=
  CategoricalPullback.map
    { left := map η U
      right := map η U'
      base := Φ.core
      squareLeft := ⟨(Comma.mapSnd _ _).symm⟩
      squareRight := ⟨(Comma.mapFst _ _).symm⟩ }

variable (z : Composable ha c n x U U')

@[simp] theorem composableMap_obj_fst :
    ((composableMap η U U').obj z).fst = (map η U).obj z.fst := rfl

@[simp] theorem composableMap_obj_snd :
    ((composableMap η U U').obj z).snd = (map η U').obj z.snd := rfl

@[simp] theorem composableMap_obj_iso :
    ((composableMap η U U').obj z).iso = Φ.core.mapIso z.iso := by
  refine Iso.ext ?_
  simp only [composableMap, CategoricalPullback.map_obj_iso_hom]
  -- the two squares of the transformation commute on the nose, so their components are identities
  exact (Category.id_comp _).trans (Category.comp_id _)

@[simp] theorem composableMap_map_fst {z z' : Composable ha c n x U U'} (φ : z ⟶ z') :
    ((composableMap η U U').map φ).fst = (map η U).map φ.fst := rfl

@[simp] theorem composableMap_map_snd {z z' : Composable ha c n x U U'} (φ : z ⟶ z') :
    ((composableMap η U U').map φ).snd = (map η U').map φ.snd := rfl

/-- **Compatibility with composition.** The functor induced by `Φ` sends the composite of two
modifications to the composite of their images. -/
def compCompMap (h : W ≤ U) (h' : W ≤ U') :
    comp ha c n x h h' ⋙ map η W ≅ composableMap η U U' ⋙ comp ha c' n x' h h' :=
  NatIso.ofComponents (fun z ↦ Comma.isoMk (Iso.refl _) (Iso.refl _)
    (OnOpen.hom_ext (IsoOver.ext_of_app fun j ↦ by simp)))
    (fun e ↦
      -- both functors send `e` to `Φ.core.map e.fst.left` and `Φ.core.map e.snd.right`
      Comma.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))

@[simp] theorem compCompMap_hom_app_left (h : W ≤ U) (h' : W ≤ U') :
    ((compCompMap η h h').hom.app z).left = 𝟙 (Φ.core.obj z.fst.left) := (rfl)

@[simp] theorem compCompMap_hom_app_right (h : W ≤ U) (h' : W ≤ U') :
    ((compCompMap η h h').hom.app z).right = 𝟙 (Φ.core.obj z.snd.right) := (rfl)

@[simp] theorem compCompMap_inv_app_left (h : W ≤ U) (h' : W ≤ U') :
    ((compCompMap η h h').inv.app z).left = 𝟙 (Φ.core.obj z.fst.left) := (rfl)

@[simp] theorem compCompMap_inv_app_right (h : W ≤ U) (h' : W ≤ U') :
    ((compCompMap η h h').inv.app z).right = 𝟙 (Φ.core.obj z.snd.right) := (rfl)

end Comp

end HeckeCorrespondence
end
end TauCeti.AlgebraicGeometry.GlobalShtuka
