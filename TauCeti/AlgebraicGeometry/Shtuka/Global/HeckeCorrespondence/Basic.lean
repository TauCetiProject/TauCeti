/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.IsoOver
public import Mathlib.CategoryTheory.Comma.Basic
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Hecke correspondences on global shtukas

Let `X` be a scheme over a finite field `k`, in the applications a smooth projective curve, and let
`U` be the complement of a finite set `T` of closed points. The Hecke correspondence at the places
in `T` classifies two global shtukas `E` and `F` of rank `n` over `S` with the same legs, together
with a modification between them along `T`: an isomorphism over `S × U` which commutes with the
modifications at the legs and with the Frobenius isomorphisms. We define its groupoid of `S`-points
for every open `U` of `X`. No bound is imposed on the relative position of `E` and `F` at the places
in `T`, and the legs may meet `T`.

The morphisms of the correspondence are pairs of isomorphisms of shtukas on `X`. We obtain it as a
comma category: `OnOpen U` is the groupoid of shtukas on `X` with isomorphisms over `U` as
morphisms, `toOnOpen U` is the functor to it from the groupoid of shtukas, and an object of the
correspondence is a morphism `(toOnOpen U).obj E ⟶ (toOnOpen U).obj F`.

Correspondences are composed by the fibre product over the middle shtuka. The main result is that
for disjoint finite sets `T` and `T'` this composition is an equivalence from the fibre product to
the correspondence for `T ∪ T'`: a modification along `T ∪ T'` is a modification along `T` followed
by one along `T'`, up to unique isomorphism. The middle shtuka is glued from `E` near `T'` and `F`
near `T`. Consequently correspondences at disjoint sets of places commute. In terms of the
complements `U` and `U'`, disjointness says that `U ⊔ U' = ⊤`, and `U ⊓ U'` is the complement of
`T ∪ T'`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence`: the groupoid of pairs of shtukas
  with an isomorphism over `U`. Its projections to the source and to the target are `Comma.fst` and
  `Comma.snd`;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.restrict`: a modification along `T` is
  one along every larger set. This is transitive by
  `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.restrictTrans`, and compatible with
  composition by `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.compCompRestrict`;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.diagonal`: the identity modification,
  an equivalence for `U = ⊤`;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.comp`: the composition;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.isEquivalence_comp`: the composition
  is an equivalence if `U ⊔ U' = ⊤`;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.composableCommEquivalence`:
  correspondences at disjoint sets of places commute, compatibly with composition by
  `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.composableCommEquivalenceCompIso`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Construction 2.20.
-/

public section

open CategoryTheory Limits
open scoped CategoricalPullback

universe u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {I : Type*} [Fintype I] {m : ℕ} {ha : Nat.card k = p ^ a} {c : I → Fin m} {n : ℕ}
  {x : I → (S ⟶ Over.mk f)} {U U' W W' : X.Opens}

variable (ha c n x) in
/-- The groupoid of global shtukas on `X` with isomorphisms over the open `U` of `X` as morphisms.
This is a separate structure since `GlobalShtuka` already carries its category of shtukas on `X`.
-/
structure OnOpen (U : X.Opens) where
  /-- The underlying global shtuka. -/
  shtuka : GlobalShtuka ha c n x

namespace OnOpen

/-- Morphisms in `OnOpen` are isomorphisms over `U` of the underlying shtukas. -/
@[ext]
structure Hom (E F : OnOpen ha c n x U) where
  /-- The underlying isomorphism over `U`. -/
  isoOver : IsoOver U E.shtuka F.shtuka

instance : Groupoid (OnOpen ha c n x U) where
  Hom := Hom
  id E := ⟨.refl U E.shtuka⟩
  comp e e' := ⟨e.isoOver.trans e'.isoOver⟩
  inv e := ⟨e.isoOver.symm⟩
  id_comp e := Hom.ext <| IsoOver.ext_of_app fun j ↦ by simp
  comp_id e := Hom.ext <| IsoOver.ext_of_app fun j ↦ by simp
  assoc e e' e'' := Hom.ext <| IsoOver.ext_of_app fun j ↦ by simp
  inv_comp e := Hom.ext <| IsoOver.ext_of_app fun j ↦ by simp
  comp_inv e := Hom.ext <| IsoOver.ext_of_app fun j ↦ by simp

variable {E F G : OnOpen ha c n x U}

@[ext] theorem hom_ext {e e' : E ⟶ F} (h : e.isoOver = e'.isoOver) : e = e' := Hom.ext h

@[simp] theorem id_isoOver (E : OnOpen ha c n x U) :
    Hom.isoOver (𝟙 E) = .refl U E.shtuka := (rfl)

@[simp] theorem comp_isoOver (e : E ⟶ F) (e' : F ⟶ G) :
    (e ≫ e').isoOver = e.isoOver.trans e'.isoOver := (rfl)

@[simp] theorem inv_isoOver (e : E ⟶ F) : (inv e).isoOver = e.isoOver.symm :=
  congrArg Hom.isoOver (Groupoid.inv_eq_inv e).symm

variable (ha c n x) in
/-- The functor restricting isomorphisms over `U` to a smaller open `U'`. -/
@[expose, implicit_reducible, simps]
def restrict (h : U' ≤ U) : OnOpen ha c n x U ⥤ OnOpen ha c n x U' where
  obj E := ⟨E.shtuka⟩
  map e := ⟨e.isoOver.mono h⟩
  map_id E := hom_ext (by simp)
  map_comp e e' := hom_ext (by simp)

variable (ha c n x U) in
/-- Restricting isomorphisms over `U` to `U` does not change them. -/
def restrictRefl : restrict ha c n x (le_refl U) ≅ 𝟭 (OnOpen ha c n x U) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun e ↦ hom_ext (by simp))

@[simp] theorem restrictRefl_hom_app (E : OnOpen ha c n x U) :
    (restrictRefl ha c n x U).hom.app E = 𝟙 E := (rfl)

@[simp] theorem restrictRefl_inv_app (E : OnOpen ha c n x U) :
    (restrictRefl ha c n x U).inv.app E = 𝟙 E := (rfl)

variable (ha c n x) in
/-- Restricting isomorphisms over `U` to `U'` and then to a smaller open `W` is restricting them to
`W`. -/
def restrictTrans (h : U' ≤ U) (h' : W ≤ U') :
    restrict ha c n x h ⋙ restrict ha c n x h' ≅ restrict ha c n x (h'.trans h) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun e ↦ hom_ext (by simp))

@[simp] theorem restrictTrans_hom_app (h : U' ≤ U) (h' : W ≤ U') (E : OnOpen ha c n x U) :
    (restrictTrans ha c n x h h').hom.app E = 𝟙 ((restrict ha c n x (h'.trans h)).obj E) :=
  (rfl)

@[simp] theorem restrictTrans_inv_app (h : U' ≤ U) (h' : W ≤ U') (E : OnOpen ha c n x U) :
    (restrictTrans ha c n x h h').inv.app E = 𝟙 ((restrict ha c n x (h'.trans h)).obj E) :=
  (rfl)

end OnOpen

variable (ha c n x) in
/-- The functor sending a global shtuka to itself and an isomorphism of shtukas to its restriction
to `U`. -/
@[expose, implicit_reducible, simps]
def toOnOpen (U : X.Opens) : Core (GlobalShtuka ha c n x) ⥤ OnOpen ha c n x U where
  obj E := ⟨E.of⟩
  map e := ⟨.ofIso e.iso U⟩
  map_id E := OnOpen.hom_ext (IsoOver.ofIso_refl U E.of)
  map_comp e e' := OnOpen.hom_ext (IsoOver.ofIso_trans e.iso e'.iso U)

@[simp] theorem OnOpen.restrict_obj_toOnOpen_obj (h : U' ≤ U) (E : Core (GlobalShtuka ha c n x)) :
    (OnOpen.restrict ha c n x h).obj ((toOnOpen ha c n x U).obj E) = (toOnOpen ha c n x U').obj E :=
  rfl

/-- Restricting an isomorphism of shtukas to `U` and then to `U'` is restricting it to `U'`. -/
@[simp] theorem OnOpen.restrict_map_toOnOpen_map (h : U' ≤ U) {E F : Core (GlobalShtuka ha c n x)}
    (e : E ⟶ F) : (OnOpen.restrict ha c n x h).map ((toOnOpen ha c n x U).map e) =
      (toOnOpen ha c n x U').map e :=
  OnOpen.hom_ext (by simp)

variable (ha c n x) in
/-- Restricting shtukas to `U` and then to a smaller open `U'` is restricting them to `U'`. -/
def toOnOpenCompRestrict (h : U' ≤ U) :
    toOnOpen ha c n x U ⋙ OnOpen.restrict ha c n x h ≅ toOnOpen ha c n x U' :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by simp)

@[simp] theorem toOnOpenCompRestrict_hom_app (h : U' ≤ U) (E : Core (GlobalShtuka ha c n x)) :
    (toOnOpenCompRestrict ha c n x h).hom.app E = 𝟙 ((toOnOpen ha c n x U').obj E) := (rfl)

@[simp] theorem toOnOpenCompRestrict_inv_app (h : U' ≤ U) (E : Core (GlobalShtuka ha c n x)) :
    (toOnOpenCompRestrict ha c n x h).inv.app E = 𝟙 ((toOnOpen ha c n x U').obj E) := (rfl)

instance : (toOnOpen ha c n x ⊤).Full where
  map_surjective e := ⟨⟨isoOverTopEquiv e.isoOver⟩, OnOpen.hom_ext (by
    rw [toOnOpen_map_isoOver, ← isoOverTopEquiv_symm_apply, Equiv.symm_apply_apply])⟩

instance : (toOnOpen ha c n x ⊤).Faithful where
  map_injective h := CoreHom.ext (isoOverTopEquiv.symm.injective (by
    simpa using congrArg OnOpen.Hom.isoOver h))

instance : (toOnOpen ha c n x U).EssSurj where
  mem_essImage E := ⟨⟨E.shtuka⟩, ⟨Iso.refl _⟩⟩

/-- If `U` and `U'` cover `X`, isomorphisms of shtukas over `U` and over `U'` which agree over
`U ⊓ U'` come from a unique isomorphism of shtukas. -/
theorem existsUnique_toOnOpen_map_eq (hU : U ⊔ U' = ⊤) {E F : Core (GlobalShtuka ha c n x)}
    (e : (toOnOpen ha c n x U).obj E ⟶ (toOnOpen ha c n x U).obj F)
    (e' : (toOnOpen ha c n x U').obj E ⟶ (toOnOpen ha c n x U').obj F)
    (h : (OnOpen.restrict ha c n x (inf_le_left : U ⊓ U' ≤ U)).map e =
      (OnOpen.restrict ha c n x inf_le_right).map e') :
    ∃! i : E ⟶ F, (toOnOpen ha c n x U).map i = e ∧ (toOnOpen ha c n x U').map i = e' := by
  obtain ⟨r, ⟨hr, hr'⟩, hu⟩ := IsoOver.existsUnique_mono_eq le_top le_top hU.ge e.isoOver
    e'.isoOver (by simpa using congrArg OnOpen.Hom.isoOver h)
  obtain ⟨i, hi⟩ := (toOnOpen ha c n x ⊤).map_surjective (X := E) (Y := F) ⟨r⟩
  obtain rfl : IsoOver.ofIso i.iso ⊤ = r := by simpa using congrArg OnOpen.Hom.isoOver hi
  refine ⟨i, ⟨OnOpen.hom_ext (by simpa using hr), OnOpen.hom_ext (by simpa using hr')⟩,
    fun i' hi' ↦ (toOnOpen ha c n x ⊤).map_injective (OnOpen.hom_ext (hu _ ?_))⟩
  simp [← hi'.1, ← hi'.2]

variable (ha c n x) in
/-- The **Hecke correspondence** for global shtukas of rank `n` with legs `x`, without a bound on
the relative position: the groupoid of pairs of shtukas `left` and `right` with an isomorphism `hom`
between them over the open `U` of `X`. If `U` is the complement of a finite set `T` of closed
points, `hom` is a modification along `T`. Morphisms are pairs of isomorphisms of shtukas on `X`
which commute with the isomorphisms over `U`. -/
abbrev HeckeCorrespondence (U : X.Opens) :=
  Comma (toOnOpen ha c n x U) (toOnOpen ha c n x U)

namespace HeckeCorrespondence

variable (ha c n x) in
/-- The identity modification of a shtuka, as an object of the Hecke correspondence for `U`. -/
@[expose, implicit_reducible, simps]
def diagonal (U : X.Opens) : Core (GlobalShtuka ha c n x) ⥤ HeckeCorrespondence ha c n x U where
  obj E := { left := E, right := E, hom := 𝟙 _ }
  map e := { left := e, right := e, w := by simp }

instance : (diagonal ha c n x U).Faithful where
  map_injective h := by simpa using congrArg CommaMorphism.left h

/-- Without places to modify at, the Hecke correspondence consists of the identity modifications. -/
instance : (diagonal ha c n x ⊤).IsEquivalence where
  full.map_surjective e := ⟨e.left, Comma.hom_ext _ _ (by simp)
    ((toOnOpen ha c n x ⊤).map_injective (by simpa using e.w))⟩
  essSurj.mem_essImage E := ⟨E.left, ⟨Comma.isoMk (Iso.refl _)
    (asIso ((toOnOpen ha c n x ⊤).preimage E.hom)) (by simp)⟩⟩

variable (ha c n x) in
/-- A modification along `T` is a modification along every larger set `T'`: the functor between
Hecke correspondences which restricts the isomorphism over `U` to a smaller open `U'`. -/
@[expose, implicit_reducible]
def restrict (h : U' ≤ U) : HeckeCorrespondence ha c n x U ⥤ HeckeCorrespondence ha c n x U' :=
  Comma.map (F₁ := 𝟭 _) (F₂ := 𝟭 _) (F := OnOpen.restrict ha c n x h)
    (toOnOpenCompRestrict ha c n x h).inv (toOnOpenCompRestrict ha c n x h).hom

section Restrict

variable (h : U' ≤ U) {E F : HeckeCorrespondence ha c n x U}

@[simp] theorem restrict_obj_left : ((restrict ha c n x h).obj E).left = E.left := rfl

@[simp] theorem restrict_obj_right : ((restrict ha c n x h).obj E).right = E.right := rfl

@[simp] theorem restrict_obj_hom :
    ((restrict ha c n x h).obj E).hom = (OnOpen.restrict ha c n x h).map E.hom := by
  simp [restrict]

@[simp] theorem restrict_map_left (e : E ⟶ F) : ((restrict ha c n x h).map e).left = e.left :=
  rfl

@[simp] theorem restrict_map_right (e : E ⟶ F) : ((restrict ha c n x h).map e).right = e.right :=
  rfl

variable (ha c n x U) in
/-- Restricting modifications over `U` to `U` does not change them. -/
def restrictRefl : restrict ha c n x (le_refl U) ≅ 𝟭 (HeckeCorrespondence ha c n x U) :=
  NatIso.ofComponents (fun E ↦ Comma.isoMk (Iso.refl E.left) (Iso.refl E.right)
    (OnOpen.hom_ext (by simp))) (fun e ↦ Comma.hom_ext _ _ (by simp) (by simp))

@[simp] theorem restrictRefl_hom_app_left (E : HeckeCorrespondence ha c n x U) :
    ((restrictRefl ha c n x U).hom.app E).left = 𝟙 E.left := (rfl)

@[simp] theorem restrictRefl_hom_app_right (E : HeckeCorrespondence ha c n x U) :
    ((restrictRefl ha c n x U).hom.app E).right = 𝟙 E.right := (rfl)

@[simp] theorem restrictRefl_inv_app_left (E : HeckeCorrespondence ha c n x U) :
    ((restrictRefl ha c n x U).inv.app E).left = 𝟙 E.left := (rfl)

@[simp] theorem restrictRefl_inv_app_right (E : HeckeCorrespondence ha c n x U) :
    ((restrictRefl ha c n x U).inv.app E).right = 𝟙 E.right := (rfl)

variable (ha c n x) in
/-- Restricting modifications over `U` to `U'` and then to a smaller open `W` is restricting them to
`W`. -/
def restrictTrans (h' : W ≤ U') :
    restrict ha c n x h ⋙ restrict ha c n x h' ≅ restrict ha c n x (h'.trans h) :=
  NatIso.ofComponents (fun E ↦ Comma.isoMk (Iso.refl E.left) (Iso.refl E.right)
    (OnOpen.hom_ext (by simp))) (fun e ↦ Comma.hom_ext _ _ (by simp) (by simp))

@[simp] theorem restrictTrans_hom_app_left (h' : W ≤ U') (E : HeckeCorrespondence ha c n x U) :
    ((restrictTrans ha c n x h h').hom.app E).left = 𝟙 E.left := (rfl)

@[simp] theorem restrictTrans_hom_app_right (h' : W ≤ U') (E : HeckeCorrespondence ha c n x U) :
    ((restrictTrans ha c n x h h').hom.app E).right = 𝟙 E.right := (rfl)

@[simp] theorem restrictTrans_inv_app_left (h' : W ≤ U') (E : HeckeCorrespondence ha c n x U) :
    ((restrictTrans ha c n x h h').inv.app E).left = 𝟙 E.left := (rfl)

@[simp] theorem restrictTrans_inv_app_right (h' : W ≤ U') (E : HeckeCorrespondence ha c n x U) :
    ((restrictTrans ha c n x h h').inv.app E).right = 𝟙 E.right := (rfl)

variable (ha c n x) in
/-- The restriction of the identity modification is the identity modification. -/
def diagonalCompRestrict :
    diagonal ha c n x U ⋙ restrict ha c n x h ≅ diagonal ha c n x U' :=
  NatIso.ofComponents (fun E ↦ Comma.isoMk (Iso.refl E) (Iso.refl E)
    (OnOpen.hom_ext (by simp))) (fun e ↦ Comma.hom_ext _ _ (by simp) (by simp))

@[simp] theorem diagonalCompRestrict_hom_app_left (E : Core (GlobalShtuka ha c n x)) :
    ((diagonalCompRestrict ha c n x h).hom.app E).left = 𝟙 E := (rfl)

@[simp] theorem diagonalCompRestrict_hom_app_right (E : Core (GlobalShtuka ha c n x)) :
    ((diagonalCompRestrict ha c n x h).hom.app E).right = 𝟙 E := (rfl)

@[simp] theorem diagonalCompRestrict_inv_app_left (E : Core (GlobalShtuka ha c n x)) :
    ((diagonalCompRestrict ha c n x h).inv.app E).left = 𝟙 E := (rfl)

@[simp] theorem diagonalCompRestrict_inv_app_right (E : Core (GlobalShtuka ha c n x)) :
    ((diagonalCompRestrict ha c n x h).inv.app E).right = 𝟙 E := (rfl)

end Restrict

section Comp

variable (ha c n x) in
/-- Pairs of composable modifications: the fibre product of the Hecke correspondences for `U` and
`U'` over the groupoid of shtukas. An object consists of modifications `fst` over `U` and `snd` over
`U'` and an isomorphism `iso` of shtukas from the target of `fst` to the source of `snd`. -/
abbrev Composable (U U' : X.Opens) :=
  (Comma.snd (toOnOpen ha c n x U) (toOnOpen ha c n x U)) ⊡
    (Comma.fst (toOnOpen ha c n x U') (toOnOpen ha c n x U'))

/-- The two isomorphisms of the middle shtukas in a morphism of composable pairs commute with the
identifications `iso`. -/
@[reassoc]
theorem Composable.fst_right_comp_iso_hom {z z' : Composable ha c n x U U'} (φ : z ⟶ z') :
    φ.fst.right ≫ z'.iso.hom = z.iso.hom ≫ φ.snd.left := by
  simpa only [Comma.snd_map, Comma.fst_map] using φ.w

variable (ha c n x) in
/-- The composition of Hecke correspondences. It sends modifications `E ⤳ G` over `U` and `G ⤳ F`
over `U'` to the composite `E ⤳ F` over an open `W` contained in both. -/
@[expose, implicit_reducible, simps]
def comp (h : W ≤ U) (h' : W ≤ U') :
    Composable ha c n x U U' ⥤ HeckeCorrespondence ha c n x W where
  obj z :=
    { left := z.fst.left
      right := z.snd.right
      hom := (OnOpen.restrict ha c n x h).map z.fst.hom ≫ (toOnOpen ha c n x W).map z.iso.hom ≫
        (OnOpen.restrict ha c n x h').map z.snd.hom }
  map {z z'} φ :=
    { left := φ.fst.left
      right := φ.snd.right
      w := by
        have h₁ := ((restrict ha c n x h).map φ.fst).w
        have h₂ := ((restrict ha c n x h').map φ.snd).w
        simp only [restrict_obj_hom, restrict_map_left, restrict_map_right] at h₁ h₂
        rw [reassoc_of% h₁, ← Functor.map_comp_assoc, Composable.fst_right_comp_iso_hom,
          Functor.map_comp_assoc, h₂, Category.assoc, Category.assoc] }

variable (ha c n x) in
/-- Restricting a composite over `W` to a smaller open `W'` gives the composite over `W'`. -/
def compCompRestrict (h : W ≤ U) (h' : W ≤ U') (hW : W' ≤ W) :
    comp ha c n x h h' ⋙ restrict ha c n x hW ≅ comp ha c n x (hW.trans h) (hW.trans h') :=
  NatIso.ofComponents (fun z ↦ Comma.isoMk (Iso.refl z.fst.left) (Iso.refl z.snd.right)
    (OnOpen.hom_ext (by simp))) (fun e ↦ Comma.hom_ext _ _ (by simp) (by simp))

@[simp] theorem compCompRestrict_hom_app_left (h : W ≤ U) (h' : W ≤ U') (hW : W' ≤ W)
    (z : Composable ha c n x U U') :
    ((compCompRestrict ha c n x h h' hW).hom.app z).left = 𝟙 z.fst.left := (rfl)

@[simp] theorem compCompRestrict_hom_app_right (h : W ≤ U) (h' : W ≤ U') (hW : W' ≤ W)
    (z : Composable ha c n x U U') :
    ((compCompRestrict ha c n x h h' hW).hom.app z).right = 𝟙 z.snd.right := (rfl)

@[simp] theorem compCompRestrict_inv_app_left (h : W ≤ U) (h' : W ≤ U') (hW : W' ≤ W)
    (z : Composable ha c n x U U') :
    ((compCompRestrict ha c n x h h' hW).inv.app z).left = 𝟙 z.fst.left := (rfl)

@[simp] theorem compCompRestrict_inv_app_right (h : W ≤ U) (h' : W ≤ U') (hW : W' ≤ W)
    (z : Composable ha c n x U U') :
    ((compCompRestrict ha c n x h h' hW).inv.app z).right = 𝟙 z.snd.right := (rfl)

namespace Composable

variable {z z' : Composable ha c n x U U'}

/-- Over `U'`, a morphism of composable pairs is determined on the middle shtuka by its value on the
target, since the second modification is an isomorphism there. -/
theorem toOnOpen_map_fst_right (φ : z ⟶ z') :
    (toOnOpen ha c n x U').map φ.fst.right =
      (toOnOpen ha c n x U').map z.iso.hom ≫ z.snd.hom ≫
        (toOnOpen ha c n x U').map φ.snd.right ≫ inv z'.snd.hom ≫
          (toOnOpen ha c n x U').map z'.iso.inv := by
  have hw : (toOnOpen ha c n x U').map φ.snd.left ≫ z'.snd.hom =
    z.snd.hom ≫ (toOnOpen ha c n x U').map φ.snd.right := φ.snd.w
  rw [← reassoc_of% hw, IsIso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← fst_right_comp_iso_hom_assoc, Iso.hom_inv_id, Category.comp_id]

/-- If `U` and `U'` cover `X`, a morphism of composable pairs is determined by its values on the
source and the target. -/
theorem hom_ext_of_sup_eq_top (hU : U ⊔ U' = ⊤) {φ ψ : z ⟶ z'} (hl : φ.fst.left = ψ.fst.left)
    (hr : φ.snd.right = ψ.snd.right) : φ = ψ := by
  have h₁ (φ : z ⟶ z') : (toOnOpen ha c n x U).map φ.fst.right =
      inv z.fst.hom ≫ (toOnOpen ha c n x U).map φ.fst.left ≫ z'.fst.hom := by simp
  have hm : φ.fst.right = ψ.fst.right :=
    (existsUnique_toOnOpen_map_eq hU _ _ (by simp)).unique ⟨rfl, rfl⟩
      ⟨by rw [h₁, h₁, hl], by rw [toOnOpen_map_fst_right, toOnOpen_map_fst_right, hr]⟩
  have hm' : φ.snd.left = ψ.snd.left := by
    rw [← cancel_epi z.iso.hom, ← fst_right_comp_iso_hom, ← fst_right_comp_iso_hom, hm]
  exact CategoricalPullback.hom_ext (Comma.hom_ext _ _ hl hm) (Comma.hom_ext _ _ hm' hr)

/-- If `U` and `U'` cover `X`, isomorphisms `l` of the sources and `r` of the targets which commute
with the composite modifications over `U ⊓ U'` come from a morphism of composable pairs. -/
theorem exists_hom_of_sup_eq_top (hU : U ⊔ U' = ⊤) (l : z.fst.left ⟶ z'.fst.left)
    (r : z.snd.right ⟶ z'.snd.right)
    (h : (toOnOpen ha c n x (U ⊓ U')).map l ≫
        (OnOpen.restrict ha c n x inf_le_left).map z'.fst.hom ≫
          (toOnOpen ha c n x _).map z'.iso.hom ≫
            (OnOpen.restrict ha c n x inf_le_right).map z'.snd.hom =
      ((OnOpen.restrict ha c n x inf_le_left).map z.fst.hom ≫
        (toOnOpen ha c n x _).map z.iso.hom ≫
          (OnOpen.restrict ha c n x inf_le_right).map z.snd.hom) ≫ (toOnOpen ha c n x _).map r) :
    ∃ φ : z ⟶ z', φ.fst.left = l ∧ φ.snd.right = r := by
  obtain ⟨i, ⟨hi, hi'⟩, -⟩ := existsUnique_toOnOpen_map_eq hU
    (inv z.fst.hom ≫ (toOnOpen ha c n x U).map l ≫ z'.fst.hom)
    ((toOnOpen ha c n x U').map z.iso.hom ≫ z.snd.hom ≫
      (toOnOpen ha c n x U').map r ≫ inv z'.snd.hom ≫ (toOnOpen ha c n x U').map z'.iso.inv) (by
    simp only [Functor.map_comp, Functor.map_inv, OnOpen.restrict_map_toOnOpen_map,
      IsIso.inv_comp_eq]
    simp only [Category.assoc] at h
    rw [← reassoc_of% h]
    simp [← Functor.map_comp])
  refine ⟨{ fst := { left := l, right := i, w := ?_ }
            snd := { left := z.iso.inv ≫ i ≫ z'.iso.hom, right := r, w := ?_ }
            w := ?_ }, rfl, rfl⟩
  · rw [hi, IsIso.hom_inv_id_assoc]
  · simp [hi']
  · simp

end Composable

/-- **Modifications along disjoint sets of places.** Let `U` and `U'` cover `X`. Then composition is
an equivalence from the composable pairs of modifications over `U` and over `U'` to the
modifications over `U ⊓ U'`. -/
theorem isEquivalence_comp (h : W ≤ U) (h' : W ≤ U') (hU : U ⊔ U' = ⊤)
    (hW : U ⊓ U' ≤ W) : (comp ha c n x h h').IsEquivalence := by
  obtain rfl : W = U ⊓ U' := le_antisymm (le_inf h h') hW
  refine { faithful.map_injective hφ := ?_, full.map_surjective φ := ?_,
           essSurj.mem_essImage w := ?_ }
  · exact Composable.hom_ext_of_sup_eq_top hU (by simpa using congrArg CommaMorphism.left hφ)
      (by simpa using congrArg CommaMorphism.right hφ)
  · obtain ⟨ψ, hl, hr⟩ := Composable.exists_hom_of_sup_eq_top hU φ.left φ.right
      (by simpa only [comp_obj_hom] using φ.w)
    exact ⟨ψ, Comma.hom_ext _ _ (by simpa using hl) (by simpa using hr)⟩
  · obtain ⟨G, s, t, hst⟩ := exists_glue hU w.hom.isoOver
    let s' : (toOnOpen ha c n x U).obj ⟨G⟩ ⟶ (toOnOpen ha c n x U).obj w.left := ⟨s⟩
    let t' : (toOnOpen ha c n x U').obj ⟨G⟩ ⟶ (toOnOpen ha c n x U').obj w.right := ⟨t⟩
    have hst' : (OnOpen.restrict ha c n x inf_le_left).map s' ≫ w.hom =
        (OnOpen.restrict ha c n x inf_le_right).map t' :=
      OnOpen.hom_ext (by simpa using hst)
    refine ⟨⟨⟨w.left, ⟨G⟩, inv s'⟩, ⟨⟨G⟩, w.right, t'⟩, Iso.refl _⟩,
      ⟨Comma.isoMk (Iso.refl w.left) (Iso.refl w.right) ?_⟩⟩
    simp [← hst']

/-- The case of `isEquivalence_comp` for modifications over `U'` followed by modifications over `U`,
with composites over `U ⊓ U'`. -/
private theorem isEquivalence_comp_swap (hU : U ⊔ U' = ⊤) :
    (comp ha c n x (inf_le_right : U ⊓ U' ≤ U') inf_le_left).IsEquivalence :=
  isEquivalence_comp inf_le_right inf_le_left (sup_comm U' U ▸ hU) (inf_comm U' U).le

variable (ha c n x) in
/-- **Hecke correspondences at disjoint sets of places commute.** If `U` and `U'` cover `X`, pairs
of a modification over `U` followed by one over `U'` correspond to pairs of a modification over `U'`
followed by one over `U`. By `composableCommEquivalenceCompIso`, corresponding pairs have
isomorphic composites. -/
def composableCommEquivalence (hU : U ⊔ U' = ⊤) :
    Composable ha c n x U U' ≌ Composable ha c n x U' U :=
  have := isEquivalence_comp (ha := ha) (c := c) (n := n) (x := x) inf_le_left inf_le_right
    hU le_rfl
  have := isEquivalence_comp_swap (ha := ha) (c := c) (n := n) (x := x) hU
  (comp ha c n x (inf_le_left : U ⊓ U' ≤ U) inf_le_right).asEquivalence.trans
    (comp ha c n x (inf_le_right : U ⊓ U' ≤ U') inf_le_left).asEquivalence.symm

variable (ha c n x) in
/-- Pairs which correspond under `composableCommEquivalence` have isomorphic composites. In
particular they have isomorphic sources and isomorphic targets. -/
def composableCommEquivalenceCompIso (hU : U ⊔ U' = ⊤) :
    (composableCommEquivalence ha c n x hU).functor ⋙
        comp ha c n x (inf_le_right : U ⊓ U' ≤ U') inf_le_left ≅
      comp ha c n x inf_le_left inf_le_right :=
  have := isEquivalence_comp_swap (ha := ha) (c := c) (n := n) (x := x) hU
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (comp ha c n x inf_le_right inf_le_left).asEquivalence.counitIso ≪≫
      Functor.rightUnitor _

end Comp

end HeckeCorrespondence
end
end TauCeti.AlgebraicGeometry.GlobalShtuka
