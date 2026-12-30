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
  {x : I → (S ⟶ Over.mk f)} {U U' : X.Opens}

variable (ha c n x) in
/-- The groupoid of global shtukas on `X` with isomorphisms over the open `U` of `X` as morphisms.
This is a separate structure since `GlobalShtuka` already carries its category of shtukas on `X`.
-/
structure OnOpen (U : X.Opens) where
  /-- The underlying global shtuka. -/
  shtuka : GlobalShtuka ha c n x

namespace OnOpen

instance : Groupoid (OnOpen ha c n x U) where
  Hom E F := IsoOver U E.shtuka F.shtuka
  id E := .refl U E.shtuka
  comp e e' := e.trans e'
  inv e := e.symm
  id_comp e := IsoOver.ext_of_app fun j ↦ by simp
  comp_id e := IsoOver.ext_of_app fun j ↦ by simp
  assoc e e' e'' := IsoOver.ext_of_app fun j ↦ by simp
  inv_comp e := IsoOver.ext_of_app fun j ↦ by simp
  comp_inv e := IsoOver.ext_of_app fun j ↦ by simp

theorem id_eq (E : OnOpen ha c n x U) : 𝟙 E = IsoOver.refl U E.shtuka := (rfl)

theorem comp_eq {E F G : OnOpen ha c n x U} (e : E ⟶ F) (e' : F ⟶ G) :
    e ≫ e' = IsoOver.trans e e' := (rfl)

theorem inv_eq {E F : OnOpen ha c n x U} (e : E ⟶ F) : inv e = IsoOver.symm e :=
  (Groupoid.inv_eq_inv e).symm

end OnOpen

variable (ha c n x) in
/-- The functor sending a global shtuka to itself and an isomorphism of shtukas to its restriction
to `U`. -/
@[expose]
def toOnOpen (U : X.Opens) : Core (GlobalShtuka ha c n x) ⥤ OnOpen ha c n x U where
  obj E := ⟨E.of⟩
  map e := IsoOver.ofIso e.iso U
  map_id E := IsoOver.ext_of_app fun j ↦ by simp [OnOpen.id_eq]
  map_comp e e' := IsoOver.ext_of_app fun j ↦ by simp [OnOpen.comp_eq]

theorem toOnOpen_map {E F : Core (GlobalShtuka ha c n x)} (e : E ⟶ F) :
    (toOnOpen ha c n x U).map e = IsoOver.ofIso e.iso U := (rfl)

section RestrictHom

variable {E F G : Core (GlobalShtuka ha c n x)}

/-- The restriction of an isomorphism over `U` between two global shtukas to a smaller open `U'`. -/
def restrictHom (h : U' ≤ U) (e : (toOnOpen ha c n x U).obj E ⟶ (toOnOpen ha c n x U).obj F) :
    (toOnOpen ha c n x U').obj E ⟶ (toOnOpen ha c n x U').obj F := IsoOver.mono e h

theorem restrictHom_eq (h : U' ≤ U)
    (e : (toOnOpen ha c n x U).obj E ⟶ (toOnOpen ha c n x U).obj F) :
    restrictHom h e = IsoOver.mono e h := (rfl)

@[simp, reassoc] theorem restrictHom_comp (h : U' ≤ U)
    (e : (toOnOpen ha c n x U).obj E ⟶ (toOnOpen ha c n x U).obj F)
    (e' : (toOnOpen ha c n x U).obj F ⟶ (toOnOpen ha c n x U).obj G) :
    restrictHom h (e ≫ e') = restrictHom h e ≫ restrictHom h e' :=
  IsoOver.mono_trans h e e'

/-- Restricting an isomorphism of shtukas to `U` and then to `U'` is restricting it to `U'`. -/
@[simp] theorem restrictHom_toOnOpen_map (h : U' ≤ U) (e : E ⟶ F) :
    restrictHom h ((toOnOpen ha c n x U).map e) = (toOnOpen ha c n x U').map e :=
  IsoOver.mono_ofIso h e.iso

@[simp] theorem restrictHom_id (h : U' ≤ U) :
    restrictHom h (𝟙 ((toOnOpen ha c n x U).obj E)) = 𝟙 _ := by
  rw [← CategoryTheory.Functor.map_id, restrictHom_toOnOpen_map, CategoryTheory.Functor.map_id]

@[simp] theorem restrictHom_inv (h : U' ≤ U)
    (e : (toOnOpen ha c n x U).obj E ⟶ (toOnOpen ha c n x U).obj F) :
    restrictHom h (inv e) = inv (restrictHom h e) :=
  IsIso.eq_inv_of_hom_inv_id (by
    rw [← restrictHom_comp, IsIso.hom_inv_id, restrictHom_id])

end RestrictHom

instance : (toOnOpen ha c n x ⊤).Full where
  map_surjective e := ⟨⟨isoOverTopEquiv e⟩,
    (isoOverTopEquiv_symm_apply _).symm.trans (isoOverTopEquiv.symm_apply_apply e)⟩

instance : (toOnOpen ha c n x ⊤).Faithful where
  map_injective {_ _ e e'} h := CoreHom.ext (isoOverTopEquiv.symm.injective
    ((isoOverTopEquiv_symm_apply e.iso).trans (h.trans (isoOverTopEquiv_symm_apply e'.iso).symm)))

instance : (toOnOpen ha c n x U).EssSurj where
  mem_essImage E := ⟨⟨E.shtuka⟩, ⟨Iso.refl _⟩⟩

/-- If `U` and `U'` cover `X`, isomorphisms of shtukas over `U` and over `U'` which agree over
`U ⊓ U'` come from a unique isomorphism of shtukas. -/
theorem existsUnique_toOnOpen_map_eq (hU : U ⊔ U' = ⊤) {E F : Core (GlobalShtuka ha c n x)}
    (e : (toOnOpen ha c n x U).obj E ⟶ (toOnOpen ha c n x U).obj F)
    (e' : (toOnOpen ha c n x U').obj E ⟶ (toOnOpen ha c n x U').obj F)
    (h : restrictHom (inf_le_left : U ⊓ U' ≤ U) e = restrictHom inf_le_right e') :
    ∃! i : E ⟶ F, (toOnOpen ha c n x U).map i = e ∧ (toOnOpen ha c n x U').map i = e' := by
  obtain ⟨r, ⟨rfl, rfl⟩, hu⟩ := IsoOver.existsUnique_mono_eq le_top le_top hU.ge e e' h
  obtain ⟨i, rfl⟩ := (toOnOpen ha c n x ⊤).map_surjective r
  exact ⟨i, ⟨(restrictHom_toOnOpen_map le_top i).symm, (restrictHom_toOnOpen_map le_top i).symm⟩,
    fun i' hi' ↦ (toOnOpen ha c n x ⊤).map_injective (hu _
      ⟨(restrictHom_toOnOpen_map le_top i').trans hi'.1,
        (restrictHom_toOnOpen_map le_top i').trans hi'.2⟩)⟩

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
@[expose, simps]
def diagonal (U : X.Opens) : Core (GlobalShtuka ha c n x) ⥤ HeckeCorrespondence ha c n x U where
  obj E := { left := E, right := E, hom := 𝟙 _ }
  map e := { left := e, right := e, w := by simp }

instance : (diagonal ha c n x U).Faithful where
  map_injective h := congrArg CommaMorphism.left h

/-- Without places to modify at, the Hecke correspondence consists of the identity modifications. -/
instance : (diagonal ha c n x ⊤).IsEquivalence where
  full.map_surjective e := ⟨e.left, Comma.hom_ext _ _ rfl
    ((toOnOpen ha c n x ⊤).map_injective
      ((Category.comp_id _).symm.trans (e.w.trans (Category.id_comp _))))⟩
  essSurj.mem_essImage E := ⟨E.left, ⟨Comma.isoMk (Iso.refl _)
    (asIso ((toOnOpen ha c n x ⊤).preimage E.hom)) (by
      -- The source and the target of `(diagonal ha c n x ⊤).obj E.left` are `E.left` by definition.
      change (toOnOpen ha c n x ⊤).map (𝟙 E.left) ≫ E.hom =
        𝟙 _ ≫ (toOnOpen ha c n x ⊤).map ((toOnOpen ha c n x ⊤).preimage E.hom)
      simp)⟩⟩

/-- The two isomorphisms of shtukas in a morphism of the Hecke correspondence commute with the
modifications over every open contained in `U`. -/
@[reassoc]
theorem toOnOpen_map_left_restrictHom_hom (h : U' ≤ U) {E F : HeckeCorrespondence ha c n x U}
    (e : E ⟶ F) : (toOnOpen ha c n x U').map e.left ≫ restrictHom h F.hom =
      restrictHom h E.hom ≫ (toOnOpen ha c n x U').map e.right := by
  simpa only [restrictHom_comp, restrictHom_toOnOpen_map] using congr(restrictHom h $e.w)

variable (ha c n x) in
/-- A modification along `T` is a modification along every larger set `T'`: the functor between
Hecke correspondences which restricts the isomorphism over `U` to a smaller open `U'`. -/
@[expose, simps]
def restrict (h : U' ≤ U) : HeckeCorrespondence ha c n x U ⥤ HeckeCorrespondence ha c n x U' where
  obj E := { left := E.left, right := E.right, hom := restrictHom h E.hom }
  map e := {
    left := e.left
    right := e.right
    w := toOnOpen_map_left_restrictHom_hom h e }

section Comp

variable {W : X.Opens}

variable (ha c n x) in
/-- Pairs of composable modifications: the fibre product of the Hecke correspondences for `U` and
`U'` over the groupoid of shtukas. An object consists of modifications `fst` over `U` and `snd` over
`U'` and an isomorphism `iso` of shtukas from the target of `fst` to the source of `snd`. -/
abbrev Composable (U U' : X.Opens) :=
  (Comma.snd (toOnOpen ha c n x U) (toOnOpen ha c n x U)) ⊡
    (Comma.fst (toOnOpen ha c n x U') (toOnOpen ha c n x U'))

variable (ha c n x) in
/-- The composition of Hecke correspondences. It sends modifications `E ⤳ G` over `U` and `G ⤳ F`
over `U'` to the composite `E ⤳ F` over an open `W` contained in both. -/
@[expose, simps]
def comp (h : W ≤ U) (h' : W ≤ U') :
    Composable ha c n x U U' ⥤ HeckeCorrespondence ha c n x W where
  obj z :=
    { left := z.fst.left
      right := z.snd.right
      hom := restrictHom h z.fst.hom ≫ (toOnOpen ha c n x W).map z.iso.hom ≫
        restrictHom h' z.snd.hom }
  map {z z'} φ :=
    { left := φ.fst.left
      right := φ.snd.right
      w := by
        have hφ : φ.fst.right ≫ z'.iso.hom = z.iso.hom ≫ φ.snd.left := φ.w
        have : (toOnOpen ha c n x W).map φ.fst.left ≫ restrictHom h z'.fst.hom ≫
            (toOnOpen ha c n x W).map z'.iso.hom ≫ restrictHom h' z'.snd.hom =
              (restrictHom h z.fst.hom ≫ (toOnOpen ha c n x W).map z.iso.hom ≫
                restrictHom h' z.snd.hom) ≫ (toOnOpen ha c n x W).map φ.snd.right := by
          rw [toOnOpen_map_left_restrictHom_hom_assoc, ← Functor.map_comp_assoc, hφ,
            Functor.map_comp_assoc, toOnOpen_map_left_restrictHom_hom, Category.assoc,
            Category.assoc]
        -- The composite modifications are the `hom` fields of the two objects.
        exact this }

namespace Composable

variable {z z' : Composable ha c n x U U'}

/-- Over `U'`, a morphism of composable pairs is determined on the middle shtuka by its value on the
target, since the second modification is an isomorphism there. -/
theorem toOnOpen_map_fst_right (φ : z ⟶ z') :
    (toOnOpen ha c n x U').map φ.fst.right =
      (toOnOpen ha c n x U').map z.iso.hom ≫ z.snd.hom ≫
        (toOnOpen ha c n x U').map φ.snd.right ≫ inv z'.snd.hom ≫
          (toOnOpen ha c n x U').map z'.iso.inv := by
  have hφ : φ.fst.right ≫ z'.iso.hom = z.iso.hom ≫ φ.snd.left := φ.w
  have hw : (toOnOpen ha c n x U').map φ.snd.left ≫ z'.snd.hom =
    z.snd.hom ≫ (toOnOpen ha c n x U').map φ.snd.right := φ.snd.w
  rw [← reassoc_of% hw, IsIso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← reassoc_of% hφ, Iso.hom_inv_id, Category.comp_id]

/-- If `U` and `U'` cover `X`, a morphism of composable pairs is determined by its values on the
source and the target. -/
theorem hom_ext_of_sup_eq_top (hU : U ⊔ U' = ⊤) {φ ψ : z ⟶ z'} (hl : φ.fst.left = ψ.fst.left)
    (hr : φ.snd.right = ψ.snd.right) : φ = ψ := by
  have h₁ (φ : z ⟶ z') : (toOnOpen ha c n x U).map φ.fst.right =
      inv z.fst.hom ≫ (toOnOpen ha c n x U).map φ.fst.left ≫ z'.fst.hom := by simp
  have hm : φ.fst.right = ψ.fst.right :=
    (existsUnique_toOnOpen_map_eq hU _ _ (by simp)).unique ⟨rfl, rfl⟩
      ⟨by rw [h₁, h₁, hl], by rw [toOnOpen_map_fst_right, toOnOpen_map_fst_right, hr]⟩
  have hφ (φ : z ⟶ z') : φ.fst.right ≫ z'.iso.hom = z.iso.hom ≫ φ.snd.left := φ.w
  have hm' : φ.snd.left = ψ.snd.left := by rw [← cancel_epi z.iso.hom, ← hφ, ← hφ, hm]
  exact CategoricalPullback.hom_ext (Comma.hom_ext _ _ hl hm) (Comma.hom_ext _ _ hm' hr)

/-- If `U` and `U'` cover `X`, isomorphisms `l` of the sources and `r` of the targets which commute
with the composite modifications over `U ⊓ U'` come from a morphism of composable pairs. -/
theorem exists_hom_of_sup_eq_top (hU : U ⊔ U' = ⊤) (l : z.fst.left ⟶ z'.fst.left)
    (r : z.snd.right ⟶ z'.snd.right)
    (h : (toOnOpen ha c n x (U ⊓ U')).map l ≫ restrictHom inf_le_left z'.fst.hom ≫
        (toOnOpen ha c n x _).map z'.iso.hom ≫ restrictHom inf_le_right z'.snd.hom =
      (restrictHom inf_le_left z.fst.hom ≫ (toOnOpen ha c n x _).map z.iso.hom ≫
        restrictHom inf_le_right z.snd.hom) ≫ (toOnOpen ha c n x _).map r) :
    ∃ φ : z ⟶ z', φ.fst.left = l ∧ φ.snd.right = r := by
  obtain ⟨i, ⟨hi, hi'⟩, -⟩ := existsUnique_toOnOpen_map_eq hU
    (inv z.fst.hom ≫ (toOnOpen ha c n x U).map l ≫ z'.fst.hom)
    ((toOnOpen ha c n x U').map z.iso.hom ≫ z.snd.hom ≫
      (toOnOpen ha c n x U').map r ≫ inv z'.snd.hom ≫ (toOnOpen ha c n x U').map z'.iso.inv) (by
    simp only [restrictHom_comp, restrictHom_inv, restrictHom_toOnOpen_map, IsIso.inv_comp_eq]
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
  · exact Composable.hom_ext_of_sup_eq_top hU (congrArg CommaMorphism.left hφ :)
      (congrArg CommaMorphism.right hφ :)
  · obtain ⟨ψ, hl, hr⟩ := Composable.exists_hom_of_sup_eq_top hU φ.left φ.right φ.w
    exact ⟨ψ, Comma.hom_ext _ _ hl hr⟩
  · obtain ⟨G, s, t, hst⟩ := exists_glue hU w.hom
    -- By definition, morphisms in `OnOpen` are isomorphisms over the open, with `IsoOver.trans` as
    -- composition.
    let G' : Core (GlobalShtuka ha c n x) := ⟨G⟩
    let s' : (toOnOpen ha c n x U).obj G' ⟶ (toOnOpen ha c n x U).obj w.left := s
    let t' : (toOnOpen ha c n x U').obj G' ⟶ (toOnOpen ha c n x U').obj w.right := t
    have hst' : restrictHom inf_le_left s' ≫ w.hom = restrictHom inf_le_right t' := hst
    refine ⟨⟨⟨w.left, G', inv s'⟩, ⟨G', w.right, t'⟩, Iso.refl _⟩,
      ⟨Comma.isoMk (Iso.refl w.left) (Iso.refl w.right) ?_⟩⟩
    -- By definition of `comp`, the source and the target of the composite are `w.left` and
    -- `w.right`.
    change (toOnOpen ha c n x _).map (𝟙 w.left) ≫ w.hom = (restrictHom h (inv s') ≫
      (toOnOpen ha c n x _).map (𝟙 G') ≫ restrictHom h' t') ≫ (toOnOpen ha c n x _).map (𝟙 w.right)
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
