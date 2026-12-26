/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Cocone.Equivalence
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.TwoFiberProduct
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct

/-!
# The groupoid of isomorphisms of a morphism from a presheaf

Let `P` be a presheaf of sets on a category `C`, `H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` a pseudofunctor
with groupoid fibres and `h : P ⟶ H` a strong transformation from the discrete pseudofunctor of `P`.
The isomorphisms between the values of `h` are the arrows of a groupoid object
`GroupoidObject.isom h = (P, R)`: a section of `R` over `U` is a triple of sections `x` and `y` of
`P` over `U` and an isomorphism `h x ≅ h y`. So `R` is the 2-fibre product `P ×_H P`, and `(P, R)`
is the groupoid attached to `h` in Stacks, Lemma 94.16.1 (04T4), where `P` is an algebraic space and
`H` an algebraic stack.

The groupoid object comes with a tautological cocone `GroupoidObject.isom.cocone h` with values in
`H`, and the strong transformation from its pseudofunctor to `H` is fully faithful on fibres. If `P`
is a sheaf and `H` is a prestack for a topology `J`, then `R` is a sheaf. If `h` has a retraction
`H ⟶ P`, then `R` is a presheaf of groups over `P`.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.isom h`: the groupoid object `(P, P ×_H P)`.
* `TauCeti.CategoryTheory.GroupoidObject.isom.cocone h`: the tautological cocone.
* `TauCeti.CategoryTheory.GroupoidObject.isom.toStrongTrans h`: the strong transformation from its
  pseudofunctor to `H`, with `fullyFaithfulToStrongTransApp`.
* `TauCeti.CategoryTheory.GroupoidObject.isom.isPrestack_toPseudofunctor`: the pseudofunctor of the
  groupoid object is a prestack if `H` is.
* `TauCeti.CategoryTheory.GroupoidObject.isom.isSheaf_R`: the presheaf of arrows is a sheaf if `P`
  is a sheaf and `H` is a prestack.
* `TauCeti.CategoryTheory.GroupoidObject.isom.s_eq_t`: if `h` has a retraction `H ⟶ P`, then the
  source and the target of `isom h` agree, and
  `TauCeti.CategoryTheory.GroupoidObject.isom.arrowEquivAut`: its arrows with source `p` are the
  automorphisms of `h p`, compatibly with units, composition and restriction.

## References

* [Stacks Project, Lemma 94.16.1](https://stacks.math.columbia.edu/tag/04T4)
-/

public noncomputable section

universe w' w v u

open CategoryTheory Opposite Bicategory Pseudofunctor
open Pseudofunctor.StrongTrans
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.CategoryTheory.GroupoidObject

section Aux

/-! The computations for restriction of arrows. They are stated in abstract categories, because in
the fibres of a pseudofunctor the terms are only type-correct up to unfolding the restriction of
sections. -/

variable {D : Type*} [Category* D] {E : Type*} [Category* E] (G : D ⥤ E)

private lemma restrict_id_aux {x₁ x₂ x₃ y₁ y₂ y₃ : D} {a : x₁ ⟶ x₂} {us : x₂ ⟶ x₃} {b : y₁ ≅ y₂}
    {ut : y₂ ⟶ y₃} {os : x₁ ⟶ x₃} {ot : y₁ ⟶ y₃} {M : x₂ ⟶ y₂} {m : x₃ ⟶ y₃}
    (es : a ≫ us = os) (et : b.hom ≫ ut = ot) (hn : M ≫ ut = us ≫ m) :
    (a ≫ M ≫ b.inv) ≫ ot = os ≫ m := by
  simp [← es, ← et, hn]

private lemma restrict_comp_aux {p₁ p₂ q₁ q₂ : D} {a₁ : p₁ ⟶ p₂} {b₁ : q₁ ≅ q₂} {m : p₂ ⟶ q₂}
    {x₁ x₂ x₃ y₁ y₂ y₃ : E} {A : x₁ ⟶ x₂} {B : y₁ ≅ y₂} {M : x₂ ⟶ y₂} {cs : x₂ ⟶ G.obj p₂}
    {ct : y₂ ⟶ G.obj q₂} {os : x₁ ⟶ x₃} {ot : y₁ ⟶ y₃} {a₂ : x₃ ⟶ G.obj p₁} {b₂ : y₃ ≅ G.obj q₁}
    (es : A ≫ cs = os ≫ a₂ ≫ G.map a₁) (et : B.hom ≫ ct = ot ≫ b₂.hom ≫ G.map b₁.hom)
    (hn : M ≫ ct = cs ≫ G.map m) :
    (A ≫ M ≫ B.inv) ≫ ot = os ≫ a₂ ≫ G.map (a₁ ≫ m ≫ b₁.inv) ≫ b₂.inv := by
  have et' : ot = B.hom ≫ ct ≫ G.map b₁.inv ≫ b₂.inv := by
    rw [reassoc_of% et, ← G.map_comp_assoc, b₁.hom_inv_id]
    simp
  simp [et', reassoc_of% hn, reassoc_of% es]

private lemma restrict_c_aux {p₁ p₂ p₃ p₄ : D} {m : p₁ ⟶ p₂} {o : p₂ ⟶ p₃} {m' : p₃ ⟶ p₄}
    {x₁ x₂ x₃ x₄ : E} {a : x₁ ⟶ G.obj p₁} {b : x₂ ≅ G.obj p₂} {c : x₃ ⟶ G.obj p₃}
    {d : G.obj p₄ ⟶ x₄} {O : x₂ ⟶ x₃} (hk : O ≫ c = b.hom ≫ G.map o) :
    a ≫ G.map (m ≫ o ≫ m') ≫ d = (a ≫ G.map m ≫ b.inv) ≫ O ≫ c ≫ G.map m' ≫ d := by
  simp [reassoc_of% hk]

private lemma restrict_e_aux {p : D} {x : E} (b : x ≅ G.obj p) :
    b.hom ≫ G.map (𝟙 p) ≫ b.inv = 𝟙 x := by
  simp

private lemma restrict_i_aux {p q : D} {x y : E} (a : x ≅ G.obj p) (b : y ≅ G.obj q) (m : p ⟶ q)
    [IsIso m] (n : x ⟶ y) (hn : n = a.hom ≫ G.map m ≫ b.inv) [IsIso n] :
    b.hom ≫ G.map (inv m) ≫ a.inv = inv n := by
  subst hn
  simp

private lemma restrict_cell_aux {p q : D} {x y : E} (a : x ⟶ G.obj p) (b : y ≅ G.obj q)
    (m : p ⟶ q) {o : x ⟶ x} {o' : y ⟶ y} (ho : o = 𝟙 x) (ho' : o' = 𝟙 y) :
    (a ≫ G.map m ≫ b.inv) ≫ o' ≫ b.hom = o ≫ a ≫ G.map m := by
  simp [ho, ho']

end Aux

variable {C : Type u} [Category.{v} C] {P : Cᵒᵖ ⥤ Type w}
  {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w w'}} (h : ofPresheaf.{w'} P ⟶ H)

/-- An arrow of the groupoid object `GroupoidObject.isom h` over `U`: two sections of `P` over `U`
and a morphism between their values under `h`. -/
structure IsomArrow (U : Cᵒᵖ) : Type w where
  /-- The source of the arrow. -/
  source : P.obj U
  /-- The target of the arrow. -/
  target : P.obj U
  /-- The morphism between the values of `h`. -/
  hom : objApp h (a := .mk U) source ⟶ objApp h (a := .mk U) target

namespace IsomArrow

variable {h} {U V : Cᵒᵖ}

/-- Two arrows are equal if their sources and targets are, and their morphisms agree through the
identifications of the values of `h` at equal sections. -/
lemma ext_of_comp_objAppMap {r r' : IsomArrow h U} (hs : r.source = r'.source)
    (ht : r.target = r'.target)
    (hh : r.hom ≫ objAppMap h (a := .mk U) ht = objAppMap h (a := .mk U) hs ≫ r'.hom) :
    r = r' := by
  obtain ⟨x, y, φ⟩ := r
  obtain ⟨x', y', φ'⟩ := r'
  dsimp only at hs ht hh
  subst hs ht
  simpa using hh

variable (h) in
/-- Restriction of arrows: the restriction of the morphism, read through the comparison of `h` with
restriction. -/
@[expose, simps]
def map (f : U ⟶ V) (r : IsomArrow h U) : IsomArrow h V where
  source := P.map f r.source
  target := P.map f r.target
  hom := (objAppIso h (a := .mk U) (b := .mk V) f.toLoc r.source).hom ≫
    (H.map f.toLoc).toFunctor.map r.hom ≫
      (objAppIso h (a := .mk U) (b := .mk V) f.toLoc r.target).inv

/-- Restriction along the identity is the identity. -/
lemma map_id (r : IsomArrow h U) : map h (𝟙 U) r = r :=
  have hs : P.map (𝟙 U) r.source = r.source := by simp
  have ht : P.map (𝟙 U) r.target = r.target := by simp
  -- The comparison of `h` with restriction along the identity is the unit of `H`.
  ext_of_comp_objAppMap hs ht (restrict_id_aux
    (objAppIso_id_hom_comp_mapId h (a := .mk U) r.source hs)
    (objAppIso_id_hom_comp_mapId h (a := .mk U) r.target ht)
    ((H.mapId (.mk U)).hom.toNatTrans.naturality r.hom))

/-- Restriction along a composite is the composite of the restrictions. -/
lemma map_comp {W : Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) (r : IsomArrow h U) :
    map h (f ≫ g) r = map h g (map h f r) :=
  have hs : P.map (f ≫ g) r.source = P.map g (P.map f r.source) := by simp
  have ht : P.map (f ≫ g) r.target = P.map g (P.map f r.target) := by simp
  -- The comparison of `h` with restriction along a composite is the compositor of `H`.
  ext_of_comp_objAppMap hs ht (restrict_comp_aux (H.map g.toLoc).toFunctor
    (objAppIso_comp_hom_comp_mapComp h (a := .mk U) f.toLoc g.toLoc r.source hs)
    (objAppIso_comp_hom_comp_mapComp h (a := .mk U) f.toLoc g.toLoc r.target ht)
    ((H.mapComp f.toLoc g.toLoc).hom.toNatTrans.naturality r.hom))

end IsomArrow

variable [∀ U : LocallyDiscrete Cᵒᵖ, IsGroupoid (H.obj U)]

/-- The morphism of an arrow is an isomorphism, since the fibres of `H` are groupoids. -/
instance IsomArrow.isIso_hom {U : Cᵒᵖ} (r : IsomArrow h U) : IsIso r.hom :=
  IsGroupoid.all_isIso r.hom

/-- The isomorphism between the values of `h` given by an arrow. -/
@[expose, simps]
def IsomArrow.iso {U : Cᵒᵖ} (r : IsomArrow h U) :
    objApp h (a := .mk U) r.source ≅ objApp h (a := .mk U) r.target where
  hom := r.hom
  inv := inv r.hom

/-- **The groupoid of isomorphisms** of a strong transformation `h : P ⟶ H` from a presheaf to a
pseudofunctor with groupoid fibres: the presheaf of objects is `P`, and the arrows from `x` to `y`
are the isomorphisms `h x ≅ h y` (Stacks, Lemma 94.16.1 (04T4)).

The body is exposed because the sections of its presheaf of arrows are, by definition, the elements
of `IsomArrow h`. -/
@[stacks 04T4, expose, simps X]
def isom : GroupoidObject.{w} C where
  X := P
  R :=
    { obj U := IsomArrow h U
      map f := ↾(IsomArrow.map h f)
      map_id U := by ext r; exact r.map_id
      map_comp f g := by ext r; exact r.map_comp f g }
  s := { app U := ↾IsomArrow.source }
  t := { app U := ↾IsomArrow.target }
  e :=
    { app U := ↾fun x ↦ ⟨x, x, 𝟙 _⟩
      naturality U V f := by
        ext x
        exact congrArg (IsomArrow.mk (h := h) (P.map f x) (P.map f x))
          (restrict_e_aux (H.map f.toLoc).toFunctor (objAppIso h (a := .mk U) f.toLoc x)).symm }
  i :=
    { app U := ↾fun r ↦ ⟨r.target, r.source, inv r.hom⟩
      naturality U V f := by
        ext r
        exact congrArg (IsomArrow.mk (h := h) (P.map f r.target) (P.map f r.source))
          (restrict_i_aux (H.map f.toLoc).toFunctor (objAppIso h (a := .mk U) f.toLoc r.source)
            (objAppIso h (a := .mk U) f.toLoc r.target) r.hom _ rfl).symm }
  c U r r' e := ⟨r.source, r'.target, r.hom ≫ objAppMap h (a := .mk U) e ≫ r'.hom⟩
  map_c U V f r r' e := by
    exact congrArg (IsomArrow.mk (h := h) (P.map f r.source) (P.map f r'.target))
      (restrict_c_aux (H.map f.toLoc).toFunctor
        (objAppMap_comp_objAppIso_hom h (a := .mk U) (b := .mk V) f.toLoc e))
  s_e _ _ := rfl
  t_e _ _ := rfl
  s_c _ _ _ _ := rfl
  t_c _ _ _ _ := rfl
  e_c U r := congrArg (IsomArrow.mk r.source r.target)
    ((Category.id_comp _).trans (objAppMap_rfl_assoc h (a := .mk U) _ r.hom))
  c_e U r := congrArg (IsomArrow.mk r.source r.target)
    ((congrArg (r.hom ≫ ·) (objAppMap_rfl_assoc h (a := .mk U) _ (𝟙 _))).trans (Category.comp_id _))
  c_assoc _ r r' r'' _ _ := congrArg (IsomArrow.mk r.source r''.target) (by simp)
  s_i _ _ := rfl
  t_i _ _ := rfl
  c_i U r := congrArg (IsomArrow.mk r.source r.source)
    ((congrArg (r.hom ≫ ·) (objAppMap_rfl_assoc h (a := .mk U) _ (inv r.hom))).trans
      (IsIso.hom_inv_id _))
  i_c U r := congrArg (IsomArrow.mk r.target r.target)
    ((congrArg (inv r.hom ≫ ·) (objAppMap_rfl_assoc h (a := .mk U) _ r.hom)).trans
      (IsIso.inv_hom_id _))

namespace isom

section Projections

variable {U V : Cᵒᵖ}

/-- The source of an arrow of `isom h`. -/
@[simp]
lemma s_app_apply (r : IsomArrow h U) : (isom h).s.app U r = r.source :=
  (rfl)

/-- The target of an arrow of `isom h`. -/
@[simp]
lemma t_app_apply (r : IsomArrow h U) : (isom h).t.app U r = r.target :=
  (rfl)

/-- The identity arrow of `x` is the identity of `h x`. -/
@[simp]
lemma e_app_apply (x : P.obj U) : (isom h).e.app U x = (⟨x, x, 𝟙 _⟩ : IsomArrow h U) :=
  (rfl)

/-- The inverse of an arrow is given by the inverse isomorphism. -/
@[simp]
lemma i_app_apply (r : IsomArrow h U) :
    (isom h).i.app U r = (⟨r.target, r.source, inv r.hom⟩ : IsomArrow h U) :=
  (rfl)

/-- The composite of two arrows is the composite of the isomorphisms, through the identification of
the values of `h` at the target of the first and at the source of the second. -/
lemma c_apply (r r' : IsomArrow h U) (e : r.target = r'.source) :
    (isom h).c (U := U) r r' e =
      (⟨r.source, r'.target, r.hom ≫ objAppMap h (a := .mk U) e ≫ r'.hom⟩ : IsomArrow h U) :=
  (rfl)

/-- Restriction of arrows is `IsomArrow.map`. -/
@[simp]
lemma R_map_apply (f : U ⟶ V) (r : IsomArrow h U) :
    (isom h).R.map f r = IsomArrow.map h f r :=
  (rfl)

end Projections

variable {a b : LocallyDiscrete Cᵒᵖ}

/-- The invertible modification `h ∘ s ≅ h ∘ t` whose component at an arrow is the isomorphism which
the arrow is. -/
def modificationIso :
    ofPresheafMap.{w'} (isom h).s ≫ h ≅ ofPresheafMap.{w'} (isom h).t ≫ h :=
  isoOfCells (P := P) (Q := (isom h).R) h (fun a (r : IsomArrow h a.as) ↦ r.iso)
    (fun a _ f (r : IsomArrow h a.as) ↦
      restrict_cell_aux (H.map f).toFunctor (objAppIso h f r.source).hom
        (objAppIso h f r.target) r.hom (objAppMap_rfl h _) (objAppMap_rfl h _))

/-- The component of `modificationIso h` at an arrow is the isomorphism which the arrow is. -/
lemma cellApp_modificationIso_hom (r : IsomArrow h a.as) :
    cellApp (P := P) (h := h) (modificationIso h).hom (a := a) r = r.hom :=
  cellApp_isoOfCells_hom _ _ _ _

/-- **The tautological cocone** under the groupoid of isomorphisms of `h`: the strong transformation
`h` with, for every arrow, the isomorphism which it is.

The body is exposed because the values of `toStrongTrans h` are, by definition, those of `h`. -/
@[expose] def cocone : Cocone.{w'} (isom h) H where
  hom := h
  iso := modificationIso h
  cellApp_c r r' e := (arrowApp_rfl _ _).trans <|
    (cellApp_modificationIso_hom h (IsomArrow.mk _ _ _)).trans <|
      (congrArg₂ (fun s t ↦ s ≫ objAppMap h e ≫ t) (cellApp_modificationIso_hom h r)
        (cellApp_modificationIso_hom h r')).symm

/-- The strong transformation underlying the tautological cocone is `h`. -/
@[simp]
lemma cocone_hom : (cocone h).hom = h :=
  (rfl)

/-- The invertible modification of the tautological cocone is `modificationIso h`. -/
@[simp]
lemma cocone_iso : (cocone h).iso = modificationIso h :=
  (rfl)

/-- The strong transformation from the pseudofunctor of the groupoid of isomorphisms of `h` to `H`:
it sends a section `x` of `P` to `h x`, and an arrow to the isomorphism which it is. -/
@[expose] def toStrongTrans : toPseudofunctor.{w'} (isom h) ⟶ H :=
  (cocone h).toStrongTrans

/-- The definition of `toStrongTrans`. -/
lemma toStrongTrans_def : toStrongTrans h = (cocone h).toStrongTrans :=
  (rfl)

/-- The value of `toStrongTrans h` at a section `x` of `P` is `h x`. -/
@[simp]
lemma toStrongTrans_app_toFunctor_obj (x : (toPseudofunctor.{w'} (isom h)).obj a) :
    ((toStrongTrans h).app a).toFunctor.obj x = objApp h x.as :=
  (rfl)

/-- The value of `toStrongTrans h` at a morphism is the underlying isomorphism, through the
identifications of the values of `h` at equal sections. -/
lemma toStrongTrans_app_toFunctor_map {x y : (toPseudofunctor.{w'} (isom h)).obj a} (φ : x ⟶ y) :
    ((toStrongTrans h).app a).toFunctor.map φ =
      objAppMap h φ.s_arr.symm ≫ IsomArrow.hom φ.arr ≫ objAppMap h φ.t_arr :=
  ((cocone h).map_def φ).trans ((arrowApp_def _ _ _ _).trans
    (congrArg (fun t ↦ _ ≫ t ≫ _) (cellApp_modificationIso_hom h _)))

/-- **The groupoid of isomorphisms embeds in `H`**: the strong transformation `toStrongTrans h` is
fully faithful on fibres (Stacks, Lemma 94.16.1 (04T4)). -/
def fullyFaithfulToStrongTransApp (a : LocallyDiscrete Cᵒᵖ) :
    ((toStrongTrans h).app a).toFunctor.FullyFaithful where
  preimage {x y} ψ := ⟨(⟨x.as, y.as, ψ⟩ : IsomArrow h a.as), rfl, rfl⟩
  map_preimage {x y} ψ := by
    exact (toStrongTrans_app_toFunctor_map h _).trans (objAppMap_rfl_comp_comp_objAppMap_rfl h ψ)
  preimage_map {x y} φ := by
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    obtain ⟨⟨x', y', ψ⟩, hs, ht⟩ := φ
    obtain rfl : x' = x := hs
    obtain rfl : y' = y := ht
    refine Fiber.hom_ext (congrArg (IsomArrow.mk x' y') ?_)
    exact (toStrongTrans_app_toFunctor_map h _).trans (objAppMap_rfl_comp_comp_objAppMap_rfl h ψ)

/-- The restriction of `toStrongTrans h` to the objects is `h`. -/
def ofObjectsCompToStrongTransIso : ofObjects (isom h) ≫ toStrongTrans h ≅ h :=
  (cocone h).ofObjectsCompToStrongTransIso

instance full_toStrongTrans_app : ((toStrongTrans h).app a).toFunctor.Full :=
  (fullyFaithfulToStrongTransApp h a).full

instance faithful_toStrongTrans_app : ((toStrongTrans h).app a).toFunctor.Faithful :=
  (fullyFaithfulToStrongTransApp h a).faithful

variable {J : GrothendieckTopology C}

/-- The pseudofunctor of the groupoid of isomorphisms of a strong transformation to a prestack is a
prestack. -/
instance isPrestack_toPseudofunctor [H.IsPrestack J] :
    (toPseudofunctor.{w'} (isom h)).IsPrestack J :=
  isPrestack_source_of_fullyFaithful (toStrongTrans h) fun _ ↦ fullyFaithfulToStrongTransApp h _

/-- **The presheaf of arrows is a sheaf** if `P` is a sheaf and `H` is a prestack. -/
theorem isSheaf_R [H.IsPrestack J] (hP : Presieve.IsSheaf J P) :
    Presieve.IsSheaf J (isom h).R := by
  -- The presheaf of arrows is the 2-fibre product `P ×_H P`, which is a stack.
  have : (ofPresheaf.{w'} (isom h).X).IsStack J := (isStack_ofPresheaf_iff _ J).2 hP
  exact (isStack_ofPresheaf_iff.{w'} _ J).1 ((isStack_iff_of_isEquivalence
    (toTwoFiberProduct (toStrongTrans h))
    fun U ↦ isEquivalence_toTwoFiberProduct_app (toStrongTrans h) (.mk (op U))).2
      inferInstance)

section Retraction

variable {x : ofPresheaf.{w'} P ⟶ H} {q : H ⟶ ofPresheaf.{w'} P}
  (e : x ≫ q ≅ 𝟙 (ofPresheaf.{w'} P))

include e in
/-- **The groupoid of isomorphisms of a section is a group over `P`**: if `x : P ⟶ H` has a
retraction `q : H ⟶ P`, then values of `x` at different sections of `P` are not isomorphic, so the
source and the target of the groupoid of isomorphisms of `x` agree. -/
theorem s_eq_t : (isom x).s = (isom x).t := by
  ext U (r : IsomArrow x U)
  let i := (Cat.Hom.toNatIso (StrongTrans.isoApp e (.mk U)))
  exact ofPresheaf.eq_of_hom (X := U) (i.inv.app ((ofPresheaf.objEquiv U).symm r.source) ≫
    (q.app (.mk U)).toFunctor.map r.hom ≫ i.hom.app ((ofPresheaf.objEquiv U).symm r.target))

variable {U V : Cᵒᵖ} (p : P.obj U)

/-- The arrows of the groupoid of isomorphisms of a section `x` with source `p` are the
automorphisms of `x p`. Composition of arrows is multiplication of automorphisms in the opposite
order (`arrowEquivAut_symm_mul`), and restriction of arrows is restriction of automorphisms
(`R_map_arrowEquivAut_symm`). -/
def arrowEquivAut :
    {r : IsomArrow x U // r.source = p} ≃ Aut (objApp x (a := .mk U) p) :=
  (Equiv.ofBijective (fun g ↦ ⟨⟨p, p, (Aut.asIso g).hom⟩, rfl⟩)
    ⟨fun g g' h ↦ Aut.ext (Iso.ext (by simpa using congrArg Subtype.val h)), fun ⟨r, hr⟩ ↦ by
      obtain ⟨a, b, φ⟩ := r
      obtain rfl : a = p := hr
      have hab : (isom x).s.app U (IsomArrow.mk a b φ) = (isom x).t.app U (IsomArrow.mk a b φ) := by
        rw [s_eq_t e]
      obtain rfl : a = b := hab
      exact ⟨.of (IsomArrow.mk a a φ).iso, rfl⟩⟩).symm

/-- The arrow corresponding to an automorphism of `x p` is the automorphism. -/
@[simp]
lemma arrowEquivAut_symm_apply_coe (g : Aut (objApp x (a := .mk U) p)) :
    ((arrowEquivAut e p).symm g : IsomArrow x U) = ⟨p, p, (Aut.asIso g).hom⟩ :=
  (rfl)

/-- The automorphism of `x p` corresponding to an arrow with source `p` is the morphism of the
arrow, through the identifications of its source and target with `p`. -/
lemma arrowEquivAut_apply_asIso_hom (r : {r : IsomArrow x U // r.source = p})
    (ht : r.val.target = p) : (arrowEquivAut e p r).asIso.hom =
      objAppMap x (a := .mk U) r.property.symm ≫ r.val.hom ≫ objAppMap x (a := .mk U) ht := by
  obtain ⟨g, rfl⟩ := (arrowEquivAut e p).symm.surjective r
  rw [Equiv.apply_symm_apply]
  exact (objAppMap_rfl_comp_comp_objAppMap_rfl x (a := .mk U) g.asIso.hom).symm

/-- The identity arrow of `p` corresponds to the unit of the group of automorphisms of `x p`. -/
lemma arrowEquivAut_symm_one :
    ((arrowEquivAut e p).symm 1 : IsomArrow x U) = (isom x).e.app U p :=
  (rfl)

/-- The composite of the arrows corresponding to `g` and `g'` corresponds to `g' * g`, since the
multiplication of automorphisms is `g' * g = g ≫ g'`. -/
lemma arrowEquivAut_symm_mul (g g' : Aut (objApp x (a := .mk U) p))
    (h : (isom x).t.app U ((arrowEquivAut e p).symm g).val =
      (isom x).s.app U ((arrowEquivAut e p).symm g').val) :
    ((arrowEquivAut e p).symm (g' * g) : IsomArrow x U) =
      (isom x).c (U := U) ((arrowEquivAut e p).symm g).val ((arrowEquivAut e p).symm g').val h :=
  congrArg (IsomArrow.mk (h := x) p p)
    (congrArg (g.asIso.hom ≫ ·) (objAppMap_rfl_assoc x (a := .mk U) _ g'.asIso.hom)).symm

/-- The restriction along `f` of the arrow corresponding to `g` corresponds to the restriction of
`g`, read through the comparison `objAppIso` of `x` with restriction. -/
lemma R_map_arrowEquivAut_symm (f : U ⟶ V) (g : Aut (objApp x (a := .mk U) p)) :
    (isom x).R.map f ((arrowEquivAut e p).symm g).val =
      ((arrowEquivAut e (P.map f p)).symm
        (Aut.autMulEquivOfIso (objAppIso x (a := .mk U) (b := .mk V) f.toLoc p).symm
          ((H.map f.toLoc).toFunctor.mapAut _ g)) : IsomArrow x V) :=
  (rfl)

end Retraction

end isom

end TauCeti.CategoryTheory.GroupoidObject
