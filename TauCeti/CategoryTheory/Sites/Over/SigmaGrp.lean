/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Sites.Over.SigmaRestrict

import Mathlib.Algebra.Group.MinimalAxioms
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# The group object of a presheaf of groups on a slice category

Let `P` be a presheaf of groups on `Over S`. The total presheaf
`T ↦ Σ (h : T ⟶ S), P (T, h)` of `P` (`CategoryTheory.Over.sigmaPresheaf`) lies over the presheaf
`h_S` represented by `S`, and its fibre over `h : T ⟶ S` is the group `P (T, h)`. So it is a group
object of `Over h_S`, for the cartesian monoidal structure given by fibre products over `h_S`. This
file constructs that group object and shows that `P` can be recovered from it: the functor from
presheaves of groups on `Over S` to group objects over `h_S` is fully faithful, and the group of
points of the group object with values in `Y : Over S` is `P Y`.

## Main declarations

* `CategoryTheory.Over.sigmaOver P`: the total presheaf of a presheaf of sets `P` on `Over S`, as an
  object over `h_S`.
* `CategoryTheory.Over.grpObjSigmaOver P`: the group law on `sigmaOver (P ⋙ forget GrpCat)` for a
  presheaf of groups `P`. On sections it is computed in the fibres
  (`sigmaOver_left_app_mul_of_eq`, `sigmaOver_left_app_one`, `sigmaOver_left_app_inv_of_eq`).
* `CategoryTheory.Over.sigmaGrp`: the functor `P ↦ sigmaOver P` from presheaves of groups on
  `Over S` to group objects over `h_S`, with `fullyFaithfulSigmaGrp`.
* `CategoryTheory.Over.sigmaPointsMulEquiv P Y`: the group of points of `sigmaOver P` with values in
  `Y : Over S` is `P Y`, naturally in `Y` and `P`.
* `CategoryTheory.Over.sigmaGrpRestrictIso P q`: for `q : S' ⟶ S`, the group object of the
  restriction of `P` to `Over S'` is the base change of that of `P`.
-/

public noncomputable section

universe v u

namespace CategoryTheory.Over

open Limits Opposite MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Obj

variable {C : Type u} [Category.{v} C] {S S' : C}

attribute [local instance] Over.cartesianMonoidalCategory

/-- The total presheaf `T ↦ Σ (h : T ⟶ S), P (T, h)` of a presheaf `P` on `Over S`, as an object
over the presheaf represented by `S`. -/
abbrev sigmaOver (P : (Over S)ᵒᵖ ⥤ Type v) : Over (yoneda.obj S) :=
  Over.mk (sigmaPresheafFst P)

/-- A morphism over `h_S` to a total presheaf takes a section to a pair whose first component is the
image of the section in `h_S`. -/
lemma sigmaOver_left_app_fst {Q : (Over S)ᵒᵖ ⥤ Type v} {A : Over (yoneda.obj S)}
    (a : A ⟶ sigmaOver Q)
    (T : Cᵒᵖ) (t : A.left.obj T) : (a.left.app T t).1 = A.hom.app T t :=
  congr($(Over.w a).app T t)

section GrpObj

variable (P : (Over S)ᵒᵖ ⥤ GrpCat.{v}) {T T' : Cᵒᵖ}

/-- The sections over `T` of the total presheaf of `P`. -/
private abbrev Sec (T : Cᵒᵖ) : Type v := (sigmaPresheaf (P ⋙ CategoryTheory.forget GrpCat)).obj T

variable {P}

/-- The product of two sections with the same image in `h_S`, in the fibre over that image. -/
private def secMul : (x y : Sec P T) → x.1 = y.1 → Sec P T
  | ⟨h, s⟩, ⟨_, t⟩, rfl => ⟨h, (show P.obj (op (mk h)) from s) * (show P.obj (op (mk h)) from t)⟩

/-- The neutral element of the fibre over `h`. -/
private def secOne (h : T.unop ⟶ S) : Sec P T :=
  ⟨h, (1 : P.obj (op (mk h)))⟩

/-- The inverse of a section, in the fibre over its image in `h_S`. -/
private def secInv (x : Sec P T) : Sec P T :=
  ⟨x.1, (show P.obj (op (mk x.1)) from x.2)⁻¹⟩

/-- Restriction of sections of the total presheaf. -/
private abbrev res (g : T ⟶ T') (x : Sec P T) : Sec P T' :=
  (sigmaPresheaf (P ⋙ CategoryTheory.forget GrpCat)).map g x

private lemma secMul_fst (x y : Sec P T) (h : x.1 = y.1) : (secMul x y h).1 = x.1 := by
  rcases x with ⟨k, s⟩
  rcases y with ⟨k', t⟩
  cases (show k = k' from h)
  rfl

private lemma res_secMul (x y : Sec P T) (h : x.1 = y.1) (g : T ⟶ T') :
    res g (secMul x y h) = secMul (res g x) (res g y) (congrArg (g.unop ≫ ·) h) := by
  rcases x with ⟨k, s⟩
  rcases y with ⟨k', t⟩
  cases (show k = k' from h)
  exact congrArg (Sigma.mk _) (map_mul (P.map _).hom _ _)

private lemma res_secOne (h : T.unop ⟶ S) (g : T ⟶ T') :
    res (P := P) g (secOne h) = secOne (g.unop ≫ h) :=
  congrArg (Sigma.mk _) (map_one (P.map _).hom)

private lemma res_secInv (x : Sec P T) (g : T ⟶ T') : res g (secInv x) = secInv (res g x) :=
  congrArg (Sigma.mk _) (map_inv (P.map _).hom _)

private lemma secMul_assoc (x y z : Sec P T) (h : x.1 = y.1) (h' : y.1 = z.1) :
    secMul (secMul x y h) z ((secMul_fst x y h).trans (h.trans h')) =
      secMul x (secMul y z h') (h.trans (secMul_fst y z h').symm) := by
  rcases x with ⟨k, s⟩
  rcases y with ⟨k', t⟩
  rcases z with ⟨k'', r⟩
  cases (show k = k' from h)
  cases (show k = k'' from h')
  exact congrArg (Sigma.mk _) (_root_.mul_assoc _ _ _)

private lemma secOne_secMul (x : Sec P T) (k : T.unop ⟶ S) (h : k = x.1) :
    secMul (secOne k) x h = x := by
  rcases x with ⟨k', s⟩
  cases (show k = k' from h)
  exact congrArg (Sigma.mk _) (_root_.one_mul _)

private lemma secInv_secMul (x : Sec P T) : secMul (secInv x) x rfl = secOne x.1 :=
  congrArg (Sigma.mk _) (_root_.inv_mul_cancel _)

variable (P) {A : Over (yoneda.obj S)}

/-- Morphisms over `h_S` to the total presheaf are equal when they agree on sections. -/
private lemma hom_ext_apply {a b : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)}
    (h : ∀ T t, a.left.app T t = b.left.app T t) : a = b := by
  ext T t
  exact h T t

/-- The morphism over `h_S` to the total presheaf given by compatible sections. -/
private abbrev homOfSec (f : ∀ T, A.left.obj T → Sec P T) (h : ∀ T t, (f T t).1 = A.hom.app T t)
    (hf : ∀ {T T'} (g : T ⟶ T') t, f T' (A.left.map g t) = res g (f T t)) :
    A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat) :=
  Over.homMk { app T := ↾(f T), naturality _ _ g := by ext t; exact hf g t }
    (by ext T t; exact h T t)

/-- The product of two morphisms over `h_S` to the total presheaf of `P`, taken in the fibres. -/
private def homMul (a b : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :
    A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat) :=
  homOfSec P (fun T t ↦ secMul (a.left.app T t) (b.left.app T t)
      ((sigmaOver_left_app_fst a T t).trans (sigmaOver_left_app_fst b T t).symm))
    (fun T t ↦ (secMul_fst _ _ _).trans (sigmaOver_left_app_fst a T t))
    fun g t ↦ by
      rw [res_secMul]
      congr 1
      exacts [NatTrans.naturality_apply a.left g t, NatTrans.naturality_apply b.left g t]

/-- The morphism over `h_S` to the total presheaf of `P` given by the neutral elements of the
fibres. -/
private def homOne (A : Over (yoneda.obj S)) :
    A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat) :=
  homOfSec P (fun T t ↦ secOne (A.hom.app T t)) (fun _ _ ↦ rfl) fun g t ↦ by
    rw [res_secOne, NatTrans.naturality_apply A.hom g t]
    rfl

/-- The inverse of a morphism over `h_S` to the total presheaf of `P`, taken in the fibres. -/
private def homInv (a : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :
    A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat) :=
  homOfSec P (fun T t ↦ secInv (a.left.app T t)) (fun T t ↦ sigmaOver_left_app_fst a T t)
    fun g t ↦ (congrArg secInv (NatTrans.naturality_apply a.left g t)).trans (res_secInv _ g).symm

private lemma homInv_homMul (a : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :
    homMul P (homInv P a) a = homOne P A :=
  hom_ext_apply P fun T t ↦
    show secMul (secInv (a.left.app T t)) (a.left.app T t) rfl = secOne (A.hom.app T t) from
      (secInv_secMul _).trans (congrArg secOne (sigmaOver_left_app_fst a T t))

private lemma homOne_homMul (a : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :
    homMul P (homOne P A) a = a :=
  hom_ext_apply P fun T t ↦ secOne_secMul (a.left.app T t) _ (sigmaOver_left_app_fst a T t).symm

/-- The group of morphisms over `h_S` to the total presheaf of `P`, with the operations of the
fibres. It is only used to construct `grpObjSigmaOver`, whose group of points it is. -/
@[instance_reducible]
private def homGroup (A : Over (yoneda.obj S)) :
    Group (A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :=
  letI : Mul (A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) := ⟨homMul P⟩
  letI : One (A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) := ⟨homOne P A⟩
  letI : Inv (A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) := ⟨homInv P⟩
  Group.ofLeftAxioms (fun _ _ _ ↦ hom_ext_apply P fun _ _ ↦ secMul_assoc _ _ _ _ _)
    (homOne_homMul P) (homInv_homMul P)

/-- The presheaf of groups on `Over h_S` represented by the total presheaf of `P`. -/
private def homGrp : (Over (yoneda.obj S))ᵒᵖ ⥤ GrpCat.{max u v} where
  obj A := @GrpCat.of _ (homGroup P A.unop)
  map {A B} f :=
    letI := homGroup P A.unop
    letI := homGroup P B.unop
    GrpCat.ofHom
      { toFun a := f.unop ≫ a
        map_one' := hom_ext_apply P fun T t ↦
          congrArg secOne (congr($(Over.w f.unop).app T t) :)
        map_mul' _ _ := rfl }

private def homGrpRepresentableBy : (homGrp P ⋙ CategoryTheory.forget GrpCat).RepresentableBy
    (sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) where
  homEquiv := Equiv.refl _
  homEquiv_comp _ _ := rfl

/-- **The group object of a presheaf of groups.** For a presheaf of groups `P` on `Over S`, the
total presheaf `T ↦ Σ (h : T ⟶ S), P (T, h)` is a group object over `h_S`: the product of two
sections `(h, s)` and `(h, s')` over the same `h` is `(h, s * s')`
(`sigmaOver_left_app_mul_of_eq`). -/
@[no_expose]
instance grpObjSigmaOver : GrpObj (sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :=
  .ofRepresentableBy _ (homGrp P) (homGrpRepresentableBy P)

variable {P} (a b : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) (T : Cᵒᵖ) (t : A.left.obj T)

private lemma mul_eq_homMul : a * b = homMul P a b :=
  (homGrpRepresentableBy P).homEquiv'_mul (F := homGrp P ⋙ forget₂ GrpCat MonCat) a b

/-- Two points of the group object of `P` send a section `t` to sections of the same fibre. -/
private lemma exists_sigmaOver_left_app_eq : ∃ (h : T.unop ⟶ S) (s s' : P.obj (op (mk h))),
    a.left.app T t = ⟨h, s⟩ ∧ b.left.app T t = ⟨h, s'⟩ := by
  obtain ⟨h, s, hs⟩ : ∃ h, ∃ s : P.obj (op (mk h)), a.left.app T t = ⟨h, s⟩ := ⟨_, _, rfl⟩
  obtain rfl : h = (b.left.app T t).1 := (congrArg Sigma.fst hs).symm.trans
    ((sigmaOver_left_app_fst a T t).trans (sigmaOver_left_app_fst b T t).symm)
  exact ⟨_, s, _, hs, rfl⟩

/-- The product of two points of the group object of `P` is computed in the fibres: on a section
`t` which they send to `(h, s)` and `(h, s')`, it is `(h, s * s')`. -/
lemma sigmaOver_left_app_mul_of_eq {h : T.unop ⟶ S} {s s' : P.obj (op (mk h))}
    (ha : a.left.app T t = ⟨h, s⟩) (hb : b.left.app T t = ⟨h, s'⟩) :
    (a * b).left.app T t = ⟨h, s * s'⟩ := by
  have aux (x y : Sec P T) (hx : x = ⟨h, s⟩) (hy : y = ⟨h, s'⟩) (hxy : x.1 = y.1) :
      secMul x y hxy = ⟨h, s * s'⟩ := by
    subst hx hy
    rfl
  exact congr($(mul_eq_homMul a b).left.app T t).trans (aux _ _ ha hb _)

/-- The unit point of the group object of `P` sends a section to the neutral element of the fibre
over its image in `h_S`. -/
lemma sigmaOver_left_app_one : (1 : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)).left.app T t =
    ⟨A.hom.app T t, (1 : P.obj (op (mk (A.hom.app T t))))⟩ := by
  have h : homOne P A = 1 := mul_eq_left.1 ((mul_eq_homMul _ _).trans (homOne_homMul P _))
  exact congr($(h.symm).left.app T t)

/-- The inverse of a point of the group object of `P` is computed in the fibres. -/
lemma sigmaOver_left_app_inv_of_eq {h : T.unop ⟶ S} {s : P.obj (op (mk h))}
    (ha : a.left.app T t = ⟨h, s⟩) : a⁻¹.left.app T t = ⟨h, s⁻¹⟩ := by
  have h' : homInv P a = a⁻¹ := eq_inv_of_mul_eq_one_left ((mul_eq_homMul _ _).trans
    ((homInv_homMul P a).trans (hom_ext_apply P fun T t ↦ (sigmaOver_left_app_one T t).symm)))
  exact congr($(h'.symm).left.app T t).trans (congrArg secInv ha)

end GrpObj

section Functor

/-- The morphism over `h_S` of total presheaves induced by a morphism of presheaves of sets. -/
abbrev sigmaOverMap {P Q : (Over S)ᵒᵖ ⥤ Type v} (φ : P ⟶ Q) : sigmaOver P ⟶ sigmaOver Q :=
  Over.homMk (sigmaPresheafMap φ) (sigmaPresheafMap_comp_sigmaPresheafFst φ)

variable {P Q R : (Over S)ᵒᵖ ⥤ GrpCat.{v}}

/-- The morphism of total presheaves induced by a homomorphism of presheaves of groups is a
homomorphism of group objects over `h_S`. -/
instance isMonHom_sigmaOverMap (φ : P ⟶ Q) :
    IsMonHom (sigmaOverMap (Functor.whiskerRight φ (CategoryTheory.forget GrpCat))) := by
  have h {A : Over (yoneda.obj S)} (a b : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :
      (a * b) ≫ sigmaOverMap (Functor.whiskerRight φ (CategoryTheory.forget GrpCat)) =
        (a ≫ sigmaOverMap (Functor.whiskerRight φ (CategoryTheory.forget GrpCat))) *
          (b ≫ sigmaOverMap (Functor.whiskerRight φ (CategoryTheory.forget GrpCat))) := by
    refine hom_ext_apply Q fun T t ↦ ?_
    obtain ⟨h, s, s', hs, hs'⟩ := exists_sigmaOver_left_app_eq a b T t
    have hφ {x : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)} {r : P.obj (op (mk h))}
        (hx : x.left.app T t = ⟨h, r⟩) :
        (x ≫ sigmaOverMap (Functor.whiskerRight φ (CategoryTheory.forget GrpCat))).left.app T t =
          ⟨h, φ.app _ r⟩ :=
      (congrArg _ hx).trans (sigmaPresheafMap_app_apply _ T _)
    rw [hφ (sigmaOver_left_app_mul_of_eq a b T t hs hs'),
      sigmaOver_left_app_mul_of_eq _ _ T t (hφ hs) (hφ hs'), map_mul]
  exact (isMonHom_iff_mul_hom _).2 (by
    simpa [Hom.mul_def, lift_fst_snd, lift_fst_comp_snd_comp] using h (fst _ _) (snd _ _))

/-- **Presheaves of groups on a slice as group objects.** The functor sending a presheaf of groups
`P` on `Over S` to its total presheaf `T ↦ Σ (h : T ⟶ S), P (T, h)`, a group object over `h_S`. -/
@[expose]
def sigmaGrp (S : C) : ((Over S)ᵒᵖ ⥤ GrpCat.{v}) ⥤ Grp (Over (yoneda.obj S)) where
  obj P := ⟨sigmaOver (P ⋙ CategoryTheory.forget GrpCat)⟩
  map φ := Grp.homMk (sigmaOverMap (Functor.whiskerRight φ (CategoryTheory.forget GrpCat)))
  map_id P := by
    have h : sigmaOverMap (Functor.whiskerRight (𝟙 P) (CategoryTheory.forget GrpCat)) = 𝟙 _ :=
      Over.OverMorphism.ext (sigmaPresheafMap_id (P := P ⋙ CategoryTheory.forget GrpCat))
    apply Grp.hom_ext
    exact h
  map_comp φ ψ := by
    have h : sigmaOverMap (Functor.whiskerRight (φ ≫ ψ) (CategoryTheory.forget GrpCat)) =
        sigmaOverMap (Functor.whiskerRight φ (CategoryTheory.forget GrpCat)) ≫
          sigmaOverMap (Functor.whiskerRight ψ (CategoryTheory.forget GrpCat)) :=
      Over.OverMorphism.ext (sigmaPresheafMap_comp
        (Functor.whiskerRight φ (CategoryTheory.forget GrpCat))
        (Functor.whiskerRight ψ (CategoryTheory.forget GrpCat)))
    apply Grp.hom_ext
    exact h

/-- The object underlying `(sigmaGrp S).obj P` is the total presheaf of `P`. -/
@[simp]
lemma sigmaGrp_obj_X (P : (Over S)ᵒᵖ ⥤ GrpCat.{v}) :
    ((sigmaGrp S).obj P).X = sigmaOver (P ⋙ CategoryTheory.forget GrpCat) :=
  rfl

/-- The morphism underlying `(sigmaGrp S).map φ` applies `φ` in the fibres. -/
@[simp]
lemma sigmaGrp_map_hom_hom (φ : P ⟶ Q) : ((sigmaGrp S).map φ).hom.hom =
    sigmaOverMap (Functor.whiskerRight φ (CategoryTheory.forget GrpCat)) :=
  rfl

end Functor

section Points

variable (P : (Over S)ᵒᵖ ⥤ GrpCat.{v}) (Y : Over S)

/-- The point of the group object of `P` with values in `Y : Over S` given by an element of
`P Y`. -/
private def sigmaPoint (s : P.obj (op Y)) :
    (Over.post yoneda).obj Y ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat) :=
  let x : Sec P (op Y.left) := ⟨Y.hom, s⟩
  Over.homMk (yonedaEquiv.symm x) (yonedaEquiv.injective ((yonedaEquiv_comp _ _).trans
    ((congrArg ((sigmaPresheafFst (P ⋙ CategoryTheory.forget GrpCat)).app (op Y.left))
      (yonedaEquiv.apply_symm_apply x)).trans (Category.id_comp Y.hom).symm)))

private lemma sigmaPoint_left_app_id (s : P.obj (op Y)) :
    (sigmaPoint P Y s).left.app (op Y.left) (𝟙 Y.left) = ⟨Y.hom, s⟩ :=
  let x : Sec P (op Y.left) := ⟨Y.hom, s⟩
  yonedaEquiv.apply_symm_apply x

private lemma hom_ext_id {P : (Over S)ᵒᵖ ⥤ Type v} {Y : Over S}
    {g g' : (Over.post yoneda).obj Y ⟶ sigmaOver P}
    (h : g.left.app (op Y.left) (𝟙 Y.left) = g'.left.app (op Y.left) (𝟙 Y.left)) : g = g' :=
  Over.OverMorphism.ext (yonedaEquiv.injective h)

private lemma bijective_sigmaPoint : Function.Bijective (sigmaPoint P Y) := by
  refine ⟨fun s s' h ↦ ?_, fun g ↦ ?_⟩
  · have := (sigmaPoint_left_app_id P Y s).symm.trans
      (congr($(h).left.app (op Y.left) (𝟙 Y.left)).trans (sigmaPoint_left_app_id P Y s'))
    exact sigma_mk_injective (β := fun k : Y.left ⟶ S ↦ P.obj (op (mk k))) this
  · obtain ⟨h, s, hs⟩ : ∃ h, ∃ s : P.obj (op (mk h)),
      g.left.app (op Y.left) (𝟙 Y.left) = ⟨h, s⟩ := ⟨_, _, rfl⟩
    obtain rfl : Y.hom = h := (Category.id_comp _).symm.trans
      ((sigmaOver_left_app_fst g _ _).symm.trans (congrArg Sigma.fst hs))
    exact ⟨s, hom_ext_id ((sigmaPoint_left_app_id P Y s).trans hs.symm)⟩

/-- **The points of the group object of `P`.** The group of points of the group object of `P` with
values in `Y : Over S` is `P Y`. -/
def sigmaPointsMulEquiv :
    ((Over.post yoneda).obj Y ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) ≃* P.obj (op Y) :=
  (MulEquiv.ofBijective
    (MulHom.mk (sigmaPoint P Y) fun s s' ↦ hom_ext_id ((sigmaPoint_left_app_id P Y _).trans
      (sigmaOver_left_app_mul_of_eq _ _ _ _ (sigmaPoint_left_app_id P Y s)
        (sigmaPoint_left_app_id P Y s')).symm))
    (bijective_sigmaPoint P Y)).symm

variable {P Y}

/-- The element of `P Y` attached to a point `g` with values in `Y` is the second component of the
universal section of `g`. -/
lemma sigmaOver_left_app_id
    (g : (Over.post yoneda).obj Y ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :
    g.left.app (op Y.left) (𝟙 Y.left) = ⟨Y.hom, sigmaPointsMulEquiv P Y g⟩ := by
  obtain ⟨s, rfl⟩ := (sigmaPointsMulEquiv P Y).symm.surjective g
  rw [MulEquiv.apply_symm_apply]
  exact sigmaPoint_left_app_id P Y s

/-- A point `g` with values in `Y` corresponds to `s` when it sends the universal section to
`(Y.hom, s)`. -/
lemma sigmaPointsMulEquiv_eq_of_left_app_id
    {g : (Over.post yoneda).obj Y ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)}
    {s : P.obj (op Y)} (h : g.left.app (op Y.left) (𝟙 Y.left) = ⟨Y.hom, s⟩) :
    sigmaPointsMulEquiv P Y g = s :=
  sigma_mk_injective (β := fun k : Y.left ⟶ S ↦ P.obj (op (mk k)))
    ((sigmaOver_left_app_id g).symm.trans h)

/-- The points of the group object of `P` are natural in the test object: restriction of points
along `f : Y' ⟶ Y` is restriction of elements of `P`. -/
lemma sigmaPointsMulEquiv_comp {Y' : Over S} (f : Y' ⟶ Y)
    (g : (Over.post yoneda).obj Y ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :
    sigmaPointsMulEquiv P Y' ((Over.post yoneda).map f ≫ g) =
      P.map f.op (sigmaPointsMulEquiv P Y g) := by
  apply sigmaPointsMulEquiv_eq_of_left_app_id
  -- The value of `g` at `𝟙 ≫ f.left = f.left ≫ 𝟙` is the restriction of its value at `𝟙`.
  have h : f.left.op.unop ≫ 𝟙 Y.left = 𝟙 Y'.left ≫ f.left := by simp
  refine (congrArg (g.left.app (op Y'.left)) h.symm).trans
    ((NatTrans.naturality_apply g.left f.left.op (𝟙 Y.left)).trans ?_)
  rw [sigmaOver_left_app_id]
  exact sigmaPresheaf_map_left_mk f _

/-- The point given by the restriction of `s ∈ P Y` along `f : Y' ⟶ Y` is the restriction of the
point given by `s`. -/
lemma sigmaPointsMulEquiv_symm_map {Y' : Over S} (f : Y' ⟶ Y) (s : P.obj (op Y)) :
    (sigmaPointsMulEquiv P Y').symm (P.map f.op s) =
      (Over.post yoneda).map f ≫ (sigmaPointsMulEquiv P Y).symm s := by
  rw [MulEquiv.symm_apply_eq, sigmaPointsMulEquiv_comp, MulEquiv.apply_symm_apply]

/-- The points of the group object of `P` are natural in `P`. -/
lemma sigmaPointsMulEquiv_comp_map {Q : (Over S)ᵒᵖ ⥤ GrpCat.{v}} (φ : P ⟶ Q)
    (g : (Over.post yoneda).obj Y ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :
    sigmaPointsMulEquiv Q Y (g ≫ ((sigmaGrp S).map φ).hom.hom) =
      φ.app (op Y) (sigmaPointsMulEquiv P Y g) :=
  sigmaPointsMulEquiv_eq_of_left_app_id
    ((congrArg _ (sigmaOver_left_app_id g)).trans (sigmaPresheafMap_app_apply _ _ _))

/-- The points of the group object of `P` given by `s ∈ P (T, h)` are the sections `(h, s)` of the
total presheaf: a morphism `ψ` over `h_S` from the total presheaf sends `(h, s)` to the value of the
point `s ≫ ψ` on the universal section. -/
private lemma sigmaOver_left_app_mk {Q : (Over S)ᵒᵖ ⥤ GrpCat.{v}}
    (ψ : sigmaOver (P ⋙ CategoryTheory.forget GrpCat) ⟶
      sigmaOver (Q ⋙ CategoryTheory.forget GrpCat)) (s : P.obj (op Y)) :
    ψ.left.app (op Y.left) ⟨Y.hom, s⟩ =
      ⟨Y.hom, sigmaPointsMulEquiv Q Y ((sigmaPointsMulEquiv P Y).symm s ≫ ψ)⟩ := by
  rw [← sigmaOver_left_app_id, Over.comp_left, NatTrans.comp_app, ConcreteCategory.comp_apply,
    sigmaOver_left_app_id, MulEquiv.apply_symm_apply]

/-- **The group object determines the presheaf of groups.** The functor `sigmaGrp S` from presheaves
of groups on `Over S` to group objects over `h_S` is fully faithful: a homomorphism of group objects
is given by its maps on the groups of points with values in the objects of `Over S`. -/
def fullyFaithfulSigmaGrp (S : C) : (sigmaGrp S).FullyFaithful where
  preimage {P Q} ψ :=
    { app Y := GrpCat.ofHom (((sigmaPointsMulEquiv Q Y.unop).toMonoidHom.comp
          (IsMonHom.monoidHom ψ.hom.hom _)).comp (sigmaPointsMulEquiv P Y.unop).symm.toMonoidHom)
      naturality Y Y' f := by
        ext s
        exact (congrArg (fun g ↦ sigmaPointsMulEquiv Q Y'.unop (g ≫ ψ.hom.hom))
          (sigmaPointsMulEquiv_symm_map f.unop s)).trans
            ((congrArg _ (Category.assoc _ _ _)).trans (sigmaPointsMulEquiv_comp f.unop _)) }
  map_preimage {P Q} ψ := by
    apply Grp.hom_ext
    apply Over.OverMorphism.ext
    ext T ⟨h, s⟩
    exact ((sigmaPresheafMap_app_apply _ _ _).trans
      (sigmaOver_left_app_mk (Y := mk h) ψ.hom.hom s).symm)
  preimage_map {P Q} φ := by
    ext Y s
    exact (sigmaPointsMulEquiv_comp_map φ _).trans
      (congrArg (φ.app Y) ((sigmaPointsMulEquiv P Y.unop).apply_symm_apply s))

instance full_sigmaGrp (S : C) : (sigmaGrp S).Full := (fullyFaithfulSigmaGrp S).full

instance faithful_sigmaGrp (S : C) : (sigmaGrp S).Faithful := (fullyFaithfulSigmaGrp S).faithful

end Points

section Restrict

variable (P : (Over S)ᵒᵖ ⥤ GrpCat.{v}) (q : S' ⟶ S)

/-- The total presheaf of the restriction of `P` along `q : S' ⟶ S` is the base change of the total
presheaf of `P`, as objects over `h_{S'}`. -/
def sigmaOverRestrictIso (P : (Over S)ᵒᵖ ⥤ Type v) (q : S' ⟶ S) :
    sigmaOver ((Over.map q).op ⋙ P) ≅ (Over.pullback (yoneda.map q)).obj (sigmaOver P) :=
  Over.isoMk (isPullback_sigmaPresheafRestrict q P).isoPullback (by simp)

/-- After projection to the total presheaf of `P`, the isomorphism `sigmaOverRestrictIso` is the
morphism `(h, s) ↦ (h ≫ q, s)`. -/
@[reassoc (attr := simp)]
lemma sigmaOverRestrictIso_hom_left_fst (P : (Over S)ᵒᵖ ⥤ Type v) (q : S' ⟶ S) :
    (sigmaOverRestrictIso P q).hom.left ≫ pullback.fst (sigmaPresheafFst P) (yoneda.map q) =
      sigmaPresheafRestrict q P :=
  (isPullback_sigmaPresheafRestrict q P).isoPullback_hom_fst

/-- **Base change of the group object of a presheaf of groups**, on underlying objects: for
`q : S' ⟶ S`, the total presheaf of the restriction to `Over S'` of a presheaf of groups `P` is the
base change along `q` of the total presheaf of `P`. It is `sigmaOverRestrictIso` for the presheaf of
sets underlying `P`; here the source has the group law of the restriction of `P`. -/
@[expose]
def sigmaGrpRestrictIsoX : sigmaOver (((Over.map q).op ⋙ P) ⋙ CategoryTheory.forget GrpCat) ≅
    (Over.pullback (yoneda.map q)).obj (sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :=
  sigmaOverRestrictIso (P ⋙ CategoryTheory.forget GrpCat) q

/-- The identification of the total presheaf of the restriction of `P` along `q` with a base change
is a homomorphism of group objects over `h_{S'}`. -/
instance isMonHom_sigmaGrpRestrictIsoX_hom : IsMonHom (sigmaGrpRestrictIsoX P q).hom := by
  let e := (sigmaGrpRestrictIsoX P q).hom
  have h {A : Over (yoneda.obj S')}
      (a b : A ⟶ sigmaOver (((Over.map q).op ⋙ P) ⋙ CategoryTheory.forget GrpCat)) :
      (a * b) ≫ e = (a ≫ e) * (b ≫ e) := by
    -- Compare the transposes, which are points of the group object of `P`.
    apply ((Over.mapPullbackAdj (yoneda.map q)).homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_symm_mul]
    refine hom_ext_apply P fun T t ↦ ?_
    obtain ⟨h, s, s', hs, hs'⟩ := exists_sigmaOver_left_app_eq a b T t
    have he {x : A ⟶ sigmaOver (((Over.map q).op ⋙ P) ⋙ CategoryTheory.forget GrpCat)}
        {r : P.obj (op (mk (h ≫ q)))} (hx : x.left.app T t = ⟨h, r⟩) :
        (((Over.mapPullbackAdj (yoneda.map q)).homEquiv _ _).symm (x ≫ e)).left.app T t =
          ⟨h ≫ q, r⟩ := by
      have h₁ : (((Over.mapPullbackAdj (yoneda.map q)).homEquiv _ _).symm (x ≫ e)).left =
          x.left ≫ sigmaPresheafRestrict q (P ⋙ CategoryTheory.forget GrpCat) := by
        rw [mapPullbackAdj_homEquiv_symm_left, Over.comp_left, Category.assoc]
        exact congrArg (x.left ≫ ·) (sigmaOverRestrictIso_hom_left_fst _ q)
      rw [h₁]
      exact (congrArg _ hx).trans (sigmaPresheafRestrict_app_apply q _ T _)
    exact (he (sigmaOver_left_app_mul_of_eq a b T t hs hs')).trans
      (sigmaOver_left_app_mul_of_eq _ _ T t (he hs) (he hs')).symm
  exact (isMonHom_iff_mul_hom _).2 (by
    simpa [Hom.mul_def, lift_fst_snd, lift_fst_comp_snd_comp] using h (fst _ _) (snd _ _))

/-- **Base change of the group object of a presheaf of groups.** For `q : S' ⟶ S`, the group object
of the restriction of `P` to `Over S'` is the base change along `q` of the group object of `P`. -/
def sigmaGrpRestrictIso : (sigmaGrp S').obj ((Over.map q).op ⋙ P) ≅
    (Over.pullback (yoneda.map q)).mapGrp.obj ((sigmaGrp S).obj P) :=
  Grp.mkIso' (sigmaGrpRestrictIsoX P q)

/-- After projection to the total presheaf of `P`, the isomorphism `sigmaGrpRestrictIso` is the
morphism `(h, s) ↦ (h ≫ q, s)`. -/
@[reassoc (attr := simp)]
lemma sigmaGrpRestrictIso_hom_left_fst :
    (sigmaGrpRestrictIso P q).hom.hom.hom.left ≫
        pullback.fst (sigmaPresheafFst (P ⋙ CategoryTheory.forget GrpCat)) (yoneda.map q) =
      sigmaPresheafRestrict q (P ⋙ CategoryTheory.forget GrpCat) :=
  sigmaOverRestrictIso_hom_left_fst (P ⋙ CategoryTheory.forget GrpCat) q

/-- The base change isomorphism `sigmaGrpRestrictIso` is natural in the presheaf of groups. -/
@[reassoc]
lemma sigmaGrpRestrictIso_hom_naturality {P Q : (Over S)ᵒᵖ ⥤ GrpCat.{v}} (φ : P ⟶ Q) :
    (sigmaGrp S').map (Functor.whiskerLeft (Over.map q).op φ) ≫ (sigmaGrpRestrictIso Q q).hom =
      (sigmaGrpRestrictIso P q).hom ≫
        (Over.pullback (yoneda.map q)).mapGrp.map ((sigmaGrp S).map φ) := by
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  refine pullback.hom_ext ?_ ((Over.w ((sigmaGrp S').map (Functor.whiskerLeft (Over.map q).op φ) ≫
    (sigmaGrpRestrictIso Q q).hom).hom.hom).trans (Over.w ((sigmaGrpRestrictIso P q).hom ≫
      (Over.pullback (yoneda.map q)).mapGrp.map ((sigmaGrp S).map φ)).hom.hom).symm)
  -- After projection to the total presheaf of `Q`, both sides send `(h, s)` to `(h ≫ q, φ s)`.
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (sigmaGrpRestrictIso_hom_left_fst Q q)).trans
    ((sigmaPresheafMap_whiskerLeft_comp_sigmaPresheafRestrict q
      (Functor.whiskerRight φ (CategoryTheory.forget GrpCat))).trans ?_))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  rw [← sigmaGrpRestrictIso_hom_left_fst P q]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (pullback.lift_fst _ _ _).symm

end Restrict

end CategoryTheory.Over
