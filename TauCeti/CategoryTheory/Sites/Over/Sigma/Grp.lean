/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Sites.Over.Sigma.Restrict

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

* `CategoryTheory.Over.grpObjSigmaOver P`: the group law on `sigmaOver (P ⋙ forget GrpCat)` for a
  presheaf of groups `P`. On sections it is computed in the fibres
  (`sigmaOver_mul_left_app_of_eq`, `sigmaOver_one_left_app`, `sigmaOver_inv_left_app_of_eq`).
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

/-! On explicit pairs over the same morphism to `S`, the operations `secMul`, `secOne` and `secInv`
are by definition those of the fibre on second components. The next lemmas reduce to that case. -/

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
  simp only [secMul, res, sigmaPresheaf_map]
  -- The restriction maps of `P ⋙ forget GrpCat` are the functions underlying those of `P`.
  exact congrArg (Sigma.mk _) (map_mul (P.map _).hom _ _)

private lemma res_secOne (h : T.unop ⟶ S) (g : T ⟶ T') :
    res (P := P) g (secOne h) = secOne (g.unop ≫ h) := by
  rw [res, secOne, sigmaPresheaf_map]
  -- The restriction maps of `P ⋙ forget GrpCat` are the functions underlying those of `P`.
  exact congrArg (Sigma.mk _) (map_one (P.map _).hom)

private lemma res_secInv (x : Sec P T) (g : T ⟶ T') : res g (secInv x) = secInv (res g x) := by
  rcases x with ⟨h, s⟩
  simp only [secInv, res, sigmaPresheaf_map]
  -- The restriction maps of `P ⋙ forget GrpCat` are the functions underlying those of `P`.
  exact congrArg (Sigma.mk _) (map_inv (P.map _).hom _)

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
    -- Restriction along `g` in the presheaf represented by `S` is precomposition with `g.unop`.
    rfl

/-- The inverse of a morphism over `h_S` to the total presheaf of `P`, taken in the fibres. -/
private def homInv (a : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :
    A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat) :=
  homOfSec P (fun T t ↦ secInv (a.left.app T t)) (fun T t ↦ sigmaOver_left_app_fst a T t)
    fun g t ↦ (congrArg secInv (NatTrans.naturality_apply a.left g t)).trans (res_secInv _ g).symm

/-! The operations on morphisms over `h_S` act on sections by the operations of the fibres. -/

private lemma homMul_left_app (a b : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) (T : Cᵒᵖ)
    (t : A.left.obj T) : (homMul P a b).left.app T t = secMul (a.left.app T t) (b.left.app T t)
      ((sigmaOver_left_app_fst a T t).trans (sigmaOver_left_app_fst b T t).symm) :=
  rfl

private lemma homOne_left_app (T : Cᵒᵖ) (t : A.left.obj T) :
    (homOne P A).left.app T t = secOne (A.hom.app T t) :=
  rfl

private lemma homInv_left_app (a : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) (T : Cᵒᵖ)
    (t : A.left.obj T) : (homInv P a).left.app T t = secInv (a.left.app T t) :=
  rfl

private lemma homInv_homMul (a : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :
    homMul P (homInv P a) a = homOne P A :=
  hom_ext_apply P fun T t ↦ by
    simp only [homMul_left_app, homInv_left_app, homOne_left_app]
    rw [secInv_secMul, sigmaOver_left_app_fst]

private lemma homOne_homMul (a : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :
    homMul P (homOne P A) a = a :=
  hom_ext_apply P fun T t ↦ by
    simp only [homMul_left_app, homOne_left_app]
    exact secOne_secMul _ _ (sigmaOver_left_app_fst a T t).symm

private lemma homMul_assoc (a b c : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :
    homMul P (homMul P a b) c = homMul P a (homMul P b c) :=
  hom_ext_apply P fun T t ↦ by
    simp only [homMul_left_app]
    exact secMul_assoc _ _ _ _ _

/-- The group of morphisms over `h_S` to the total presheaf of `P`, with the operations of the
fibres. It is only used to construct `grpObjSigmaOver`, whose group of points it is. -/
@[instance_reducible]
private def homGroup (A : Over (yoneda.obj S)) :
    Group (A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :=
  letI : Mul (A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) := ⟨homMul P⟩
  letI : One (A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) := ⟨homOne P A⟩
  letI : Inv (A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) := ⟨homInv P⟩
  Group.ofLeftAxioms (homMul_assoc P) (homOne_homMul P) (homInv_homMul P)

/-- The presheaf of groups on `Over h_S` represented by the total presheaf of `P`. -/
private def homGrp : (Over (yoneda.obj S))ᵒᵖ ⥤ GrpCat.{max u v} where
  obj A := @GrpCat.of _ (homGroup P A.unop)
  map {A B} f :=
    letI := homGroup P A.unop
    letI := homGroup P B.unop
    GrpCat.ofHom
      { toFun a := f.unop ≫ a
        map_one' := hom_ext_apply P fun T t ↦ by
          -- The neutral elements of the two groups of morphisms are `homOne` by definition.
          change (f.unop ≫ homOne P A.unop).left.app T t = (homOne P B.unop).left.app T t
          rw [Over.comp_left, NatTrans.comp_app, ConcreteCategory.comp_apply, homOne_left_app,
            homOne_left_app]
          exact congrArg secOne (congr($(Over.w f.unop).app T t) :)
        map_mul' a b := hom_ext_apply P fun T t ↦ by
          -- The multiplications of the two groups of morphisms are `homMul` by definition.
          change (f.unop ≫ homMul P a b).left.app T t =
            (homMul P (f.unop ≫ a) (f.unop ≫ b)).left.app T t
          simp only [homMul_left_app, Over.comp_left, NatTrans.comp_app,
            ConcreteCategory.comp_apply] }

private def homGrpRepresentableBy : (homGrp P ⋙ CategoryTheory.forget GrpCat).RepresentableBy
    (sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) where
  homEquiv := Equiv.refl _
  homEquiv_comp _ _ := rfl

/-- **The group object of a presheaf of groups.** For a presheaf of groups `P` on `Over S`, the
total presheaf `T ↦ Σ (h : T ⟶ S), P (T, h)` is a group object over `h_S`: the product of two
sections `(h, s)` and `(h, s')` over the same `h` is `(h, s * s')`
(`sigmaOver_mul_left_app_of_eq`). -/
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
lemma sigmaOver_mul_left_app_of_eq {h : T.unop ⟶ S} {s s' : P.obj (op (mk h))}
    (ha : a.left.app T t = ⟨h, s⟩) (hb : b.left.app T t = ⟨h, s'⟩) :
    (a * b).left.app T t = ⟨h, s * s'⟩ := by
  have aux (x y : Sec P T) (hx : x = ⟨h, s⟩) (hy : y = ⟨h, s'⟩) (hxy : x.1 = y.1) :
      secMul x y hxy = ⟨h, s * s'⟩ := by
    subst hx hy
    -- By definition, `secMul` multiplies the second components of two pairs over the same `h`.
    rfl
  rw [mul_eq_homMul, homMul_left_app]
  exact aux _ _ ha hb _

/-- The unit point of the group object of `P` sends a section to the neutral element of the fibre
over its image in `h_S`. -/
lemma sigmaOver_one_left_app : (1 : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)).left.app T t =
    ⟨A.hom.app T t, (1 : P.obj (op (mk (A.hom.app T t))))⟩ := by
  have h : homOne P A = 1 := mul_eq_left.1 ((mul_eq_homMul _ _).trans (homOne_homMul P _))
  rw [← h, homOne_left_app, secOne]

/-- The inverse of a point of the group object of `P` is computed in the fibres. -/
lemma sigmaOver_inv_left_app_of_eq {h : T.unop ⟶ S} {s : P.obj (op (mk h))}
    (ha : a.left.app T t = ⟨h, s⟩) : a⁻¹.left.app T t = ⟨h, s⁻¹⟩ := by
  have h' : homInv P a = a⁻¹ := eq_inv_of_mul_eq_one_left ((mul_eq_homMul _ _).trans
    ((homInv_homMul P a).trans (hom_ext_apply P fun T t ↦ (sigmaOver_one_left_app T t).symm)))
  rw [← h', homInv_left_app, ha]
  -- By definition, `secInv` inverts the second component of a pair.
  rfl

end GrpObj

section Functor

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
          ⟨h, φ.app _ r⟩ := by
      rw [Over.comp_left, NatTrans.comp_app, ConcreteCategory.comp_apply, hx]
      -- The morphism underlying `sigmaOverMap` is `sigmaPresheafMap` by definition.
      exact sigmaPresheafMap_app_apply _ T _
    rw [hφ (sigmaOver_mul_left_app_of_eq a b T t hs hs'),
      sigmaOver_mul_left_app_of_eq _ _ T t (hφ hs) (hφ hs'), map_mul]
  exact (isMonHom_iff_forall_mul_comp _).2 fun _ ↦ h

/-- **Presheaves of groups on a slice as group objects.** The functor sending a presheaf of groups
`P` on `Over S` to its total presheaf `T ↦ Σ (h : T ⟶ S), P (T, h)`, a group object over `h_S`. -/
@[expose]
def sigmaGrp (S : C) : ((Over S)ᵒᵖ ⥤ GrpCat.{v}) ⥤ Grp (Over (yoneda.obj S)) where
  obj P := ⟨sigmaOver (P ⋙ CategoryTheory.forget GrpCat)⟩
  map φ := Grp.homMk (sigmaOverMap (Functor.whiskerRight φ (CategoryTheory.forget GrpCat)))
  map_id P := by
    have h : sigmaOverMap (Functor.whiskerRight (𝟙 P) (CategoryTheory.forget GrpCat)) = 𝟙 _ := by
      rw [Functor.whiskerRight_id']
      exact Over.OverMorphism.ext sigmaPresheafMap_id
    apply Grp.hom_ext
    rw [Grp.homMk_hom_hom, Grp.id_hom_hom, h]
  map_comp φ ψ := by
    have h : sigmaOverMap (Functor.whiskerRight (φ ≫ ψ) (CategoryTheory.forget GrpCat)) =
        sigmaOverMap (Functor.whiskerRight φ (CategoryTheory.forget GrpCat)) ≫
          sigmaOverMap (Functor.whiskerRight ψ (CategoryTheory.forget GrpCat)) := by
      rw [Functor.whiskerRight_comp]
      exact Over.OverMorphism.ext (sigmaPresheafMap_comp _ _)
    apply Grp.hom_ext
    rw [Grp.homMk_hom_hom, Grp.comp_hom_hom, Grp.homMk_hom_hom, Grp.homMk_hom_hom, h]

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
  Over.homMk (yonedaEquiv.symm x) <| yonedaEquiv.injective <| by
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (sigmaPresheafFst_app_apply _ _ x).trans (yonedaEquiv_yoneda_map Y.hom).symm

private lemma sigmaPoint_left_app_id (s : P.obj (op Y)) :
    (sigmaPoint P Y s).left.app (op Y.left) (𝟙 Y.left) = ⟨Y.hom, s⟩ := by
  -- The morphism underlying `sigmaPoint P Y s` is `yonedaEquiv.symm ⟨Y.hom, s⟩` by definition.
  exact (yonedaEquiv_apply _).symm.trans (yonedaEquiv.apply_symm_apply _)

private lemma bijective_sigmaPoint : Function.Bijective (sigmaPoint P Y) := by
  refine ⟨fun s s' h ↦ ?_, fun g ↦ ?_⟩
  · have := (sigmaPoint_left_app_id P Y s).symm.trans
      (congr($(h).left.app (op Y.left) (𝟙 Y.left)).trans (sigmaPoint_left_app_id P Y s'))
    exact sigma_mk_injective (β := fun k : Y.left ⟶ S ↦ P.obj (op (mk k))) this
  · obtain ⟨h, s, hs⟩ : ∃ h, ∃ s : P.obj (op (mk h)),
      g.left.app (op Y.left) (𝟙 Y.left) = ⟨h, s⟩ := ⟨_, _, rfl⟩
    -- The structure morphism of `(Over.post yoneda).obj Y` is `yoneda.map Y.hom`, whose value at
    -- `𝟙 Y.left` is `𝟙 Y.left ≫ Y.hom` by definition.
    obtain rfl : Y.hom = h := (Category.id_comp _).symm.trans
      ((sigmaOver_left_app_fst g _ _).symm.trans (congrArg Sigma.fst hs))
    exact ⟨s, sigmaOver_hom_ext ((sigmaPoint_left_app_id P Y s).trans hs.symm)⟩

/-- **The points of the group object of `P`.** The group of points of the group object of `P` with
values in `Y : Over S` is `P Y`. -/
def sigmaPointsMulEquiv :
    ((Over.post yoneda).obj Y ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) ≃* P.obj (op Y) :=
  (MulEquiv.ofBijective
    (MulHom.mk (sigmaPoint P Y) fun s s' ↦ sigmaOver_hom_ext ((sigmaPoint_left_app_id P Y _).trans
      (sigmaOver_mul_left_app_of_eq _ _ _ _ (sigmaPoint_left_app_id P Y s)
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
@[simp↓]
lemma sigmaPointsMulEquiv_comp {Y' : Over S} (f : Y' ⟶ Y)
    (g : (Over.post yoneda).obj Y ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :
    sigmaPointsMulEquiv P Y' ((Over.post yoneda).map f ≫ g) =
      P.map f.op (sigmaPointsMulEquiv P Y g) := by
  apply sigmaPointsMulEquiv_eq_of_left_app_id
  -- The value of `g` at `𝟙 ≫ f.left = f.left ≫ 𝟙` is the restriction of its value at `𝟙`.
  have h : f.left.op.unop ≫ 𝟙 Y.left = 𝟙 Y'.left ≫ f.left := by simp
  rw [Over.comp_left, NatTrans.comp_app, ConcreteCategory.comp_apply]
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
@[simp↓]
lemma sigmaPointsMulEquiv_comp_map {Q : (Over S)ᵒᵖ ⥤ GrpCat.{v}} (φ : P ⟶ Q)
    (g : (Over.post yoneda).obj Y ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :
    sigmaPointsMulEquiv Q Y (g ≫ ((sigmaGrp S).map φ).hom.hom) =
      φ.app (op Y) (sigmaPointsMulEquiv P Y g) := by
  apply sigmaPointsMulEquiv_eq_of_left_app_id
  rw [sigmaGrp_map_hom_hom, Over.comp_left, NatTrans.comp_app, ConcreteCategory.comp_apply,
    sigmaOver_left_app_id]
  -- The morphism underlying `sigmaOverMap` is `sigmaPresheafMap` by definition.
  exact sigmaPresheafMap_app_apply _ _ _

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
        rw [GrpCat.comp_apply, GrpCat.comp_apply, GrpCat.ofHom_apply, GrpCat.ofHom_apply]
        -- Evaluate the composites of homomorphisms of groups at `s`. The source and target of
        -- `ψ.hom.hom` are `sigmaOver _` only by definition (`sigmaGrp_obj_X`), so `rw` and `simp`
        -- cannot match `MonoidHom.comp_apply`.
        change sigmaPointsMulEquiv Q Y'.unop
            ((sigmaPointsMulEquiv P Y'.unop).symm (P.map f.unop.op s) ≫ ψ.hom.hom) =
          Q.map f.unop.op (sigmaPointsMulEquiv Q Y.unop
            ((sigmaPointsMulEquiv P Y.unop).symm s ≫ ψ.hom.hom))
        rw [sigmaPointsMulEquiv_symm_map]
        -- For the same reason, `rw` cannot match `Category.assoc`.
        exact (congrArg _ (Category.assoc _ _ _)).trans (sigmaPointsMulEquiv_comp f.unop _) }
  map_preimage {P Q} ψ := by
    apply Grp.hom_ext
    apply Over.OverMorphism.ext
    rw [sigmaGrp_map_hom_hom]
    ext T ⟨h, s⟩
    -- By definition, the preimage of `ψ` sends `s` to the element of `Q (T, h)` attached to the
    -- point `s ≫ ψ`, as on the right-hand side of `sigmaOver_left_app_mk`.
    exact ((sigmaPresheafMap_app_apply _ _ _).trans
      (sigmaOver_left_app_mk (Y := mk h) ψ.hom.hom s).symm)
  preimage_map {P Q} φ := by
    ext Y s
    rw [GrpCat.hom_ofHom]
    -- Evaluate the composite of homomorphisms of groups at `s`. As for `naturality`, `rw` and
    -- `simp` cannot match `MonoidHom.comp_apply`, since the source and target of
    -- `((sigmaGrp S).map φ).hom.hom` are `sigmaOver _` only by definition.
    change sigmaPointsMulEquiv Q Y.unop
      ((sigmaPointsMulEquiv P Y.unop).symm s ≫ ((sigmaGrp S).map φ).hom.hom) = φ.app Y s
    rw [sigmaPointsMulEquiv_comp_map, MulEquiv.apply_symm_apply]

instance full_sigmaGrp (S : C) : (sigmaGrp S).Full := (fullyFaithfulSigmaGrp S).full

instance faithful_sigmaGrp (S : C) : (sigmaGrp S).Faithful := (fullyFaithfulSigmaGrp S).faithful

end Points

section Restrict

variable (P : (Over S)ᵒᵖ ⥤ GrpCat.{v}) (q : S' ⟶ S)

/-- **Base change of the group object of a presheaf of groups**, on underlying objects: for
`q : S' ⟶ S`, the total presheaf of the restriction to `Over S'` of a presheaf of groups `P` is the
base change along `q` of the total presheaf of `P`. It is `sigmaOverRestrictIso` for the presheaf of
sets underlying `P`; here the source has the group law of the restriction of `P`. -/
private def sigmaGrpRestrictIsoX :
    sigmaOver (((Over.map q).op ⋙ P) ⋙ CategoryTheory.forget GrpCat) ≅
      (Over.pullback (yoneda.map q)).obj (sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :=
  sigmaOverRestrictIso (P ⋙ CategoryTheory.forget GrpCat) q

/-- The identification of the total presheaf of the restriction of `P` along `q` with a base change
is a homomorphism of group objects over `h_{S'}`. -/
private instance isMonHom_sigmaGrpRestrictIsoX_hom : IsMonHom (sigmaGrpRestrictIsoX P q).hom := by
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
        -- `e` is the morphism of `sigmaOverRestrictIso` by definition (`sigmaGrpRestrictIsoX`).
        exact congrArg (x.left ≫ ·) (sigmaOverRestrictIso_hom_left_fst _ q)
      rw [h₁, NatTrans.comp_app, ConcreteCategory.comp_apply, hx]
      exact sigmaPresheafRestrict_app_apply q _ T _
    exact (he (sigmaOver_mul_left_app_of_eq a b T t hs hs')).trans
      (sigmaOver_mul_left_app_of_eq _ _ T t (he hs) (he hs')).symm
  exact (isMonHom_iff_forall_mul_comp _).2 fun _ ↦ h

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
      sigmaPresheafRestrict q (P ⋙ CategoryTheory.forget GrpCat) := by
  rw [sigmaGrpRestrictIso, Grp.mkIso'_hom_hom_hom, sigmaGrpRestrictIsoX]
  -- The objects over `h_{S'}` underlying the two group objects are those of `sigmaOverRestrictIso`
  -- only after unfolding `sigmaGrp` and `Functor.mapGrp`, so `rw` does not apply here.
  exact sigmaOverRestrictIso_hom_left_fst _ q

/-- The base change isomorphism `sigmaGrpRestrictIso` is natural in the presheaf of groups. -/
@[reassoc]
lemma sigmaGrpRestrictIso_hom_naturality {P Q : (Over S)ᵒᵖ ⥤ GrpCat.{v}} (φ : P ⟶ Q) :
    (sigmaGrp S').map (Functor.whiskerLeft (Over.map q).op φ) ≫ (sigmaGrpRestrictIso Q q).hom =
      (sigmaGrpRestrictIso P q).hom ≫
        (Over.pullback (yoneda.map q)).mapGrp.map ((sigmaGrp S).map φ) := by
  apply Grp.hom_ext
  -- The morphisms underlying `(sigmaGrp S).map φ`, `sigmaGrpRestrictIso` and the image of a
  -- homomorphism under `Functor.mapGrp` are by definition `sigmaOverMap`, `sigmaOverRestrictIso`
  -- and the image of the underlying morphism.
  exact sigmaOverRestrictIso_hom_naturality
    (Functor.whiskerRight φ (CategoryTheory.forget GrpCat)) q

end Restrict

end CategoryTheory.Over
