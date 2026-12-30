/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Grp.FunctorCategory
public import TauCeti.CategoryTheory.Sites.Over.Sigma.Restrict

/-!
# The group object of a presheaf of groups on a slice category

Let `P` be a presheaf of groups on `Over S`. The total presheaf
`T ↦ Σ (h : T ⟶ S), P (T, h)` of `P` (`CategoryTheory.Over.sigmaPresheaf`) lies over the presheaf
`h_S` represented by `S`, and its fibre over `h : T ⟶ S` is the group `P (T, h)`. So it is a group
object of `Over h_S`, for the cartesian monoidal structure given by fibre products over `h_S`: it is
the image of the group object `CategoryTheory.Functor.toGrpObject P` of presheaves of sets on
`Over S` under the equivalence `CategoryTheory.Over.sigmaOverFunctor S`. So the functor from
presheaves of groups on `Over S` to group objects over `h_S` is fully faithful. The group of points
of the group object with values in `Y : Over S` is `P Y`.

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

section Functor

/-- The total presheaf functor preserves finite products, since it is an equivalence. -/
@[no_expose]
instance monoidalSigmaOverFunctor (S : C) : (sigmaOverFunctor S).Monoidal :=
  .ofChosenFiniteProducts _

/-- **Presheaves of groups on a slice as group objects.** The functor sending a presheaf of groups
`P` on `Over S` to its total presheaf `T ↦ Σ (h : T ⟶ S), P (T, h)`, a group object over `h_S`. -/
@[expose]
def sigmaGrp (S : C) : ((Over S)ᵒᵖ ⥤ GrpCat.{v}) ⥤ Grp (Over (yoneda.obj S)) :=
  Functor.toGrpObjectFunctor ⋙ (sigmaOverFunctor S).mapGrp

/-- The object underlying `(sigmaGrp S).obj P` is the total presheaf of `P`. -/
@[simp]
lemma sigmaGrp_obj_X (P : (Over S)ᵒᵖ ⥤ GrpCat.{v}) :
    ((sigmaGrp S).obj P).X = sigmaOver (P ⋙ CategoryTheory.forget GrpCat) :=
  rfl

/-- The morphism underlying `(sigmaGrp S).map φ` applies `φ` in the fibres. -/
@[simp]
lemma sigmaGrp_map_hom_hom {P Q : (Over S)ᵒᵖ ⥤ GrpCat.{v}} (φ : P ⟶ Q) :
    ((sigmaGrp S).map φ).hom.hom =
      sigmaOverMap (Functor.whiskerRight φ (CategoryTheory.forget GrpCat)) :=
  rfl

/-- **The group object determines the presheaf of groups.** The functor `sigmaGrp S` from presheaves
of groups on `Over S` to group objects over `h_S` is fully faithful. -/
def fullyFaithfulSigmaGrp (S : C) : (sigmaGrp S).FullyFaithful :=
  Functor.fullyFaithfulToGrpObjectFunctor.comp (Functor.FullyFaithful.ofFullyFaithful _).mapGrp

instance full_sigmaGrp (S : C) : (sigmaGrp S).Full := (fullyFaithfulSigmaGrp S).full

instance faithful_sigmaGrp (S : C) : (sigmaGrp S).Faithful := (fullyFaithfulSigmaGrp S).faithful

/-- **The group object of a presheaf of groups.** For a presheaf of groups `P` on `Over S`, the
total presheaf `T ↦ Σ (h : T ⟶ S), P (T, h)` is a group object over `h_S`: the product of two
sections `(h, s)` and `(h, s')` over the same `h` is `(h, s * s')`
(`sigmaOver_mul_left_app_of_eq`). -/
instance grpObjSigmaOver (P : (Over S)ᵒᵖ ⥤ GrpCat.{v}) :
    GrpObj (sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :=
  ((sigmaGrp S).obj P).grp

/-- The morphism of total presheaves induced by a homomorphism of presheaves of groups is a
homomorphism of group objects over `h_S`. -/
instance isMonHom_sigmaOverMap {P Q : (Over S)ᵒᵖ ⥤ GrpCat.{v}} (φ : P ⟶ Q) :
    IsMonHom (sigmaOverMap (Functor.whiskerRight φ (CategoryTheory.forget GrpCat))) :=
  inferInstanceAs (IsMonHom ((sigmaGrp S).map φ).hom.hom)

end Functor

section Fibres

variable {P : (Over S)ᵒᵖ ⥤ GrpCat.{v}} {A : Over (yoneda.obj S)}

/-- For a monoid object `Q` in presheaves of sets on `Over S`, the product of two points of the
total presheaf of `Q` is computed in the fibres by the multiplication of `Q`. -/
private lemma sigmaOverFunctor_mul_left_app_of_eq {Q : (Over S)ᵒᵖ ⥤ Type v} [MonObj Q]
    (a b : A ⟶ (sigmaOverFunctor S).obj Q) {T : Cᵒᵖ} {t : A.left.obj T} {h : T.unop ⟶ S}
    {s s' : Q.obj (op (mk h))} (ha : a.left.app T t = ⟨h, s⟩) (hb : b.left.app T t = ⟨h, s'⟩) :
    (a * b).left.app T t = ⟨h, μ[Q].app _ (s, s')⟩ := by
  -- `a` and `b` are the components of a point `c` of the total presheaf of `Q ⊗ Q`, and `a * b` is
  -- the image of `c` under the multiplication of `Q`.
  let c : A ⟶ (sigmaOverFunctor S).obj (Q ⊗ Q) :=
    lift a b ≫ Functor.LaxMonoidal.μ (sigmaOverFunctor S) Q Q
  have h₁ : a = c ≫ (sigmaOverFunctor S).map (fst Q Q) := by
    rw [Category.assoc, Functor.Monoidal.μ_fst, lift_fst]
  have h₂ : b = c ≫ (sigmaOverFunctor S).map (snd Q Q) := by
    rw [Category.assoc, Functor.Monoidal.μ_snd, lift_snd]
  have h₃ : a * b = c ≫ (sigmaOverFunctor S).map μ := by
    rw [Category.assoc, Hom.mul_def, Functor.obj.μ_def]
  obtain ⟨k, x, hx⟩ : ∃ k, ∃ x : Q.obj (op (mk k)) × Q.obj (op (mk k)),
    c.left.app T t = ⟨k, x⟩ := ⟨_, _, rfl⟩
  have key {g : A ⟶ (sigmaOverFunctor S).obj Q} {φ}
      (hg : g = c ≫ (sigmaOverFunctor S).map φ) : g.left.app T t = ⟨k, φ.app _ x⟩ := by
    rw [hg]
    exact comp_sigmaOverMap_left_app_of_eq c φ hx
  -- The projections of `Q ⊗ Q` are componentwise those of a product of types, by definition
  -- (`Functor.Monoidal.fst_app`, `Functor.Monoidal.snd_app`): they send `x` to `x.1` and `x.2`.
  have hx₁ : a.left.app T t = ⟨k, x.1⟩ := key h₁
  have hx₂ : b.left.app T t = ⟨k, x.2⟩ := key h₂
  obtain rfl : k = h := congrArg Sigma.fst (hx₁.symm.trans ha)
  obtain rfl : x.1 = s := sigma_mk_injective (β := fun k : T.unop ⟶ S ↦ Q.obj (op (mk k)))
    (hx₁.symm.trans ha)
  obtain rfl : x.2 = s' := sigma_mk_injective (β := fun k : T.unop ⟶ S ↦ Q.obj (op (mk k)))
    (hx₂.symm.trans hb)
  exact key h₃

variable (a b : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) (T : Cᵒᵖ) (t : A.left.obj T)

/-- The product of two points of the group object of `P` is computed in the fibres: on a section
`t` which they send to `(h, s)` and `(h, s')`, it is `(h, s * s')`. -/
lemma sigmaOver_mul_left_app_of_eq {h : T.unop ⟶ S} {s s' : P.obj (op (mk h))}
    (ha : a.left.app T t = ⟨h, s⟩) (hb : b.left.app T t = ⟨h, s'⟩) :
    (a * b).left.app T t = ⟨h, s * s'⟩ :=
  (sigmaOverFunctor_mul_left_app_of_eq (Q := (Functor.toGrpObject P).X) a b ha hb).trans
    (congrArg (Sigma.mk h) (Functor.toGrpObject_mul_app_apply P _ s s'))

/-- The unit point of the group object of `P` sends a section to the neutral element of the fibre
over its image in `h_S`. -/
lemma sigmaOver_one_left_app : (1 : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)).left.app T t =
    ⟨A.hom.app T t, (1 : P.obj (op (mk (A.hom.app T t))))⟩ := by
  obtain ⟨s, hs⟩ := exists_sigmaOver_left_app_eq
    (1 : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) T t
  have h := (sigmaOver_mul_left_app_of_eq _ _ T t hs hs).symm.trans
    (congr($(_root_.mul_one (1 : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat))).left.app T t))
  have h' : s * s = s :=
    sigma_mk_injective (β := fun k : T.unop ⟶ S ↦ P.obj (op (mk k))) (h.trans hs)
  rw [hs, mul_eq_left.1 h']

/-- The inverse of a point of the group object of `P` is computed in the fibres. -/
lemma sigmaOver_inv_left_app_of_eq {h : T.unop ⟶ S} {s : P.obj (op (mk h))}
    (ha : a.left.app T t = ⟨h, s⟩) : a⁻¹.left.app T t = ⟨h, s⁻¹⟩ := by
  obtain rfl : A.hom.app T t = h :=
    (sigmaOver_left_app_fst a T t).symm.trans (congrArg Sigma.fst ha)
  obtain ⟨r, hr⟩ := exists_sigmaOver_left_app_eq a⁻¹ T t
  have h := sigmaOver_mul_left_app_of_eq a⁻¹ a T t hr ha
  rw [inv_mul_cancel, sigmaOver_one_left_app] at h
  rw [hr, eq_inv_of_mul_eq_one_left
    (sigma_mk_injective (β := fun k : T.unop ⟶ S ↦ P.obj (op (mk k))) h).symm]

end Fibres

section Points

variable (P : (Over S)ᵒᵖ ⥤ GrpCat.{v}) (Y : Over S)

/-- **The points of the group object of `P`.** The group of points of the group object of `P` with
values in `Y : Over S` is `P Y`. The underlying bijection is `sigmaPointsEquiv`. -/
def sigmaPointsMulEquiv :
    ((Over.post yoneda).obj Y ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) ≃* P.obj (op Y) where
  toEquiv := sigmaPointsEquiv (P ⋙ CategoryTheory.forget GrpCat) Y
  map_mul' g g' := sigmaPointsEquiv_eq_of_left_app_id
    (sigmaOver_mul_left_app_of_eq g g' _ _ (sigmaOver_left_app_id g) (sigmaOver_left_app_id g'))

variable {P Y}

/-- The element of `P Y` attached to a point of the group object of `P` is the one attached to it as
a point of the total presheaf. -/
lemma sigmaPointsMulEquiv_apply
    (g : (Over.post yoneda).obj Y ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :
    sigmaPointsMulEquiv P Y g = sigmaPointsEquiv (P ⋙ CategoryTheory.forget GrpCat) Y g :=
  (rfl)

/-- The points of the group object of `P` are natural in the test object: restriction of points
along `f : Y' ⟶ Y` is restriction of elements of `P`. -/
@[simp↓]
lemma sigmaPointsMulEquiv_comp {Y' : Over S} (f : Y' ⟶ Y)
    (g : (Over.post yoneda).obj Y ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) :
    sigmaPointsMulEquiv P Y' ((Over.post yoneda).map f ≫ g) =
      P.map f.op (sigmaPointsMulEquiv P Y g) := by
  rw [sigmaPointsMulEquiv_apply, sigmaPointsMulEquiv_apply]
  exact sigmaPointsEquiv_comp f g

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
  rw [sigmaPointsMulEquiv_apply, sigmaPointsMulEquiv_apply, sigmaGrp_map_hom_hom]
  exact sigmaPointsEquiv_comp_map (Functor.whiskerRight φ (CategoryTheory.forget GrpCat)) g

end Points

section Restrict

variable (P : (Over S)ᵒᵖ ⥤ GrpCat.{v}) (q : S' ⟶ S)

/-- **Base change of the group object of a presheaf of groups.** For `q : S' ⟶ S`, the group object
of the restriction of `P` to `Over S'` is the base change along `q` of the group object of `P`. It
is the image of the group object of `P` under the natural isomorphism `sigmaOverRestrictNatIso q`
of functors preserving finite products. -/
def sigmaGrpRestrictIso : (sigmaGrp S').obj ((Over.map q).op ⋙ P) ≅
    (Over.pullback (yoneda.map q)).mapGrp.obj ((sigmaGrp S).obj P) :=
  (sigmaOverFunctor S').mapGrp.mapIso (Functor.toGrpObjectCompIso (Over.map q).op P) ≪≫
    Functor.mapGrpCompIso.symm.app (Functor.toGrpObject P) ≪≫
    (Functor.mapGrpNatIso (sigmaOverRestrictNatIso q)).app (Functor.toGrpObject P) ≪≫
    Functor.mapGrpCompIso.app (Functor.toGrpObject P)

/-- The isomorphism of objects over `h_{S'}` underlying `sigmaGrpRestrictIso` is
`sigmaOverRestrictIso`. -/
lemma sigmaGrpRestrictIso_hom_hom_hom : (sigmaGrpRestrictIso P q).hom.hom.hom =
    (sigmaOverRestrictIso (P ⋙ CategoryTheory.forget GrpCat) q).hom := by
  -- On underlying objects, the four factors of `sigmaGrpRestrictIso` are by definition the image of
  -- an identity, an identity, the component of `sigmaOverRestrictNatIso q` and an identity.
  have h : (sigmaGrpRestrictIso P q).hom.hom.hom =
      (sigmaOverFunctor S').map (𝟙 (((Over.map q).op ⋙ P) ⋙ CategoryTheory.forget GrpCat)) ≫
        𝟙 _ ≫ (sigmaOverRestrictNatIso q).hom.app (P ⋙ CategoryTheory.forget GrpCat) ≫ 𝟙 _ :=
    rfl
  rw [h, Functor.map_id, Category.id_comp, Category.id_comp, Category.comp_id,
    sigmaOverRestrictNatIso_hom_app]

/-- After projection to the total presheaf of `P`, the isomorphism `sigmaGrpRestrictIso` is the
morphism `(h, s) ↦ (h ≫ q, s)`. -/
@[reassoc (attr := simp)]
lemma sigmaGrpRestrictIso_hom_left_fst :
    (sigmaGrpRestrictIso P q).hom.hom.hom.left ≫
        pullback.fst (sigmaPresheafFst (P ⋙ CategoryTheory.forget GrpCat)) (yoneda.map q) =
      sigmaPresheafRestrict q (P ⋙ CategoryTheory.forget GrpCat) := by
  rw [sigmaGrpRestrictIso_hom_hom_hom]
  exact sigmaOverRestrictIso_hom_left_fst _ q

/-- The base change isomorphism `sigmaGrpRestrictIso` is natural in the presheaf of groups. -/
@[reassoc]
lemma sigmaGrpRestrictIso_hom_naturality {P Q : (Over S)ᵒᵖ ⥤ GrpCat.{v}} (φ : P ⟶ Q) :
    (sigmaGrp S').map (Functor.whiskerLeft (Over.map q).op φ) ≫ (sigmaGrpRestrictIso Q q).hom =
      (sigmaGrpRestrictIso P q).hom ≫
        (Over.pullback (yoneda.map q)).mapGrp.map ((sigmaGrp S).map φ) := by
  apply Grp.hom_ext
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, sigmaGrpRestrictIso_hom_hom_hom,
    sigmaGrpRestrictIso_hom_hom_hom, sigmaGrp_map_hom_hom, Functor.mapGrp_map_hom_hom,
    sigmaGrp_map_hom_hom]
  exact sigmaOverRestrictIso_hom_naturality
    (Functor.whiskerRight φ (CategoryTheory.forget GrpCat)) q

end Restrict

end CategoryTheory.Over
