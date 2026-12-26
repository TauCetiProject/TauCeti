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

import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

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

/-- Two points `a` and `b` of the total presheaf of a monoid object `Q` are the components of a
point `c` of the total presheaf of `Q ⊗ Q`, and `a * b` is the image of `c` under the
multiplication of `Q`. -/
private lemma exists_mul_eq {Q : (Over S)ᵒᵖ ⥤ Type v} [MonObj Q]
    (a b : A ⟶ (sigmaOverFunctor S).obj Q) :
    ∃ c : A ⟶ (sigmaOverFunctor S).obj (Q ⊗ Q), a = c ≫ (sigmaOverFunctor S).map (fst Q Q) ∧
      b = c ≫ (sigmaOverFunctor S).map (snd Q Q) ∧ a * b = c ≫ (sigmaOverFunctor S).map μ :=
  ⟨lift a b ≫ Functor.LaxMonoidal.μ (sigmaOverFunctor S) Q Q,
    by rw [Category.assoc, Functor.Monoidal.μ_fst, lift_fst],
    by rw [Category.assoc, Functor.Monoidal.μ_snd, lift_snd],
    by rw [Category.assoc, Hom.mul_def, Functor.obj.μ_def]⟩

variable (a b : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)) (T : Cᵒᵖ) (t : A.left.obj T)

/-- The product of two points of the group object of `P` is computed in the fibres: on a section
`t` which they send to `(h, s)` and `(h, s')`, it is `(h, s * s')`. -/
lemma sigmaOver_mul_left_app_of_eq {h : T.unop ⟶ S} {s s' : P.obj (op (mk h))}
    (ha : a.left.app T t = ⟨h, s⟩) (hb : b.left.app T t = ⟨h, s'⟩) :
    (a * b).left.app T t = ⟨h, s * s'⟩ := by
  obtain ⟨c, h₁, h₂, h₃⟩ := exists_mul_eq (Q := (Functor.toGrpObject P).X) a b
  obtain ⟨k, x, hx⟩ : ∃ k, ∃ x : P.obj (op (mk k)) × P.obj (op (mk k)),
    c.left.app T t = ⟨k, x⟩ := ⟨_, _, rfl⟩
  have key {g : A ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat)} {φ}
      (hg : g = c ≫ (sigmaOverFunctor S).map φ) : g.left.app T t = ⟨k, φ.app _ x⟩ := by
    subst hg
    exact (congrArg ((sigmaPresheafMap φ).app T) hx).trans (sigmaPresheafMap_app_apply φ T _)
  obtain rfl : k = h := congrArg Sigma.fst ((key h₁).symm.trans ha)
  obtain rfl : x.1 = s := sigma_mk_injective (β := fun k : T.unop ⟶ S ↦ P.obj (op (mk k)))
    ((key h₁).symm.trans ha)
  obtain rfl : x.2 = s' := sigma_mk_injective (β := fun k : T.unop ⟶ S ↦ P.obj (op (mk k)))
    ((key h₂).symm.trans hb)
  -- The multiplication of `Functor.toGrpObject P` is that of the groups `P Y` by definition.
  exact key h₃

/-- A point of the total presheaf of `P` sends a section `t` to the fibre over the image of `t` in
`h_S`. -/
private lemma exists_sigmaOver_left_app_eq : ∃ s : P.obj (op (mk (A.hom.app T t))),
    a.left.app T t = ⟨A.hom.app T t, s⟩ := by
  rw [← sigmaOver_left_app_fst a T t]
  exact ⟨_, rfl⟩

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

/-- The point of the group object of `P` with values in `Y : Over S` given by an element of
`P Y`. -/
private def sigmaPoint (s : P.obj (op Y)) :
    (Over.post yoneda).obj Y ⟶ sigmaOver (P ⋙ CategoryTheory.forget GrpCat) :=
  let x : (sigmaPresheaf (P ⋙ CategoryTheory.forget GrpCat)).obj (op Y.left) := ⟨Y.hom, s⟩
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
    ext T t
    obtain ⟨s, hs⟩ := exists_sigmaOver_left_app_eq a T t
    obtain ⟨s', hs'⟩ := exists_sigmaOver_left_app_eq b T t
    have he {h : T.unop ⟶ S'}
        {x : A ⟶ sigmaOver (((Over.map q).op ⋙ P) ⋙ CategoryTheory.forget GrpCat)}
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
