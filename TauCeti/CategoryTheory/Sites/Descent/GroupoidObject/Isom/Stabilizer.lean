/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.AutomorphismGroup
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Isom
public import TauCeti.CategoryTheory.Sites.GroupoidObject.Stabilizer
public import TauCeti.CategoryTheory.Sites.Over.Sigma.Grp

import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# The stabilizer of the groupoid of isomorphisms

Let `h : P ⟶ H` be a strong transformation from the discrete pseudofunctor of a presheaf of sets
`P` on a category `C` to a pseudofunctor `H` with groupoid fibres, and let `(P, R) = isom h` be its
groupoid of isomorphisms, whose arrows from `x` to `y` are the isomorphisms `h x ≅ h y`. For a
section `p` of `P` over `S`, the automorphisms of the pullbacks of the object `h p` form a presheaf
of groups on `Over S` (`Pseudofunctor.automorphismPresheaf`), hence a group object over `h_S`
(`Over.sigmaGrp`). This file identifies it with the base change along `p : h_S ⟶ P` of the
stabilizer of `isom h`, as group objects: an automorphism `a` of `f^* (h p)`, for `f : V ⟶ S`,
corresponds to the arrow from `f^* p` to itself which `a` is, read through the comparison of `h`
with restriction.

When `C` is the category of schemes, `P` an algebraic space and `H` an algebraic stack, this says
that the automorphism group algebraic space of the object `h p` is the stabilizer at `p` of the
groupoid in algebraic spaces `(P, P ×_H P)`. For a presentation `[U/R] ⟶ 𝒳` of an algebraic stack
this is Stacks, Morphisms of Stacks, Lemma 101.5.7.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.isom.arrowOfAut h p f a`: the arrow of `isom h` from
  `f^* p` to itself given by an automorphism `a` of `f^* (h p)`. Every such arrow arises from a
  unique `a` (`arrowOfAut_injective`, `exists_arrowOfAut_eq`), compatibly with units, composition
  and restriction (`arrowOfAut_one`, `c_arrowOfAut`, `R_map_arrowOfAut`).
* `TauCeti.CategoryTheory.GroupoidObject.isom.stabilizerOfAut h p`: the resulting morphism from the
  total presheaf of automorphisms of the pullbacks of `h p` to the stabilizer of `isom h`. Its
  square over `p : h_S ⟶ P` is cartesian (`isPullback_stabilizerOfAut`).
* `TauCeti.CategoryTheory.GroupoidObject.isom.autToStabilizer h p`: the corresponding morphism over
  `h_S` to the base change of the stabilizer. It is a homomorphism of group objects
  (`isMonHom_autToStabilizer`) and an isomorphism (`isIso_autToStabilizer`).
* `TauCeti.CategoryTheory.GroupoidObject.isom.automorphismGrpIsoStabilizer h p`: the resulting
  isomorphism of group objects over `h_S`.

## References

* Stacks Project, Morphisms of Stacks, Lemma 101.5.7
-/

public noncomputable section

universe w' v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor MonoidalCategory
  CartesianMonoidalCategory
open Pseudofunctor.StrongTrans
open scoped Pseudofunctor.StrongTrans MonObj Obj

namespace TauCeti.CategoryTheory.GroupoidObject.isom

attribute [local instance] Over.cartesianMonoidalCategory

variable {C : Type u} [Category.{v} C] {P : Cᵒᵖ ⥤ Type v}
  {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w'}}
  [∀ U : LocallyDiscrete Cᵒᵖ, IsGroupoid (H.obj U)] (h : ofPresheaf.{w'} P ⟶ H) {S : C}
  (p : P.obj (op S))

/-- The arrow of `isom h` from `f^* p` to itself given by an automorphism `a` of `f^* (h p)`, for
`f : V ⟶ S`: the isomorphism `a`, read through the comparison `objAppIso` of `h` with restriction.

The body is exposed because the source and target of the arrow are `f^* p` by definition, which the
type of `arrowOfAut_hom` needs. -/
@[expose, simps]
def arrowOfAut {V : C} (f : V ⟶ S)
    (a : Aut ((H.map f.op.toLoc).toFunctor.obj (objApp h (a := .mk (op S)) p))) :
    IsomArrow h (op V) where
  source := P.map f.op p
  target := P.map f.op p
  hom := (objAppIso h f.op.toLoc p).hom ≫ a.asIso.hom ≫ (objAppIso h f.op.toLoc p).inv

/-- The arrow given by `a` is the arrow from `f^* p` to itself which corresponds under
`isotropyEquivAut` to the conjugate of `a` by the comparison of `h` with restriction along `f`. -/
lemma arrowOfAut_eq_isotropyEquivAut_symm {V : C} (f : V ⟶ S)
    (a : Aut ((H.map f.op.toLoc).toFunctor.obj (objApp h (a := .mk (op S)) p))) :
    arrowOfAut h p f a = ((isotropyEquivAut h (P.map f.op.toLoc.as p)).symm
      (Aut.autMulEquivOfIso (objAppIso h f.op.toLoc p).symm a)).val :=
  -- The conjugate of `a` by an isomorphism `e` has the morphism `e.inv ≫ a ≫ e.hom`, by
  -- definition of `Aut.autMulEquivOfIso`.
  (isotropyEquivAut_symm_apply_coe h (P.map f.op.toLoc.as p)
    (Aut.autMulEquivOfIso (objAppIso h f.op.toLoc p).symm a)).symm

section Aux

/-! Computations in abstract categories. In the fibres of `H`, the objects `h (f^* p)` appear both
as values of `h` at `P.map f.op p` and at `P.map f.op.toLoc.as p`, which agree only after
unfolding `Quiver.Hom.toLoc`, so `simp` does not cancel the comparisons `objAppIso` there; the
computations are done here and applied by unification. -/

variable {D E : Type*} [Category D] [Category E]

private lemma conj_cancel_aux {x y : D} (A : x ≅ y) {a a' : y ⟶ y}
    (e : A.hom ≫ a ≫ A.inv = A.hom ≫ a' ≫ A.inv) : a = a' := by
  simpa using e

private lemma conj_conj_aux {x y : D} (A : x ≅ y) (b : x ⟶ x) :
    A.hom ≫ (A.inv ≫ b ≫ A.hom) ≫ A.inv = b := by
  simp

private lemma cancel_right_aux {x₁ x₂ x₃ x₄ : D} (m₁ : x₁ ⟶ x₂) (r : x₂ ⟶ x₃)
    {m₂ : x₃ ⟶ x₄} {m₃ : x₄ ⟶ x₃} (hm : m₂ ≫ m₃ = 𝟙 x₃) : (m₁ ≫ r ≫ m₂) ≫ m₃ = m₁ ≫ r := by
  simp [hm]

private lemma conj_one_aux {x y : D} (A : x ≅ y) {i : y ⟶ y} (hi : i = 𝟙 y) :
    A.hom ≫ i ≫ A.inv = 𝟙 x := by
  simp [hi]

private lemma conj_mul_aux {x y : D} (A : x ≅ y) (a b : y ⟶ y) {i : x ⟶ x} (hi : i = 𝟙 x) :
    (A.hom ≫ b ≫ A.inv) ≫ i ≫ A.hom ≫ a ≫ A.inv = A.hom ≫ (b ≫ a) ≫ A.inv := by
  simp [hi]

private lemma restrict_aux (G : D ⥤ E) {y₀ z : D} {x₁ x₂ w : E} (Af : y₀ ≅ z)
    (B : x₂ ≅ G.obj y₀) (Agf : x₁ ≅ w) (M : w ≅ G.obj z) {m : x₂ ⟶ x₁} {mq : x₁ ⟶ x₂}
    (hm : m ≫ mq = 𝟙 x₂) (hm' : mq ≫ m = 𝟙 x₁)
    (hc : Agf.hom ≫ M.hom = mq ≫ B.hom ≫ G.map Af.hom) (a : z ⟶ z) {a' : w ⟶ w}
    (ha : a' = M.hom ≫ G.map a ≫ M.inv) :
    (B.hom ≫ G.map (Af.hom ≫ a ≫ Af.inv) ≫ B.inv) ≫ m = m ≫ Agf.hom ≫ a' ≫ Agf.inv := by
  have h₁ : M.inv ≫ Agf.inv = G.map Af.inv ≫ B.inv ≫ m := by
    rw [← cancel_epi (Agf.hom ≫ M.hom)]
    nth_rw 2 [hc]
    simp [hm']
  calc (B.hom ≫ G.map (Af.hom ≫ a ≫ Af.inv) ≫ B.inv) ≫ m
      = (m ≫ mq) ≫ B.hom ≫ G.map Af.hom ≫ G.map a ≫ G.map Af.inv ≫ B.inv ≫ m := by
        simp [hm]
    _ = m ≫ (Agf.hom ≫ M.hom) ≫ G.map a ≫ (M.inv ≫ Agf.inv) := by
        rw [hc, h₁]
        simp
    _ = m ≫ Agf.hom ≫ a' ≫ Agf.inv := by simp [ha]

end Aux

omit [∀ U : LocallyDiscrete Cᵒᵖ, IsGroupoid (H.obj U)] in
/-- Distinct automorphisms of `f^* (h p)` give distinct arrows. -/
lemma arrowOfAut_injective {V : C} (f : V ⟶ S) : Function.Injective (arrowOfAut h p f) :=
  fun _ _ e ↦ Aut.ext (Iso.ext (conj_cancel_aux (objAppIso h f.op.toLoc p)
    (eq_of_heq (IsomArrow.mk.inj e).2.2)))

omit [∀ U : LocallyDiscrete Cᵒᵖ, IsGroupoid (H.obj U)] in
/-- Distinct automorphisms of `f^* (h p)` give distinct arrows. -/
@[simp]
lemma arrowOfAut_inj {V : C} (f : V ⟶ S)
    {a a' : Aut ((H.map f.op.toLoc).toFunctor.obj (objApp h (a := .mk (op S)) p))} :
    arrowOfAut h p f a = arrowOfAut h p f a' ↔ a = a' :=
  (arrowOfAut_injective h p f).eq_iff

/-- Every arrow of `isom h` from `f^* p` to itself is `arrowOfAut h p f a` for some `a`. -/
lemma exists_arrowOfAut_eq {V : C} (f : V ⟶ S) (r : IsomArrow h (op V))
    (hs : r.source = P.map f.op p) (ht : r.target = P.map f.op p) :
    ∃ a, arrowOfAut h p f a = r := by
  let b := objAppMapIso h hs.symm ≪≫ asIso r.hom ≪≫ objAppMapIso h ht
  refine ⟨.of ((objAppIso h f.op.toLoc p).symm ≪≫ b ≪≫ objAppIso h f.op.toLoc p),
    IsomArrow.ext_of_comp_objAppMap hs.symm ht.symm ?_⟩
  rw [arrowOfAut_hom]
  exact (congrArg (· ≫ objAppMap h ht.symm)
    (conj_conj_aux (objAppIso h f.op.toLoc p) b.hom)).trans
      (cancel_right_aux _ _ ((objAppMap_trans h ht ht.symm).trans (objAppMap_rfl h _)))

/-- **The arrows given by automorphisms compose as the automorphisms multiply**: the arrow given by
`b` followed by the arrow given by `a` is the arrow given by `a * b = b ≫ a`. -/
lemma c_arrowOfAut {V : C} (f : V ⟶ S)
    (a b : Aut ((H.map f.op.toLoc).toFunctor.obj (objApp h (a := .mk (op S)) p)))
    (e : (arrowOfAut h p f b).target = (arrowOfAut h p f a).source) :
    (isom h).c (U := op V) (arrowOfAut h p f b) (arrowOfAut h p f a) e =
      arrowOfAut h p f (a * b) :=
  (c_apply h _ _ e).trans (congrArg (IsomArrow.mk _ _)
    (conj_mul_aux (objAppIso h f.op.toLoc p) a.asIso.hom b.asIso.hom (objAppMap_rfl h _)))

/-- **Restriction of the arrows given by automorphisms**: the restriction along `g : V' ⟶ V` of
the arrow given by an automorphism `a` of `f^* (h p)` is the arrow given by the restriction of `a`
to an automorphism of `(g ≫ f)^* (h p)`. -/
lemma R_map_arrowOfAut {V V' : C} (f : V ⟶ S) (g : V' ⟶ V)
    (a : Aut ((H.map f.op.toLoc).toFunctor.obj (objApp h (a := .mk (op S)) p))) :
    (isom h).R.map g.op (arrowOfAut h p f a) = arrowOfAut h p (g ≫ f)
      ((H.automorphismPresheaf (objApp h (a := .mk (op S)) p)).map
        (Over.homMk g rfl : Over.mk (g ≫ f) ⟶ Over.mk f).op a) := by
  have hs : P.map g.op (P.map f.op p) = P.map (g ≫ f).op p := by simp
  have hc := objAppIso_comp_hom_comp_mapComp h f.op.toLoc g.op.toLoc p hs.symm
  rw [← mapComp'_eq_mapComp] at hc
  -- The restriction of the arrow is its conjugate by the comparisons along `g`, and the
  -- restriction of `a` is its conjugate by the composition comparison of `H`.
  refine IsomArrow.ext_of_comp_objAppMap hs hs ?_
  exact restrict_aux (H.map g.op.toLoc).toFunctor
    (objAppIso h f.op.toLoc p) (objAppIso h g.op.toLoc (P.map f.op p))
    (objAppIso h (g ≫ f).op.toLoc p)
    ((Cat.Hom.toNatIso (H.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc rfl)).app _)
    ((objAppMap_trans h hs hs.symm).trans (objAppMap_rfl h _))
    ((objAppMap_trans h hs.symm hs).trans (objAppMap_rfl h _)) hc a.asIso.hom
    (automorphismPresheaf_map_hom_eq_mapComp' _ _ _ _)

/-- The arrow given by the unit automorphism is the identity arrow of `f^* p`. -/
lemma arrowOfAut_one {V : C} (f : V ⟶ S) :
    arrowOfAut h p f 1 = (isom h).e.app (op V) (P.map f.op p) :=
  congrArg (IsomArrow.mk _ _)
    (conj_one_aux (objAppIso h f.op.toLoc p) (congrArg Iso.hom (Aut.one_asIso _)))

/-! ### The comparison morphism -/

/-- The morphism from the total presheaf `V ↦ Σ (f : V ⟶ S), Aut (f^* (h p))` of automorphisms of
the pullbacks of `h p` to the stabilizer of `isom h`, sending `(f, a)` to the arrow from `f^* p` to
itself given by `a`. -/
def stabilizerOfAut : Over.sigmaPresheaf
    (H.automorphismPresheaf (objApp h (a := .mk (op S)) p) ⋙ forget GrpCat) ⟶
      (isom h).stabilizerPresheaf where
  app T := ↾fun s ↦ stabilizerMk (arrowOfAut h p s.1 s.2) rfl
  naturality T T' g := by
    ext ⟨f, a⟩
    exact Subtype.ext (R_map_arrowOfAut h p f g.unop a).symm

/-- The arrow given by a section `(f, a)` is `arrowOfAut h p f a`. This is not a `simp` lemma
because `simp` first rewrites the type of the section with `Subfunctor.toFunctor_obj`. -/
lemma coe_stabilizerOfAut_app {T : Cᵒᵖ} (f : T.unop ⟶ S)
    (a : Aut ((H.map f.op.toLoc).toFunctor.obj (objApp h (a := .mk (op S)) p))) :
    Subtype.val ((stabilizerOfAut h p).app T ⟨f, a⟩) = arrowOfAut h p f a :=
  (rfl)

/-- The source of the arrow given by `(f, a)` is `f^* p`. -/
@[reassoc]
lemma stabilizerOfAut_comp_stabilizer_hom :
    stabilizerOfAut h p ≫ (isom h).stabilizer.hom =
      Over.sigmaPresheafFst _ ≫ yonedaEquiv.symm p := by
  ext T ⟨f, a⟩
  rfl

/-- `stabilizerOfAut h p` as a morphism over `P`. -/
private def stabilizerOfAutOver :
    (Over.map ((yonedaEquiv (F := (isom h).X)).symm p)).obj
      (Over.sigmaOver (H.automorphismPresheaf (objApp h (a := .mk (op S)) p) ⋙ forget GrpCat)) ⟶
        (isom h).stabilizer :=
  Over.homMk (stabilizerOfAut h p) (stabilizerOfAut_comp_stabilizer_hom h p)

/-- **The comparison of the automorphism group of `h p` with the stabilizer of `isom h` at `p`**:
the morphism over `h_S` from the total presheaf of automorphisms of the pullbacks of `h p` to the
base change along `p : h_S ⟶ P` of the stabilizer, sending `(f, a)` to the arrow from `f^* p` to
itself given by `a` (`autToStabilizer_left_fst`). -/
def autToStabilizer :
    Over.sigmaOver (H.automorphismPresheaf (objApp h (a := .mk (op S)) p) ⋙ forget GrpCat) ⟶
      (Over.pullback ((yonedaEquiv (F := (isom h).X)).symm p)).obj (isom h).stabilizer :=
  (Over.mapPullbackAdj ((yonedaEquiv (F := (isom h).X)).symm p)).homEquiv _ _
    (stabilizerOfAutOver h p)

/-- The first component of the comparison is `stabilizerOfAut h p`. -/
@[reassoc (attr := simp)]
lemma autToStabilizer_left_fst :
    (autToStabilizer h p).left ≫
        pullback.fst (isom h).stabilizer.hom ((yonedaEquiv (F := (isom h).X)).symm p) =
      stabilizerOfAut h p := by
  have e := Over.mapPullbackAdj_homEquiv_symm_left ((yonedaEquiv (F := (isom h).X)).symm p) _ _
    (autToStabilizer h p)
  rw [autToStabilizer, Equiv.symm_apply_apply] at e
  exact e.symm

/-- The second component of the comparison is the structure morphism to `h_S`. -/
@[reassoc (attr := simp)]
lemma autToStabilizer_left_snd :
    (autToStabilizer h p).left ≫
        pullback.snd (isom h).stabilizer.hom ((yonedaEquiv (F := (isom h).X)).symm p) =
      Over.sigmaPresheafFst _ :=
  Over.w (autToStabilizer h p)

/-- **The square of the comparison is cartesian**: the arrows from `f^* p` to itself are exactly
the arrows given by the automorphisms of `f^* (h p)`, each by a unique one. -/
theorem isPullback_stabilizerOfAut :
    IsPullback (stabilizerOfAut h p) (Over.sigmaPresheafFst _) (isom h).stabilizer.hom
      ((yonedaEquiv (F := (isom h).X)).symm p) := by
  refine IsPullback.iff_app.2 fun T ↦ (Limits.Types.isPullback_iff _ _ _ _).2
    ⟨congr($(stabilizerOfAut_comp_stabilizer_hom h p).app T), ?_, fun r f hr ↦ ?_⟩
  · rintro ⟨f, a⟩ ⟨f', a'⟩ ⟨e, rfl : f = f'⟩
    obtain rfl : a = a' := arrowOfAut_injective h p f (congrArg Subtype.val e)
    rfl
  · obtain ⟨a, ha⟩ := exists_arrowOfAut_eq h p f r.val hr ((s_app_eq_t_app r).symm.trans hr)
    exact ⟨⟨f, a⟩, Subtype.ext ha, rfl⟩

instance isIso_autToStabilizer : IsIso (autToStabilizer h p) := by
  have e := isPullback_stabilizerOfAut h p
  have e' : (Over.forget _).map (autToStabilizer h p) = e.isoPullback.hom :=
    -- both sides are the morphism to the fibre product with the same two components
    pullback.hom_ext ((autToStabilizer_left_fst h p).trans e.isoPullback_hom_fst.symm)
      ((autToStabilizer_left_snd h p).trans e.isoPullback_hom_snd.symm)
  have : IsIso ((Over.forget _).map (autToStabilizer h p)) := e' ▸ e.isoPullback.isIso_hom
  exact isIso_of_reflects_iso _ (Over.forget _)

section MonHom

variable {A : Over (yoneda.obj S)}

/-- Two points of the stabilizer are equal when their arrows agree on every section. -/
private lemma stabilizer_hom_ext {A' : Over (isom h).X} {a b : A' ⟶ (isom h).stabilizer}
    (e : ∀ (T : Cᵒᵖ) (t : A'.left.obj T),
      Subtype.val (a.left.app T t) = Subtype.val (b.left.app T t)) : a = b :=
  Over.OverMorphism.ext (NatTrans.ext (funext fun T ↦ by ext t; exact Subtype.ext (e T t)))

/-- The arrow given by the image of a point `x` of the automorphism group at a section `t` which
`x` sends to `(f, a)` is `arrowOfAut h p f a`. -/
private lemma coe_map_comp_stabilizerOfAutOver_app
    (x : A ⟶ Over.sigmaOver
      (H.automorphismPresheaf (objApp h (a := .mk (op S)) p) ⋙ forget GrpCat))
    {T : Cᵒᵖ} {t : A.left.obj T} {f : T.unop ⟶ S}
    {a : Aut ((H.map f.op.toLoc).toFunctor.obj (objApp h (a := .mk (op S)) p))}
    (hx : x.left.app T t = ⟨f, a⟩) :
    Subtype.val (((Over.map ((yonedaEquiv (F := (isom h).X)).symm p)).map x ≫
      stabilizerOfAutOver h p).left.app T t) = arrowOfAut h p f a := by
  rw [Over.comp_left, Over.map_map_left, NatTrans.comp_app, ConcreteCategory.comp_apply, hx]
  rfl

private lemma map_one_comp_stabilizerOfAutOver :
    (Over.map ((yonedaEquiv (F := (isom h).X)).symm p)).map
        (1 : A ⟶ Over.sigmaOver (H.automorphismPresheaf (objApp h (a := .mk (op S)) p) ⋙
          forget GrpCat)) ≫ stabilizerOfAutOver h p = 1 :=
  stabilizer_hom_ext h fun T t ↦
    (coe_map_comp_stabilizerOfAutOver_app h p _ (Over.sigmaOver_one_left_app T t)).trans
      ((arrowOfAut_one h p _).trans (coe_stabilizer_one_app t).symm)

private lemma map_mul_comp_stabilizerOfAutOver
    (x y : A ⟶ Over.sigmaOver (H.automorphismPresheaf (objApp h (a := .mk (op S)) p) ⋙
      forget GrpCat)) :
    (Over.map ((yonedaEquiv (F := (isom h).X)).symm p)).map (x * y) ≫ stabilizerOfAutOver h p =
      ((Over.map ((yonedaEquiv (F := (isom h).X)).symm p)).map x ≫ stabilizerOfAutOver h p) *
        ((Over.map ((yonedaEquiv (F := (isom h).X)).symm p)).map y ≫ stabilizerOfAutOver h p) :=
  stabilizer_hom_ext h fun T t ↦ by
    obtain ⟨a, ha⟩ := Over.exists_sigmaOver_left_app_eq x T t
    obtain ⟨b, hb⟩ := Over.exists_sigmaOver_left_app_eq y T t
    rw [coe_map_comp_stabilizerOfAutOver_app h p _
      (Over.sigmaOver_mul_left_app_of_eq x y T t ha hb), coe_stabilizer_mul_app]
    exact ((c_arrowOfAut h p _ a b rfl).symm.trans ((isom h).c_congr
      (coe_map_comp_stabilizerOfAutOver_app h p y hb).symm
      (coe_map_comp_stabilizerOfAutOver_app h p x ha).symm _))

end MonHom

/-- **The comparison is a homomorphism of group objects** over `h_S`. -/
instance isMonHom_autToStabilizer : IsMonHom (autToStabilizer h p) := by
  refine (isMonHom_iff_forall_one_comp_mul_comp _).2 fun A ↦ ⟨?_, fun x y ↦ ?_⟩ <;>
    apply ((Over.mapPullbackAdj ((yonedaEquiv (F := (isom h).X)).symm p)).homEquiv _ _).symm
      |>.injective
  · rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_symm_one,
      autToStabilizer, Equiv.symm_apply_apply, map_one_comp_stabilizerOfAutOver]
  · rw [Adjunction.homEquiv_symm_mul, Adjunction.homEquiv_naturality_left_symm,
      Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm,
      autToStabilizer, Equiv.symm_apply_apply, map_mul_comp_stabilizerOfAutOver]

/-- **The automorphism group of `h p` is the stabilizer of `isom h` at `p`**: the group object over
`h_S` of the presheaf of groups `(f : V ⟶ S) ↦ Aut (f^* (h p))` is isomorphic to the base change
along `p : h_S ⟶ P` of the stabilizer of the groupoid of isomorphisms of `h`. An automorphism `a`
of `f^* (h p)` corresponds to the arrow from `f^* p` to itself given by `a`. -/
def automorphismGrpIsoStabilizer :
    (Over.sigmaGrp S).obj (H.automorphismPresheaf (objApp h (a := .mk (op S)) p)) ≅
      Grp.mk ((Over.pullback ((yonedaEquiv (F := (isom h).X)).symm p)).obj
        (isom h).stabilizer) :=
  Grp.mkIso' (asIso (autToStabilizer h p))

/-- The morphism underlying `automorphismGrpIsoStabilizer h p` is `autToStabilizer h p`. -/
@[simp]
lemma automorphismGrpIsoStabilizer_hom_hom_hom :
    (automorphismGrpIsoStabilizer h p).hom.hom.hom = autToStabilizer h p :=
  (rfl)

end TauCeti.CategoryTheory.GroupoidObject.isom
