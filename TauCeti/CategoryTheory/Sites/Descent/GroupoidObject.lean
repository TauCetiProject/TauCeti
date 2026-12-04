/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import TauCeti.CategoryTheory.Sites.GroupoidObject

import TauCeti.CategoryTheory.Comma.Over.Basic
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# The prestack of a groupoid object in sheaves

A groupoid object `G = (X, R, s, t, e, c, i)` in presheaves of sets on `C` defines a `Cat`-valued
pseudofunctor on `LocallyDiscrete Cᵒᵖ`, `GroupoidObject.toPseudofunctor G`, whose fibre over `U`
is the groupoid `GroupoidObject.Fiber G U` with objects the sections of `X` over `U` and arrows
the sections of `R` over `U`, and whose pullback along `V ⟶ U` restricts sections. It comes from
the functor `GroupoidObject.fiberFunctor G : Cᵒᵖ ⥤ Cat`, so its comparison isomorphisms are given
by equalities of functors.

Its fibres are groupoids, and it is a prestack for a topology `J` whenever `R` is a sheaf, in
particular for a groupoid object in `J`-sheaves: for objects `x` and `y` over `S`, the presheaf of
morphisms from `x` to `y` on `Over S` sends `T ⟶ S` to the sections `r` of `R` over `T` with
`s r = x|_T` and `t r = y|_T`, the fibre of `(s, t) : R ⟶ X × X` over `(x, y)`. This is a sheaf
because `X` is separated if `R` is (`GroupoidObject.isSeparated_X`). The stackification of the
prestack is the quotient stack `[X/R]` (Stacks, Definition 78.20.1 (044Q), there for groupoids in
algebraic spaces).

The construction follows the discrete pseudofunctor `CategoryTheory.Pseudofunctor.ofPresheaf` of
a presheaf of types (`TauCeti.CategoryTheory.Sites.Descent.Discrete`), which is likewise the
pseudofunctor `Functor.toPseudofunctor'` of a functor to `Cat` built by restriction of sections;
there every arrow is an identity. For a group object of `C` acting on an object of `C`, the
prestack of the action is also available as `CategoryTheory.ModObj.actionCategory`
(`TauCeti.CategoryTheory.Sites.Descent.Action.Groupoid`). Here the groupoid, and in particular the
group in the action groupoid `CategoryTheory.Sheaf.MulActionSheaf.actionGroupoid`, consists of
sheaves that need not be representable. For the action groupoid, `homEquiv_toPseudofunctor_map` and
`homEquiv_pullHom` describe pullback of morphisms through the corresponding sections of the group.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.pullFunctor`: restriction of sections, a functor between
  groupoids of sections.
* `TauCeti.CategoryTheory.GroupoidObject.fiberFunctor`: the functor `U ↦ Fiber G U` to `Cat`.
* `TauCeti.CategoryTheory.GroupoidObject.toPseudofunctor`: the pseudofunctor of a groupoid
  object, with `isGroupoid_toPseudofunctor_obj`.
* `TauCeti.CategoryTheory.GroupoidObject.pullHom_arr`: pulling back a morphism restricts the
  underlying section of `R`.
* `TauCeti.CategoryTheory.GroupoidObject.presheafHomIso`: the presheaf of morphisms between two
  objects is the fibre of `(s, t)` over them.
* `TauCeti.CategoryTheory.GroupoidObject.isPrestack_toPseudofunctor`: the pseudofunctor of a
  groupoid object is a prestack if `R` is a sheaf.
* `CategoryTheory.Sheaf.MulActionSheaf.actionGroupoid.homEquiv_toPseudofunctor_map`,
  `CategoryTheory.Sheaf.MulActionSheaf.actionGroupoid.homEquiv_pullHom`: for the action groupoid of
  a sheaf of groups `G` acting on a sheaf of sets, pulling back a morphism restricts the section of
  `G` attached to it.

## References

* [Stacks Project, Definition 78.20.1](https://stacks.math.columbia.edu/tag/044Q)
-/

public section

universe w' w v u

open CategoryTheory Opposite Bicategory Pseudofunctor LocallyDiscreteOpToCat

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] (G : GroupoidObject.{w} C)

/-- Restriction of sections along `φ : U ⟶ V` in `Cᵒᵖ`, a functor from the groupoid of sections
over `U` to the groupoid of sections over `V`. -/
def pullFunctor {U V : Cᵒᵖ} (φ : U ⟶ V) : Fiber.{w'} G U ⥤ Fiber.{w'} G V where
  obj x := ⟨G.X.map φ x.as⟩
  map f := ⟨G.R.map φ f.arr, by rw [NatTrans.naturality_apply, f.s_arr],
    by rw [NatTrans.naturality_apply, f.t_arr]⟩
  map_id x := Fiber.hom_ext (NatTrans.naturality_apply G.e φ x.as).symm
  map_comp f g := Fiber.hom_ext (G.map_c φ f.arr g.arr _)

variable {G}

/-- Restriction of an object restricts the underlying section of `X`. -/
@[simp]
lemma pullFunctor_obj_as {U V : Cᵒᵖ} (φ : U ⟶ V) (x : Fiber.{w'} G U) :
    ((G.pullFunctor φ).obj x).as = G.X.map φ x.as :=
  (rfl)

/-- Restriction of a morphism restricts the underlying section of `R`. -/
@[simp]
lemma pullFunctor_map_arr {U V : Cᵒᵖ} (φ : U ⟶ V) {x y : Fiber.{w'} G U} (f : x ⟶ y) :
    ((G.pullFunctor φ).map f).arr = G.R.map φ f.arr :=
  (rfl)

variable (G)

/-- The functor `Cᵒᵖ ⥤ Cat` sending `U` to the groupoid of sections of `G` over `U`, with objects
lifted to the universe `max w w'`, and `φ` to the restriction functor. Its body is exposed
because its value at `U` is, by definition, `Fiber G U`, whose objects and morphisms are
sections of `X` and `R`. -/
@[expose]
def fiberFunctor : Cᵒᵖ ⥤ Cat.{w, max w w'} where
  obj U := Cat.of (Fiber.{w'} G U)
  map φ := (G.pullFunctor φ).toCatHom
  map_id U := by
    ext
    exact Fiber.functor_ext (by simp) (by simp)
  map_comp φ ψ := by
    ext
    exact Fiber.functor_ext (by simp) (by simp)

/-- The pseudofunctor of a groupoid object `G` in presheaves of sets: its fibre over `U` is the
groupoid of sections of `G` over `U`, with objects the sections of `X` and morphisms the sections
of `R`, lifted to the universe `max w w'`, and pullback along `f` restricts sections. On the big
site `Over S` of `S : Scheme.{u}`, with presheaves of sets in `Type u`, take
`w = u` and `w' = u + 1` to obtain values in `Cat.{u, u + 1}`. Its body is exposed for the same
reason as that of `fiberFunctor`. -/
@[expose]
def toPseudofunctor : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w w'} :=
  (fiberFunctor.{w'} G).toPseudofunctor'

/-- The fibres of the pseudofunctor of a groupoid object are groupoids. -/
instance isGroupoid_toPseudofunctor_obj (U : LocallyDiscrete Cᵒᵖ) :
    IsGroupoid ((toPseudofunctor.{w'} G).obj U) :=
  inferInstanceAs (IsGroupoid (Fiber.{w'} G U.as))

variable {G}

/-- The identity of an object of the pseudofunctor of `G` is the identity arrow `e x`. This is
`Fiber.id_arr` for the category structure of the fibres of `toPseudofunctor G`, which `simp`
does not identify syntactically with that of `Fiber G U`. -/
@[simp]
lemma toPseudofunctor_id_arr {U : LocallyDiscrete Cᵒᵖ} (x : (toPseudofunctor.{w'} G).obj U) :
    Fiber.Hom.arr (𝟙 x) = G.e.app U.as x.as :=
  (rfl)

/-- The composite of morphisms of the pseudofunctor of `G` is the composite `c φ ψ` of the
underlying arrows (`Fiber.comp_arr` for the fibres of `toPseudofunctor G`). -/
@[simp]
lemma toPseudofunctor_comp_arr {U : LocallyDiscrete Cᵒᵖ} {x y z : (toPseudofunctor.{w'} G).obj U}
    (φ : x ⟶ y) (ψ : y ⟶ z) :
    (φ ≫ ψ).arr = G.c φ.arr ψ.arr (φ.t_arr.trans ψ.s_arr.symm) :=
  (rfl)

/-- The morphism `eqToHom h` of the pseudofunctor of `G` is the identity arrow of its source
(`Fiber.eqToHom_arr` for the fibres of `toPseudofunctor G`). -/
@[simp]
lemma toPseudofunctor_eqToHom_arr {U : LocallyDiscrete Cᵒᵖ} {x y : (toPseudofunctor.{w'} G).obj U}
    (h : x = y) : (eqToHom h).arr = G.e.app U.as x.as :=
  Fiber.eqToHom_arr h

/-- The inverse of a morphism of the pseudofunctor of `G` is the inverse arrow `i φ`
(`Fiber.inv_arr` for the fibres of `toPseudofunctor G`). -/
@[simp]
lemma toPseudofunctor_inv_arr {U : LocallyDiscrete Cᵒᵖ} {x y : (toPseudofunctor.{w'} G).obj U}
    (φ : x ⟶ y) : (inv φ).arr = G.i.app U.as φ.arr :=
  Fiber.inv_arr φ

/-- Pulling back an object of the pseudofunctor of `G` restricts the underlying section of
`X`. -/
@[simp]
lemma toPseudofunctor_map_obj_as {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (x : (toPseudofunctor.{w'} G).obj U) :
    (((toPseudofunctor.{w'} G).map f).toFunctor.obj x).as = G.X.map f.as x.as :=
  (rfl)

/-- Pulling back a morphism of the pseudofunctor of `G` restricts the underlying section of
`R`. -/
@[simp]
lemma toPseudofunctor_map_map_arr {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    {x y : (toPseudofunctor.{w'} G).obj U} (φ : x ⟶ y) :
    (((toPseudofunctor.{w'} G).map f).toFunctor.map φ).arr = G.R.map f.as φ.arr :=
  (rfl)

/-- The unit comparison of the pseudofunctor of `G` is induced by preservation of identities
by `fiberFunctor`. -/
lemma toPseudofunctor_mapId (U : LocallyDiscrete Cᵒᵖ) :
    (toPseudofunctor.{w'} G).mapId U = eqToIso ((fiberFunctor.{w'} G).map_id U.as) :=
  Functor.toPseudofunctor'_mapId _ _

/-- The comparison isomorphisms of the pseudofunctor of `G` for composites are the ones given by
preservation of composites by `fiberFunctor`. -/
lemma toPseudofunctor_mapComp' {U V W : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W)
    (fg : U ⟶ W) (h : f ≫ g = fg) :
    (toPseudofunctor.{w'} G).mapComp' f g fg h =
      eqToIso (by subst h; exact (fiberFunctor.{w'} G).map_comp f.as g.as) := by
  subst h
  rw [mapComp'_eq_mapComp]
  exact Functor.toPseudofunctor'_mapComp _ _ _

/-- Pulling back a morphism `φ` between pullbacks of objects of the pseudofunctor of `G` along
`g` restricts the underlying section of `R`. -/
@[simp]
lemma pullHom_arr ⦃X₁ X₂ : C⦄ ⦃M₁ : (toPseudofunctor.{w'} G).obj (.mk (op X₁))⦄
    ⦃M₂ : (toPseudofunctor.{w'} G).obj (.mk (op X₂))⦄ ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
    (φ : ((toPseudofunctor.{w'} G).map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      ((toPseudofunctor.{w'} G).map f₂.op.toLoc).toFunctor.obj M₂) ⦃Y' : C⦄ (g : Y' ⟶ Y)
    (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    (pullHom φ g gf₁ gf₂ hgf₁ hgf₂).arr = G.R.map g.op φ.arr := by
  subst hgf₁ hgf₂
  have key {x y x' y' : Fiber.{w'} G (op Y')} (hx : x = x') (hy : y' = y) (ψ : x' ⟶ y') :
      (eqToHom hx ≫ ψ ≫ eqToHom hy).arr = ψ.arr := by simp
  exact (congrArg Fiber.Hom.arr
    (Functor.pullHom_toPseudofunctor'_eq (fiberFunctor.{w'} G) φ g)).trans (key _ _ _)

variable (G) in
/-- For sections `x` and `y` of the presheaf of objects of `G` over `S`, the subfunctor of the
restriction of the presheaf of arrows to `Over S` whose sections over `T ⟶ S` are the arrows from
`x|_T` to `y|_T`: the fibre of `(s, t) : R ⟶ X × X` over `(x, y)`. -/
def homSubfunctor {S : C} (x y : G.X.obj (op S)) :
    Subfunctor ((Over.forget S).op ⋙ G.R) where
  obj T := {r | G.s.app _ r = G.X.map T.unop.hom.op x ∧
    G.t.app _ r = G.X.map T.unop.hom.op y}
  map p r hr := by
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Functor.comp_map, Functor.op_map,
      Over.forget_map, NatTrans.naturality_apply] at hr ⊢
    rw [hr.1, hr.2]
    exact ⟨Over.map_left_op_map_hom_op G.X p.unop x, Over.map_left_op_map_hom_op G.X p.unop y⟩

/-- A section of `R` over `T ⟶ S` lies in `homSubfunctor G x y` iff it is an arrow from `x|_T` to
`y|_T`. -/
@[simp]
lemma mem_homSubfunctor_obj_iff {S : C} (x y : G.X.obj (op S)) {T : (Over S)ᵒᵖ}
    (r : G.R.obj (op T.unop.left)) :
    r ∈ (homSubfunctor G x y).obj T ↔ G.s.app _ r = G.X.map T.unop.hom.op x ∧
      G.t.app _ r = G.X.map T.unop.hom.op y :=
  Iff.rfl

/-- The presheaf of morphisms between two objects `x` and `y` of the pseudofunctor of `G` over
`S` is the fibre of `(s, t) : R ⟶ X × X` over `(x, y)`: a morphism from `x|_T` to `y|_T` is a
section of `R` over `T` from `x|_T` to `y|_T`. -/
def presheafHomIso {S : C} (x y : (toPseudofunctor.{w'} G).obj (.mk (op S))) :
    (toPseudofunctor.{w'} G).presheafHom x y ≅ (homSubfunctor G x.as y.as).toFunctor :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun φ := ⟨φ.arr, φ.s_arr, φ.t_arr⟩
      invFun r := ⟨r.val, r.property.1, r.property.2⟩
      left_inv _ := rfl
      right_inv _ := rfl })
    (fun p ↦ by
      ext φ
      exact Subtype.ext (pullHom_arr φ p.unop.left _ _ (Over.w p.unop) (Over.w p.unop)))

/-- The section of `R` attached to a morphism by `presheafHomIso` is its underlying arrow. This
and `presheafHomIso_inv_app_arr` are not `simp` lemmas: `simp` first rewrites the implicit types
`presheafHom_obj` and `Subfunctor.toFunctor_obj` of their left-hand sides, after which they no
longer match, so use them with `rw`. -/
lemma presheafHomIso_hom_app_coe {S : C} (x y : (toPseudofunctor.{w'} G).obj (.mk (op S)))
    (T : (Over S)ᵒᵖ) (φ : ((toPseudofunctor.{w'} G).presheafHom x y).obj T) :
    ((presheafHomIso x y).hom.app T φ).val = φ.arr :=
  (rfl)

/-- The morphism attached by the inverse of `presheafHomIso` to a section of `homSubfunctor` has
that section as its underlying arrow. -/
lemma presheafHomIso_inv_app_arr {S : C} (x y : (toPseudofunctor.{w'} G).obj (.mk (op S)))
    (T : (Over S)ᵒᵖ) (r : (homSubfunctor G x.as y.as).toFunctor.obj T) :
    ((presheafHomIso x y).inv.app T r).arr = r.val :=
  (rfl)

/-- The pseudofunctor of a groupoid object `(X, R)` is a prestack for `J` if `R` is a sheaf, in
particular for a groupoid object in `J`-sheaves of sets: the presheaves of morphisms are the fibres
of `(s, t) : R ⟶ X × X`, which are then sheaves because `X` is separated (`isSeparated_X`). -/
theorem isPrestack_toPseudofunctor {J : GrothendieckTopology C} (hR : Presieve.IsSheaf J G.R) :
    (toPseudofunctor.{w'} G).IsPrestack J where
  isSheaf {S} x y := by
    rw [isSheaf_iff_isSheaf_of_type]
    refine Presieve.isSheaf_iso (J.over S) (presheafHomIso x y).symm ?_
    have hR' : Presieve.IsSheaf (J.over S) ((Over.forget S).op ⋙ G.R) :=
      (isSheaf_iff_isSheaf_of_type _ _).1
        (Sheaf.over ⟨G.R, (isSheaf_iff_isSheaf_of_type _ _).2 hR⟩ S).property
    refine (Subfunctor.isSheaf_iff _ hR').2 fun T r hr ↦ ?_
    have hsep := isSeparated_X hR.isSeparated _ ((J.mem_over_iff _).1 hr)
    refine ⟨hsep.ext fun Y f hf ↦ ?_, hsep.ext fun Y f hf ↦ ?_⟩
    · exact (NatTrans.naturality_apply G.s f.op r).symm.trans
        (((Sieve.overEquiv_iff _ f).1 hf).1.trans
          (Over.map_left_op_map_hom_op G.X (Over.homMk f) x.as).symm)
    · exact (NatTrans.naturality_apply G.t f.op r).symm.trans
        (((Sieve.overEquiv_iff _ f).1 hf).2.trans
          (Over.map_left_op_map_hom_op G.X (Over.homMk f) y.as).symm)

end TauCeti.CategoryTheory.GroupoidObject

namespace CategoryTheory.Sheaf.MulActionSheaf.actionGroupoid

open TauCeti.CategoryTheory GroupoidObject Pseudofunctor.LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Sheaf J GrpCat.{w}}
  {X : MulActionSheaf G}

/-- The pseudofunctor of the action groupoid of a sheaf of groups acting on a sheaf of sets is a
prestack. -/
instance isPrestack_toPseudofunctor : (toPseudofunctor.{w'} X.actionGroupoid).IsPrestack J :=
  GroupoidObject.isPrestack_toPseudofunctor (isSheaf_R X)

/-- Restricting a morphism of the groupoid of sections of the action groupoid restricts the
corresponding section of the group. -/
@[simp]
lemma homEquiv_pullFunctor_map {U V : Cᵒᵖ} (f : U ⟶ V)
    {x y : Fiber.{w'} X.actionGroupoid U} (φ : x ⟶ y) :
    (homEquiv ((X.actionGroupoid.pullFunctor f).obj x)
      ((X.actionGroupoid.pullFunctor f).obj y) ((X.actionGroupoid.pullFunctor f).map φ) :
        G.obj.obj V) = G.obj.map f (homEquiv x y φ) := by
  rw [homEquiv_apply_coe, homEquiv_apply_coe, pullFunctor_map_arr, R_map_apply]

/-- In the fibres of the pseudofunctor of the action groupoid, the element of the group given by a
morphism is the first component of the underlying arrow (`homEquiv_apply_coe` for these fibres). -/
lemma homEquiv_toPseudofunctor_apply_coe {U : LocallyDiscrete Cᵒᵖ}
    {x y : (toPseudofunctor.{w'} X.actionGroupoid).obj U} (φ : x ⟶ y) :
    (homEquiv (U := U.as) x y φ : G.obj.obj U.as) = φ.arr.1 :=
  homEquiv_apply_coe (U := U.as) φ

/-- In the fibres of the pseudofunctor of the action groupoid, the identity of `x` corresponds to
the unit of the group (`homEquiv_id` for the category structure of these fibres, which `simp` does
not identify syntactically with that of `Fiber X.actionGroupoid U`). -/
@[simp]
lemma homEquiv_toPseudofunctor_id {U : LocallyDiscrete Cᵒᵖ}
    (x : (toPseudofunctor.{w'} X.actionGroupoid).obj U) :
    (homEquiv (U := U.as) x x (𝟙 x) : G.obj.obj U.as) = 1 :=
  homEquiv_id (U := U.as) x

/-- In the fibres of the pseudofunctor of the action groupoid, composition corresponds to
multiplication in the group, in the opposite order (`homEquiv_comp` for these fibres). -/
@[simp]
lemma homEquiv_toPseudofunctor_comp {U : LocallyDiscrete Cᵒᵖ}
    {x y z : (toPseudofunctor.{w'} X.actionGroupoid).obj U} (φ : x ⟶ y) (ψ : y ⟶ z) :
    (homEquiv (U := U.as) x z (φ ≫ ψ) : G.obj.obj U.as) =
      homEquiv (U := U.as) y z ψ * homEquiv (U := U.as) x y φ :=
  homEquiv_comp (U := U.as) φ ψ

/-- In the fibres of the pseudofunctor of the action groupoid, inverses correspond to inverses in
the group (`homEquiv_inv` for these fibres). -/
@[simp]
lemma homEquiv_toPseudofunctor_inv {U : LocallyDiscrete Cᵒᵖ}
    {x y : (toPseudofunctor.{w'} X.actionGroupoid).obj U} (φ : x ⟶ y) :
    (homEquiv (U := U.as) y x (inv (C := (toPseudofunctor.{w'} X.actionGroupoid).obj U) φ) :
      G.obj.obj U.as) = (homEquiv (U := U.as) x y φ : G.obj.obj U.as)⁻¹ :=
  homEquiv_inv (U := U.as) φ

/-- Pulling back a morphism of the pseudofunctor of the action groupoid restricts the
corresponding section of the group. -/
@[simp]
lemma homEquiv_toPseudofunctor_map {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    {x y : (toPseudofunctor.{w'} X.actionGroupoid).obj U} (φ : x ⟶ y) :
    (homEquiv (((toPseudofunctor.{w'} X.actionGroupoid).map f).toFunctor.obj x)
      (((toPseudofunctor.{w'} X.actionGroupoid).map f).toFunctor.obj y)
      (((toPseudofunctor.{w'} X.actionGroupoid).map f).toFunctor.map φ) :
        G.obj.obj V.as) = G.obj.map f.as (homEquiv (U := U.as) x y φ) :=
  homEquiv_pullFunctor_map f.as φ

/-- Pulling back, along `g`, a morphism between pullbacks of objects of the pseudofunctor of the
action groupoid restricts the corresponding section of the group along `g`. -/
@[simp]
lemma homEquiv_pullHom ⦃X₁ X₂ : C⦄
    ⦃M₁ : (toPseudofunctor.{w'} X.actionGroupoid).obj (.mk (op X₁))⦄
    ⦃M₂ : (toPseudofunctor.{w'} X.actionGroupoid).obj (.mk (op X₂))⦄
    ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
    (φ : ((toPseudofunctor.{w'} X.actionGroupoid).map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      ((toPseudofunctor.{w'} X.actionGroupoid).map f₂.op.toLoc).toFunctor.obj M₂)
    ⦃Y' : C⦄ (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁)
    (hgf₂ : g ≫ f₂ = gf₂) :
    (homEquiv (U := op Y') _ _ (pullHom φ g gf₁ gf₂ hgf₁ hgf₂) : G.obj.obj (op Y')) =
      G.obj.map g.op (homEquiv (U := op Y) _ _ φ) := by
  rw [homEquiv_toPseudofunctor_apply_coe, homEquiv_toPseudofunctor_apply_coe, pullHom_arr,
    R_map_apply]

end CategoryTheory.Sheaf.MulActionSheaf.actionGroupoid
