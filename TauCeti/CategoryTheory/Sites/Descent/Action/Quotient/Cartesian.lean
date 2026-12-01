/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.Basic

/-!
# The 2-fibre product of the projection to a quotient with itself

Let a group object `G` act on `X` in a cartesian monoidal category with a topology `J`, and let
`π : X ⟶ [X/G]` be the projection to the quotient. The isomorphisms between the points of two
maps `x, y : T ⟶ X` in `[X/G]` are the sections `g` of `G` with `g • x = y`
(`ModObj.actionQuotient.isoEquiv`). Hence an object of the fibre over `T` of the 2-fibre product
`X ×_{[X/G]} X`, a triple of `x`, `y` and an isomorphism `π x ≅ π y`, is a pair `(g, x)` of
sections of `G` and of `X` (`ModObj.actionQuotient.twoFiberProductObjEquiv`), and the fibre is the
discrete category on these pairs (`ModObj.actionQuotient.twoFiberProductFiberEquivalence`). This is
the fibre over `T` of the 2-cartesian square identifying `G × X` with `X ×_{[X/G]} X` (Stacks,
Lemma 78.22.2 (04M9), for the groupoid of the action). For `X` the terminal object it says that
`pt ×_{BG} pt` has fibre the discrete category on the sections of `G`
(`ModObj.actionQuotient.twoFiberProductFiberEquivalenceOfUnique`).

## References

* [Stacks Project, Lemma 78.22.2 (04M9)](https://stacks.math.columbia.edu/tag/04M9)
-/

public noncomputable section

open CategoryTheory Limits Opposite Bicategory
open scoped MonObj

namespace CategoryTheory.ModObj.actionQuotient

universe v u

open TauCeti.Stack

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  {G X : C} [GrpObj G] [ModObj G X] (J : GrothendieckTopology C)
  [(actionCategory G X).IsPrestack J] {T : C}

/-- The isomorphisms between the points of two maps `x, y : T ⟶ X` in `[X/G]` are the sections
`g` of the group object `G` with `g • x = y`. -/
def isoEquiv (x y : T ⟶ X) :
    (point J (G := G) x ≅ point J y) ≃ {g : T ⟶ G // g • x = y} where
  toFun e := homEquiv J x y e.hom
  invFun g :=
    { hom := (homEquiv J x y).symm g
      inv := (homEquiv J y x).symm ⟨g.val⁻¹, by
        obtain ⟨g, rfl⟩ := g
        rw [smul_smul, inv_mul_cancel, _root_.one_smul]⟩
      hom_inv_id := (homEquiv J x x).injective (Subtype.ext (by simp))
      inv_hom_id := (homEquiv J y y).injective (Subtype.ext (by simp)) }
  left_inv e := Iso.ext (by simp)
  right_inv g := by simp

@[simp]
theorem isoEquiv_apply (x y : T ⟶ X) (e : point J (G := G) x ≅ point J y) :
    isoEquiv J x y e = homEquiv J x y e.hom :=
  (rfl)

@[simp]
theorem isoEquiv_symm_apply_hom (x y : T ⟶ X) (g : {g : T ⟶ G // g • x = y}) :
    ((isoEquiv J x y).symm g).hom = (homEquiv J x y).symm g :=
  (rfl)

/-- The objects of the fibre over `T` of the discrete stack of `X` are the maps `T ⟶ X`. -/
abbrev discreteObjEquiv (T : C) :
    (Pseudofunctor.ofPresheaf.{max (v + 1) u} (yoneda.obj X)).obj (.mk (op T)) ≃ (T ⟶ X) :=
  Pseudofunctor.ofPresheaf.objEquiv (op T)

/-- The fibre over `T` of the 2-fibre product `X ×_{[X/G]} X` of the projection with itself. -/
abbrev TwoFiberProductFiber (T : C) :=
  twoFiberProduct.Fiber.{max u (v + 1), v} (π J (G := G) (X := X)) (π J) (op T)

/-- The isomorphisms between the images under `π` of two maps `x, y : T ⟶ X` are the sections
`g` of `G` with `g • x = y`. -/
def πIsoEquiv (x y : T ⟶ X) :
    (((π J (G := G) (X := X)).app (.mk (op T))).toFunctor.obj ((discreteObjEquiv T).symm x) ≅
      ((π J (G := G) (X := X)).app (.mk (op T))).toFunctor.obj ((discreteObjEquiv T).symm y)) ≃
        {g : T ⟶ G // g • x = y} :=
  (Iso.isoCongr (πAppIso J x) (πAppIso J y)).trans (isoEquiv J x y)

/-- The section of `G` labelling an object `(x, y, e)` of the fibre of `X ×_{[X/G]} X`: the
section `g` with `g • x = y` corresponding to `e`. -/
def twoFiberProductLabel (o : TwoFiberProductFiber J (G := G) (X := X) T) :
    {g : T ⟶ G // g • discreteObjEquiv T o.fst = discreteObjEquiv T o.snd} :=
  πIsoEquiv J _ _ o.iso

/-- An object of the fibre of `X ×_{[X/G]} X` is determined by its first component and its
label. -/
theorem twoFiberProduct_obj_ext {o o' : TwoFiberProductFiber J (G := G) (X := X) T}
    (h₁ : discreteObjEquiv T o.fst = discreteObjEquiv T o'.fst)
    (h₂ : (twoFiberProductLabel J o).val = (twoFiberProductLabel J o').val) : o = o' := by
  obtain ⟨⟨⟨x⟩⟩, ⟨⟨y⟩⟩, e⟩ := o
  obtain ⟨⟨⟨x'⟩⟩, ⟨⟨y'⟩⟩, e'⟩ := o'
  obtain rfl : x = x' := h₁
  have hy := (twoFiberProductLabel J (G := G) (X := X) (T := T) ⟨⟨⟨x⟩⟩, ⟨⟨y⟩⟩, e⟩).property
  have hy' := (twoFiberProductLabel J (G := G) (X := X) (T := T) ⟨⟨⟨x⟩⟩, ⟨⟨y'⟩⟩, e'⟩).property
  obtain rfl : y = y' :=
    hy.symm.trans ((congrArg (fun g : T ⟶ G ↦ g • (show T ⟶ X from x)) h₂).trans hy')
  obtain rfl : e = e' := (πIsoEquiv J x y).injective (Subtype.ext h₂)
  rfl

/-- The objects of the fibre over `T` of `X ×_{[X/G]} X` are the pairs `(g, x)` of sections of
`G` and of `X`: the object `(x, g • x, e)`, with `e` labelled by `g`, corresponds to `(g, x)`. -/
def twoFiberProductObjEquiv :
    TwoFiberProductFiber J (G := G) (X := X) T ≃ (T ⟶ G) × (T ⟶ X) where
  toFun o := ((twoFiberProductLabel J o).val, discreteObjEquiv T o.fst)
  invFun p := ⟨(discreteObjEquiv T).symm p.2, (discreteObjEquiv T).symm (p.1 • p.2),
    (πIsoEquiv J p.2 (p.1 • p.2)).symm ⟨p.1, rfl⟩⟩
  left_inv _ := twoFiberProduct_obj_ext J rfl
    (congrArg Subtype.val ((πIsoEquiv J _ _).apply_symm_apply _))
  right_inv p := Prod.ext (congrArg Subtype.val ((πIsoEquiv J p.2 (p.1 • p.2)).apply_symm_apply
    ⟨p.1, rfl⟩)) rfl

/-- The fibre over `T` of `X ×_{[X/G]} X` is a discrete category: a morphism `(x, y, e) ⟶
(x', y', e')` forces `x = x'` and `y = y'` in the discrete fibres of `X`, and then `e = e'`. -/
instance isDiscrete_twoFiberProductFiber :
    IsDiscrete (TwoFiberProductFiber J (G := G) (X := X) T) where
  subsingleton _ _ := ⟨fun _ _ ↦ CategoricalPullback.hom_ext (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)⟩
  eq_of_hom {o o'} φ := by
    obtain ⟨⟨⟨x⟩⟩, ⟨⟨y⟩⟩, e⟩ := o
    obtain ⟨⟨⟨x'⟩⟩, ⟨⟨y'⟩⟩, e'⟩ := o'
    obtain rfl : x = x' := Pseudofunctor.ofPresheaf.eq_of_hom φ.fst
    obtain rfl : y = y' := Pseudofunctor.ofPresheaf.eq_of_hom φ.snd
    have hw := φ.w
    rw [Subsingleton.elim φ.fst (𝟙 _), Subsingleton.elim φ.snd (𝟙 _)] at hw
    erw [Functor.map_id, Functor.map_id, Category.id_comp, Category.comp_id] at hw
    obtain rfl : e = e' := Iso.ext hw.symm
    rfl

/-- The fibre over `T` of `X ×_{[X/G]} X` is the discrete category on the pairs `(g, x)` of
sections of `G` and of `X`: the 2-fibre product is `G × X` over `T` (Stacks, Lemma 78.22.2
(04M9)). -/
def twoFiberProductFiberEquivalence :
    Discrete ((T ⟶ G) × (T ⟶ X)) ≌ TwoFiberProductFiber J (G := G) (X := X) T := by
  let e := twoFiberProductObjEquiv J (G := G) (X := X) (T := T)
  let F : Discrete ((T ⟶ G) × (T ⟶ X)) ⥤ TwoFiberProductFiber J (G := G) (X := X) T :=
    Discrete.functor e.symm
  have : F.Full := ⟨fun {_ _} f ↦ ⟨eqToHom (congrArg Discrete.mk
    (e.symm.injective (IsDiscrete.eq_of_hom f))), Subsingleton.elim _ _⟩⟩
  have : F.Faithful := ⟨fun {_ _} _ _ _ ↦ Subsingleton.elim _ _⟩
  have : F.EssSurj := ⟨fun o ↦ ⟨⟨e o⟩, ⟨eqToIso (e.symm_apply_apply o)⟩⟩⟩
  have : F.IsEquivalence := { }
  exact F.asEquivalence

/-- The equivalence `twoFiberProductFiberEquivalence` sends `(g, x)` to the object
`(x, g • x, e)` with `e` labelled by `g`. -/
@[simp]
theorem twoFiberProductFiberEquivalence_functor_obj (p : (T ⟶ G) × (T ⟶ X)) :
    (twoFiberProductFiberEquivalence J).functor.obj ⟨p⟩ =
      (twoFiberProductObjEquiv J (G := G) (X := X) (T := T)).symm p :=
  (rfl)

/-- **`pt ×_{BG} pt = G`, fibrewise.** When `X` has a unique map from `T`, for instance when `X`
is terminal, the fibre over `T` of `X ×_{[X/G]} X` is the discrete category on the sections of
`G`. -/
def twoFiberProductFiberEquivalenceOfUnique [Unique (T ⟶ X)] :
    Discrete (T ⟶ G) ≌ TwoFiberProductFiber J (G := G) (X := X) T :=
  (Discrete.equivalence (Equiv.prodUnique (T ⟶ G) (T ⟶ X)).symm).trans
    (twoFiberProductFiberEquivalence J)

end CategoryTheory.ModObj.actionQuotient
