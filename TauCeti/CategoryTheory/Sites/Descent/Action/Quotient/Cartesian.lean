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
(`ModObj.actionQuotient.isoEquiv`); inverses have inverse labels (`homEquiv_inv`), and
`ModObj.actionQuotient.smulIso` is the isomorphism `point x ≅ point (g • x)` labelled by `g`.
Hence an object of the fibre over `T` of the 2-fibre product `X ×_{[X/G]} X`, a triple of `x`,
`y` and an isomorphism `π x ≅ π y`, is a pair `(g, x)` of sections of `G` and of `X`
(`ModObj.actionQuotient.twoFiberProductObjEquiv`), and the fibre is the discrete category on
these pairs (`ModObj.actionQuotient.twoFiberProductFiberEquivalence`). This is the fibre over `T`
of the 2-cartesian square identifying `G × X` with `X ×_{[X/G]} X` (Stacks, Lemma 78.22.2
(04M9), for the groupoid of the action). For `X` the terminal object it says that
`pt ×_{BG} pt` has fibre the discrete category on the sections of `G`
(`ModObj.actionQuotient.twoFiberProductFiberEquivalenceOfUnique`).

The morphisms between the images of two points under the projection are described in the same way,
compatibly with composition (`ModObj.actionQuotient.πHomEquiv`).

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
`g` of the group object `G` with `g • x = y`: the fibres of `[X/G]` are groupoids, so this is
`homEquiv` on the underlying morphisms. -/
def isoEquiv (x y : T ⟶ X) :
    (point J (G := G) x ≅ point J y) ≃ {g : T ⟶ G // g • x = y} :=
  letI := Groupoid.ofIsGroupoid (C := (actionQuotient G X J).obj (.mk (op T)))
  (Groupoid.isoEquivHom _ _).trans (homEquiv J x y)

@[simp]
theorem isoEquiv_apply (x y : T ⟶ X) (e : point J (G := G) x ≅ point J y) :
    isoEquiv J x y e = homEquiv J x y e.hom :=
  (rfl)

@[simp]
theorem isoEquiv_symm_apply_hom (x y : T ⟶ X) (g : {g : T ⟶ G // g • x = y}) :
    ((isoEquiv J x y).symm g).hom = (homEquiv J x y).symm g :=
  (rfl)

/-- The inverse of an isomorphism between embedded points is labelled by the inverse label. -/
@[simp]
theorem homEquiv_inv {x y : T ⟶ X} (e : point J (G := G) x ≅ point J y) :
    (homEquiv J y x e.inv).val = (homEquiv J x y e.hom).val⁻¹ := by
  have h := homEquiv_comp J x y x e.hom e.inv
  rw [e.hom_inv_id, homEquiv_id] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- The isomorphism `point x ≅ point (g • x)` labelled by `g`. -/
def smulIso (g : T ⟶ G) (x : T ⟶ X) : point J (G := G) x ≅ point J (g • x) :=
  (isoEquiv J x (g • x)).symm ⟨g, rfl⟩

@[simp]
theorem homEquiv_smulIso_hom (g : T ⟶ G) (x : T ⟶ X) :
    (homEquiv J x (g • x) (smulIso J g x).hom).val = g := by
  rw [← isoEquiv_apply, smulIso, Equiv.apply_symm_apply]

theorem homEquiv_smulIso_inv (g : T ⟶ G) (x : T ⟶ X) :
    (homEquiv J (g • x) x (smulIso J g x).inv).val = g⁻¹ := by
  simp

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

@[simp]
theorem πIsoEquiv_apply (x y : T ⟶ X)
    (e : ((π J (G := G) (X := X)).app (.mk (op T))).toFunctor.obj ((discreteObjEquiv T).symm x) ≅
      ((π J (G := G) (X := X)).app (.mk (op T))).toFunctor.obj ((discreteObjEquiv T).symm y)) :
    πIsoEquiv J x y e = homEquiv J x y ((πAppIso J x).inv ≫ e.hom ≫ (πAppIso J y).hom) :=
  (rfl)

@[simp]
theorem πIsoEquiv_symm_apply_hom (x y : T ⟶ X) (g : {g : T ⟶ G // g • x = y}) :
    ((πIsoEquiv J x y).symm g).hom =
      (πAppIso J x).hom ≫ (homEquiv J x y).symm g ≫ (πAppIso J y).inv :=
  (rfl)

/-- The image of a point `x : T ⟶ X` in `[X/G]`. -/
abbrev πObj (x : T ⟶ X) : (actionQuotient G X J).obj (.mk (op T)) :=
  ((π J (G := G)).app (.mk (op T))).toFunctor.obj ((discreteObjEquiv T).symm x)

/-- The morphisms between the images of two points `x y : T ⟶ X` in `[X/G]` are the points `g` of
`G` with `g • x = y`. -/
def πHomEquiv (x y : T ⟶ X) :
    (πObj J (G := G) x ⟶ πObj J y) ≃ {g : T ⟶ G // g • x = y} :=
  ((πAppIso J x).homCongr (πAppIso J y)).trans (homEquiv J x y)

/-- On isomorphisms, `πHomEquiv` is `πIsoEquiv`. -/
lemma πHomEquiv_hom (x y : T ⟶ X) (e : πObj J (G := G) x ≅ πObj J y) :
    πHomEquiv J x y e.hom = πIsoEquiv J x y e :=
  (πIsoEquiv_apply J x y e).symm

/-- Composition corresponds to multiplication in the opposite order. -/
@[simp]
lemma πHomEquiv_comp {x y z : T ⟶ X} (φ : πObj J (G := G) x ⟶ πObj J y)
    (ψ : πObj J (G := G) y ⟶ πObj J z) :
    (πHomEquiv J x z (φ ≫ ψ)).val = (πHomEquiv J y z ψ).val * (πHomEquiv J x y φ).val := by
  simp only [πHomEquiv, Equiv.trans_apply, Iso.homCongr_apply, ← homEquiv_comp,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- Identities correspond to the unit. -/
@[simp]
lemma πHomEquiv_id (x : T ⟶ X) : (πHomEquiv J x x (𝟙 (πObj J (G := G) x))).val = 1 := by
  simp only [πHomEquiv, Equiv.trans_apply, Iso.homCongr_apply, Category.id_comp, Iso.inv_hom_id,
    homEquiv_id]

/-- The section of `G` labelling an object `(x, y, e)` of the fibre of `X ×_{[X/G]} X`: the
section `g` with `g • x = y` corresponding to `e`. -/
def twoFiberProductLabel (o : TwoFiberProductFiber J (G := G) (X := X) T) :
    {g : T ⟶ G // g • discreteObjEquiv T o.fst = discreteObjEquiv T o.snd} :=
  πIsoEquiv J _ _ o.iso

/-- The label of an object `(x, y, e)` is the label of `e` under `πIsoEquiv`. -/
theorem twoFiberProductLabel_apply (o : TwoFiberProductFiber J (G := G) (X := X) T) :
    twoFiberProductLabel J o = πIsoEquiv J _ _ o.iso :=
  (rfl)

/-- An object of the fibre of `X ×_{[X/G]} X` is determined by its first component and its
label. -/
theorem twoFiberProduct_obj_ext {o o' : TwoFiberProductFiber J (G := G) (X := X) T}
    (h₁ : discreteObjEquiv T o.fst = discreteObjEquiv T o'.fst)
    (h₂ : (twoFiberProductLabel J o).val = (twoFiberProductLabel J o').val) : o = o' := by
  have h₃ : discreteObjEquiv T o.snd = discreteObjEquiv T o'.snd := by
    rw [← (twoFiberProductLabel J o).property, ← (twoFiberProductLabel J o').property, h₂, h₁]
  obtain ⟨x, y, e⟩ := o
  obtain ⟨x', y', e'⟩ := o'
  obtain rfl := (discreteObjEquiv T).injective h₁
  obtain rfl := (discreteObjEquiv T).injective h₃
  obtain rfl := (πIsoEquiv J _ _).injective (Subtype.ext h₂)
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

@[simp]
theorem twoFiberProductObjEquiv_apply (o : TwoFiberProductFiber J (G := G) (X := X) T) :
    twoFiberProductObjEquiv J o = ((twoFiberProductLabel J o).val, discreteObjEquiv T o.fst) :=
  (rfl)

@[simp]
theorem discreteObjEquiv_twoFiberProductObjEquiv_symm_apply_fst (p : (T ⟶ G) × (T ⟶ X)) :
    discreteObjEquiv T ((twoFiberProductObjEquiv J (G := G) (X := X)).symm p).fst = p.2 :=
  (rfl)

@[simp]
theorem discreteObjEquiv_twoFiberProductObjEquiv_symm_apply_snd (p : (T ⟶ G) × (T ⟶ X)) :
    discreteObjEquiv T ((twoFiberProductObjEquiv J (G := G) (X := X)).symm p).snd = p.1 • p.2 :=
  (rfl)

@[simp]
theorem twoFiberProductLabel_twoFiberProductObjEquiv_symm_apply (p : (T ⟶ G) × (T ⟶ X)) :
    (twoFiberProductLabel J ((twoFiberProductObjEquiv J (G := G) (X := X)).symm p)).val = p.1 :=
  congrArg Subtype.val ((πIsoEquiv J p.2 (p.1 • p.2)).apply_symm_apply ⟨p.1, rfl⟩)

/-- The fibre over `T` of `X ×_{[X/G]} X` is the discrete category on the pairs `(g, x)` of
sections of `G` and of `X`: the 2-fibre product is `G × X` over `T` (Stacks, Lemma 78.22.2
(04M9)). -/
def twoFiberProductFiberEquivalence :
    Discrete ((T ⟶ G) × (T ⟶ X)) ≌ TwoFiberProductFiber J (G := G) (X := X) T :=
  IsDiscrete.equivalenceOfEquiv (twoFiberProductObjEquiv J).symm

/-- The equivalence `twoFiberProductFiberEquivalence` sends `(g, x)` to the object
`(x, g • x, e)` with `e` labelled by `g`. -/
@[simp]
theorem twoFiberProductFiberEquivalence_functor_obj (p : (T ⟶ G) × (T ⟶ X)) :
    (twoFiberProductFiberEquivalence J).functor.obj ⟨p⟩ =
      (twoFiberProductObjEquiv J (G := G) (X := X) (T := T)).symm p :=
  (rfl)

/-- The inverse of `twoFiberProductFiberEquivalence` sends an object `(x, y, e)` to the pair of
its label and `x`. -/
@[simp]
theorem twoFiberProductFiberEquivalence_inverse_obj
    (o : TwoFiberProductFiber J (G := G) (X := X) T) :
    (twoFiberProductFiberEquivalence J).inverse.obj o = ⟨twoFiberProductObjEquiv J o⟩ :=
  (rfl)

/-- **`pt ×_{BG} pt = G`, fibrewise.** When `X` has a unique map from `T`, for instance when `X`
is terminal, the fibre over `T` of `X ×_{[X/G]} X` is the discrete category on the sections of
`G`. -/
def twoFiberProductFiberEquivalenceOfUnique [Unique (T ⟶ X)] :
    Discrete (T ⟶ G) ≌ TwoFiberProductFiber J (G := G) (X := X) T :=
  (Discrete.equivalence (Equiv.prodUnique (T ⟶ G) (T ⟶ X)).symm).trans
    (twoFiberProductFiberEquivalence J)

/-- The equivalence `twoFiberProductFiberEquivalenceOfUnique` sends `g` to the object
`(x, g • x, e)` with `e` labelled by `g`, for the unique `x : T ⟶ X`. -/
@[simp]
theorem twoFiberProductFiberEquivalenceOfUnique_functor_obj [Unique (T ⟶ X)] (g : T ⟶ G) :
    (twoFiberProductFiberEquivalenceOfUnique J).functor.obj ⟨g⟩ =
      (twoFiberProductObjEquiv J (G := G) (X := X) (T := T)).symm (g, default) :=
  (rfl)

/-- The inverse of `twoFiberProductFiberEquivalenceOfUnique` sends an object `(x, y, e)` to its
label. -/
@[simp]
theorem twoFiberProductFiberEquivalenceOfUnique_inverse_obj [Unique (T ⟶ X)]
    (o : TwoFiberProductFiber J (G := G) (X := X) T) :
    (twoFiberProductFiberEquivalenceOfUnique J).inverse.obj o = ⟨(twoFiberProductLabel J o).val⟩ :=
  (rfl)

end CategoryTheory.ModObj.actionQuotient
