/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Descent
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.FlatObject
import TauCeti.AlgebraicGeometry.Descent.Morphism
import TauCeti.CategoryTheory.Yoneda

/-!
# The moduli problem of a family of schemes cartesian along flat arrows

Let `F : Ell/B ⥤ Sch` be a functor with natural morphisms `π V : F V ⟶ M` for `V = (E/M)` in
`Ell/B`. If the squares of `F f` and `f.base` are cartesian for all arrows `f`, the sections of the
morphisms `π V` form a moduli problem which is represented over `V` by `F V`
(`ModuliProblem.ofCartesianFamily`). This file treats families for which the squares are only known
to be cartesian when `f.base` is flat, such as the quotients `𝒫_{E/M}/H` of the representing schemes
of a moduli problem `𝒫` by a finite group `H`, whose formation commutes with flat base change but in
general not with arbitrary base change.

Such a family determines a moduli problem `𝒬` (`ModuliProblem.ofFamilyOverFlat`) through its values
on the objects `V` which are flat over `Ell/B` (`EllObj.IsFlat`). Its elements over `X` are the
natural families of points `s(f, a)` of `F V` with values in the base of `Y`, indexed by the pairs
of arrows `f : Y ⟶ X` and `a : Y ⟶ V` with `V` flat (`ModuliProblem.FamilyOverFlatSection`). They
have the following properties.

* If `X` has an arrow `a` to a flat object `V`, an element of `𝒬` over `X` is determined by its
  value at `a`, which can be any point of `F V` over `a` (`FamilyOverFlatSection.equivHom`). The
  proof compares two flat objects `V` and `V'` through their product, whose projections are flat.
  Hence `𝒬` is represented over `X` by the base change of `F V` (`ofFamilyOverFlatRepresentableBy`),
  and over a flat object `V` by `F V` itself (`ofFamilyOverFlatRepIso`).
* `𝒬` satisfies fpqc descent (`satisfiesFpqcDescent_ofFamilyOverFlat`).
* If `X` has an fpqc cover by an object with an arrow to a flat object `V` such that `F V` is affine
  over the base, then `𝒬` is represented over `X` by a scheme affine over the base
  (`exists_representableBy_fibre_ofFamilyOverFlat`). This follows by descent of affine schemes.

Katz and Mazur construct quotients of moduli problems by descent from the objects representing a
rigidifying moduli problem. Here all flat objects are used at once, so that the definition of `𝒬`
involves no choices.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 7.1.3.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}}

variable (F : EllObj B ⥤ Scheme.{u}) (π : ∀ X : EllObj B, F.obj X ⟶ X.base)

/-- Let `F` be a functor from `Ell/B` to schemes, with morphisms `π V : F V ⟶ M` for `V = (E/M)` in
`Ell/B`. A **section over `X`** of the family `F` assigns to every pair of arrows `f : Y ⟶ X` and
`a : Y ⟶ V`, with `V` flat over `Ell/B`, a point of `F V` with values in the base of `Y`, lying over
the morphism of bases of `a`, and compatibly with arrows `Z ⟶ Y` and `V ⟶ V'`. -/
structure FamilyOverFlatSection (X : EllObj B) : Type (u + 1) where
  /-- The point of `F V` assigned to `f` and `a`. -/
  app {Y V : EllObj B} (f : Y ⟶ X) (a : Y ⟶ V) (hV : V.IsFlat) : Y.base ⟶ F.obj V
  /-- The point assigned to `f` and `a` lies over the morphism of bases of `a`. -/
  app_over {Y V : EllObj B} (f : Y ⟶ X) (a : Y ⟶ V) (hV : V.IsFlat) :
    app f a hV ≫ π V = a.base
  /-- The points are compatible with arrows to `Y`. -/
  app_comp {Z Y V : EllObj B} (g : Z ⟶ Y) (f : Y ⟶ X) (a : Y ⟶ V) (hV : V.IsFlat) :
    app (g ≫ f) (g ≫ a) hV = g.base ≫ app f a hV
  /-- The points are compatible with arrows between flat objects. -/
  app_map {Y V V' : EllObj B} (f : Y ⟶ X) (a : Y ⟶ V) (v : V ⟶ V') (hV : V.IsFlat)
    (hV' : V'.IsFlat) : app f (a ≫ v) hV' = app f a hV ≫ F.map v

attribute [reassoc (attr := simp)] FamilyOverFlatSection.app_over

namespace FamilyOverFlatSection

variable {F π}

/-- The pull-back of a section along an arrow of `Ell/B`. -/
def pullback {X' X : EllObj B} (h : X' ⟶ X) (s : FamilyOverFlatSection F π X) :
    FamilyOverFlatSection F π X' where
  app f a hV := s.app (f ≫ h) a hV
  app_over f a hV := s.app_over _ a hV
  app_comp g f a hV := by rw [Category.assoc, s.app_comp]
  app_map f a v hV hV' := s.app_map _ a v hV hV'

/-- The value of a pull-back at `f` and `a` is the value of the section at `f ≫ h` and `a`. -/
@[simp]
theorem pullback_app {X' X Y V : EllObj B} (h : X' ⟶ X) (s : FamilyOverFlatSection F π X)
    (f : Y ⟶ X') (a : Y ⟶ V) (hV : V.IsFlat) : (s.pullback h).app f a hV = s.app (f ≫ h) a hV :=
  (rfl)

/-- The value of a pull-back at an identity arrow. -/
theorem pullback_app_id {X' X V : EllObj B} (h : X' ⟶ X) (s : FamilyOverFlatSection F π X)
    {a : X ⟶ V} {b : X' ⟶ V} (hb : h ≫ a = b) (hV : V.IsFlat) :
    (s.pullback h).app (𝟙 X') b hV = h.base ≫ s.app (𝟙 X) a hV := by
  rw [← s.app_comp, pullback_app, Category.id_comp, Category.comp_id, hb]

/-- Two sections with the same values are equal. -/
@[ext]
theorem ext {X : EllObj B} {s t : FamilyOverFlatSection F π X}
    (h : ∀ {Y V : EllObj B} (f : Y ⟶ X) (a : Y ⟶ V) (hV : V.IsFlat), s.app f a hV = t.app f a hV) :
    s = t := by
  cases s; cases t
  congr
  funext Y V f a hV
  exact h f a hV

variable (hF : ∀ ⦃X Y : EllObj B⦄ (f : X ⟶ Y) [Flat f.base],
    IsPullback (F.map f) (π X) (π Y) f.base)

include hF in
/-- If `F` is cartesian along flat arrows and `X` has an arrow `a` to a flat object `V`, a section
over `X` is determined by the single point of `F V` which it assigns to `a`. -/
theorem ext_of_app_id {X V : EllObj B} {s t : FamilyOverFlatSection F π X} (a : X ⟶ V)
    (hV : V.IsFlat) (h : s.app (𝟙 X) a hV = t.app (𝟙 X) a hV) : s = t := by
  ext Y V' f b hV'
  -- The point assigned to `f` and `b` comes from the point of `F (V × V')` assigned to `f` and
  -- `(f ≫ a, b)`, which is determined by its image in `F V`.
  have := hV'.hasBinaryProduct V
  have := hV'.flat_fst_base V
  have key (r : FamilyOverFlatSection F π X) :
      r.app f b hV' = r.app f (prod.lift (f ≫ a) b) (hV.prod hV') ≫ F.map prod.snd := by
    rw [← r.app_map _ _ _ _ hV', prod.lift_snd]
  have hfa (r : FamilyOverFlatSection F π X) :
      r.app f (prod.lift (f ≫ a) b) (hV.prod hV') ≫ F.map prod.fst =
        f.base ≫ r.app (𝟙 X) a hV := by
    rw [← r.app_map _ _ _ _ hV, prod.lift_fst, ← r.app_comp, Category.comp_id]
  rw [key, key]
  congr 1
  exact (hF (prod.fst : V ⨯ V' ⟶ V)).hom_ext (by rw [hfa, hfa, h]) (by rw [app_over, app_over])

variable (hπ : ∀ ⦃X Y : EllObj B⦄ (f : X ⟶ Y), F.map f ≫ π Y = π X ≫ f.base)

section OfHom

variable {X V : EllObj B} (a : X ⟶ V) (c : X.base ⟶ F.obj V) (hc : c ≫ π V = a.base)

/-- The point of `F (V × V')` with component `f.base ≫ c` in `F V`, over `(f ≫ a, b)`. -/
private noncomputable def liftProd {Y V' : EllObj B} (f : Y ⟶ X) (b : Y ⟶ V')
    [HasBinaryProduct V V'] [Flat (prod.fst : V ⨯ V' ⟶ V).base] : Y.base ⟶ F.obj (V ⨯ V') :=
  (hF prod.fst).lift (f.base ≫ c) (prod.lift (f ≫ a) b).base (by
    rw [Category.assoc, hc, ← EllObj.comp_base, ← EllObj.comp_base, prod.lift_fst])

@[reassoc]
private theorem liftProd_map_fst {Y V' : EllObj B} (f : Y ⟶ X) (b : Y ⟶ V')
    [HasBinaryProduct V V'] [Flat (prod.fst : V ⨯ V' ⟶ V).base] :
    liftProd hF a c hc f b ≫ F.map prod.fst = f.base ≫ c :=
  (hF prod.fst).lift_fst _ _ _

@[reassoc]
private theorem liftProd_over {Y V' : EllObj B} (f : Y ⟶ X) (b : Y ⟶ V')
    [HasBinaryProduct V V'] [Flat (prod.fst : V ⨯ V' ⟶ V).base] :
    liftProd hF a c hc f b ≫ π _ = (prod.lift (f ≫ a) b).base :=
  (hF prod.fst).lift_snd _ _ _

/-- The section over `X` with value `c` at an arrow `a : X ⟶ V` to a flat object
(`ofHom_app_id`). -/
noncomputable def ofHom : FamilyOverFlatSection F π X where
  app {_ V'} f b hV' :=
    haveI := hV'.hasBinaryProduct V
    haveI := hV'.flat_fst_base V
    liftProd hF a c hc f b ≫ F.map prod.snd
  app_over {_ V'} f b hV' := by
    have := hV'.hasBinaryProduct V
    have := hV'.flat_fst_base V
    rw [Category.assoc, hπ, liftProd_over_assoc, ← EllObj.comp_base, prod.lift_snd]
  app_comp {_ _ V'} g f b hV' := by
    have := hV'.hasBinaryProduct V
    have := hV'.flat_fst_base V
    rw [← Category.assoc]
    congr 1
    refine (hF (prod.fst : V ⨯ V' ⟶ V)).hom_ext ?_ ?_
    · rw [Category.assoc, liftProd_map_fst, liftProd_map_fst, EllObj.comp_base, Category.assoc]
    · rw [Category.assoc, liftProd_over, liftProd_over, ← EllObj.comp_base]
      exact congrArg EllObj.Hom.base (prod.hom_ext (by simp) (by simp))
  app_map {_ V' V''} f b v hV' hV'' := by
    have := hV'.hasBinaryProduct V
    have := hV'.flat_fst_base V
    have := hV''.hasBinaryProduct V
    have := hV''.flat_fst_base V
    let w : V ⨯ V' ⟶ V ⨯ V'' := prod.lift prod.fst (prod.snd ≫ v)
    have h : liftProd hF a c hc f (b ≫ v) = liftProd hF a c hc f b ≫ F.map w := by
      refine (hF (prod.fst : V ⨯ V'' ⟶ V)).hom_ext ?_ ?_
      · rw [Category.assoc, ← F.map_comp, prod.lift_fst, liftProd_map_fst, liftProd_map_fst]
      · rw [Category.assoc, hπ, liftProd_over_assoc, liftProd_over, ← EllObj.comp_base]
        exact congrArg EllObj.Hom.base (prod.hom_ext (by simp [w]) (by simp [w]))
    rw [h, Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp, prod.lift_snd]

/-- The section `ofHom hF hπ a c hc` has value `c` at `a`. -/
@[simp]
theorem ofHom_app_id (hV : V.IsFlat) : (ofHom hF hπ a c hc).app (𝟙 X) a hV = c := by
  have := hV.hasBinaryProduct V
  have := hV.flat_fst_base V
  have h : liftProd hF a c hc (𝟙 X) a = c ≫ F.map (prod.lift (𝟙 V) (𝟙 V)) := by
    refine (hF (prod.fst : V ⨯ V ⟶ V)).hom_ext ?_ ?_
    · rw [liftProd_map_fst, Category.assoc, ← F.map_comp, prod.lift_fst]
      simp
    · rw [liftProd_over, Category.assoc, hπ, reassoc_of% hc, ← EllObj.comp_base]
      exact congrArg EllObj.Hom.base (prod.hom_ext (by simp) (by simp))
  -- the values of `ofHom` are given by `liftProd` by definition
  change liftProd hF a c hc (𝟙 X) a ≫ _ = c
  rw [h, Category.assoc, ← F.map_comp, prod.lift_snd, F.map_id, Category.comp_id]

end OfHom

/-- **Sections over an object with an arrow to a flat object.** If `π` is natural, `F`
is cartesian along flat arrows and `a : X ⟶ V` is an arrow to a flat object, the sections over `X`
are the points of `F V` over the morphism of bases of `a`. -/
noncomputable def equivHom {X V : EllObj B} (a : X ⟶ V) (hV : V.IsFlat) :
    FamilyOverFlatSection F π X ≃ {c : X.base ⟶ F.obj V // c ≫ π V = a.base} where
  toFun s := ⟨s.app (𝟙 X) a hV, s.app_over _ _ _⟩
  invFun c := ofHom hF hπ a c.val c.property
  left_inv _ := ext_of_app_id hF a hV (ofHom_app_id hF hπ _ _ _ hV)
  right_inv _ := Subtype.ext (ofHom_app_id hF hπ _ _ _ hV)

/-- The point corresponding to a section is its value at `a`. -/
@[simp]
theorem coe_equivHom {X V : EllObj B} (a : X ⟶ V) (hV : V.IsFlat)
    (s : FamilyOverFlatSection F π X) :
    (equivHom hF hπ a hV s).val = s.app (𝟙 X) a hV :=
  (rfl)

/-- The section corresponding to a point `c` is `ofHom hF hπ a c`. -/
@[simp]
theorem equivHom_symm_apply {X V : EllObj B} (a : X ⟶ V) (hV : V.IsFlat)
    (c : {c : X.base ⟶ F.obj V // c ≫ π V = a.base}) :
    (equivHom hF hπ a hV).symm c = ofHom hF hπ a c.val c.property :=
  (rfl)

end FamilyOverFlatSection

/-- The **moduli problem of a family of schemes over flat objects**: its value on `X` is the type of
sections `FamilyOverFlatSection F π X`, which pull back along arrows of `Ell/B`. -/
def ofFamilyOverFlat : ModuliProblem B where
  obj X := FamilyOverFlatSection F π X.unop
  map h := TypeCat.ofHom (FamilyOverFlatSection.pullback h.unop)
  map_id X := by ext s : 3; exact FamilyOverFlatSection.ext (by simp)
  map_comp f g := by ext s : 3; exact FamilyOverFlatSection.ext (by simp)

/-- The elements over `X` of the moduli problem of a family are its sections over `X`. -/
noncomputable def ofFamilyOverFlatEquiv (X : EllObj B) :
    (ofFamilyOverFlat F π).obj (op X) ≃ FamilyOverFlatSection F π X :=
  Equiv.refl _

variable {F π}

/-- Restriction in the moduli problem of a family is pull-back of sections. -/
@[simp]
theorem ofFamilyOverFlatEquiv_map {X Y : EllObj B} (f : X ⟶ Y)
    (s : (ofFamilyOverFlat F π).obj (op Y)) :
    ofFamilyOverFlatEquiv F π X ((ofFamilyOverFlat F π).map f.op s) =
      (ofFamilyOverFlatEquiv F π Y s).pullback f :=
  (rfl)

/-- A natural assignment of sections to the elements of a moduli problem `𝒫` is a morphism from `𝒫`
to the moduli problem of the family. -/
noncomputable def ofFamilyOverFlatLift {P : ModuliProblem B}
    (s : ∀ X : EllObj B, P.obj (op X) → FamilyOverFlatSection F π X)
    (hs : ∀ ⦃X Y : EllObj B⦄ (f : X ⟶ Y) (α : P.obj (op Y)),
      s X (P.map f.op α) = (s Y α).pullback f) : P ⟶ ofFamilyOverFlat F π where
  app X := TypeCat.ofHom fun α ↦ (ofFamilyOverFlatEquiv F π X.unop).symm (s X.unop α)
  naturality X Y f := by
    ext α
    refine (ofFamilyOverFlatEquiv F π Y.unop).injective ?_
    -- both sides are given by `s` by definition of `TypeCat.ofHom` and `ofFamilyOverFlatEquiv`
    exact hs f.unop α

/-- The section given by `ofFamilyOverFlatLift s hs` at `α` is `s α`. -/
@[simp]
theorem ofFamilyOverFlatEquiv_ofFamilyOverFlatLift_app {P : ModuliProblem B}
    (s : ∀ X : EllObj B, P.obj (op X) → FamilyOverFlatSection F π X)
    (hs : ∀ ⦃X Y : EllObj B⦄ (f : X ⟶ Y) (α : P.obj (op Y)),
      s X (P.map f.op α) = (s Y α).pullback f) {X : EllObj B} (α : P.obj (op X)) :
    ofFamilyOverFlatEquiv F π X ((ofFamilyOverFlatLift s hs).app (op X) α) = s X α :=
  (rfl)

section Representable

variable (hF : ∀ ⦃X Y : EllObj B⦄ (f : X ⟶ Y) [Flat f.base],
    IsPullback (F.map f) (π X) (π Y) f.base)
  (hπ : ∀ ⦃X Y : EllObj B⦄ (f : X ⟶ Y), F.map f ≫ π Y = π X ≫ f.base)

/-- If `Z` is the base change of `F V` along `a : X ⟶ V`, the points of `Z` over the base of `X` are
the points of `F V` over the composite of `a` with the projection of the base change of `X`. -/
-- The base of `X.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`; this
-- identification is used in the proofs below.
private noncomputable def pointsEquiv {X V : EllObj B} {a : X ⟶ V} {Z : Over X.base}
    {r : Z.left ⟶ F.obj V} (hr : IsPullback r Z.hom (π V) a.base) (T : Over X.base) :
    (T ⟶ Z) ≃ {c : (X.baseChangeFunctor.obj T).base ⟶ F.obj V //
      c ≫ π V = (X.baseChangeFunctorHom T ≫ a).base} where
  toFun t := ⟨t.left ≫ r, by
    rw [EllObj.comp_base, EllObj.baseChangeFunctorHom_base, ← Over.w t]
    exact (Category.assoc _ _ _).trans ((congrArg (t.left ≫ ·) hr.w).trans
      (Category.assoc _ _ _).symm)⟩
  invFun c := Over.homMk (hr.lift c.val T.hom (c.property.trans <|
    (EllObj.comp_base _ _).trans (congrArg (· ≫ a.base) (EllObj.baseChangeFunctorHom_base T))))
    (hr.lift_snd _ _ _)
  left_inv t := Over.OverMorphism.ext (hr.hom_ext (hr.lift_fst _ _ _)
    ((hr.lift_snd _ _ _).trans (Over.w t).symm))
  right_inv c := Subtype.ext (hr.lift_fst _ _ _)

/-- **Representability over an object with an arrow to a flat object.** If `π` is natural,
`F` is cartesian along flat arrows and `a : X ⟶ V` is an arrow to a flat object, the fibre over `X`
of the moduli problem of the family is represented by the base change of `F V` along the morphism of
bases of `a`. -/
noncomputable def ofFamilyOverFlatRepresentableBy {X V : EllObj B} (hV : V.IsFlat) {a : X ⟶ V}
    {Z : Over X.base} {r : Z.left ⟶ F.obj V} (hr : IsPullback r Z.hom (π V) a.base) :
    ((ofFamilyOverFlat F π).fibre X).RepresentableBy Z where
  homEquiv {T} := (pointsEquiv hr T).trans <|
    (FamilyOverFlatSection.equivHom hF hπ (X.baseChangeFunctorHom T ≫ a) hV).symm.trans
      (ofFamilyOverFlatEquiv F π (X.baseChangeFunctor.obj T)).symm
  homEquiv_comp {T T'} g t := by
    -- By definition, `homEquiv t` is the section `ofHom` with value `t.left ≫ r`, and restriction
    -- along `g` is the pull-back of sections along `X.baseChangeFunctor.map g`, with base `g.left`.
    refine (ofFamilyOverFlatEquiv F π (X.baseChangeFunctor.obj T)).injective
      (FamilyOverFlatSection.ext_of_app_id hF (X.baseChangeFunctorHom T ≫ a) hV ?_)
    refine (FamilyOverFlatSection.ofHom_app_id hF hπ _ _ _ hV).trans ?_
    refine .trans ?_ (FamilyOverFlatSection.pullback_app_id (X.baseChangeFunctor.map g) _
      (EllObj.baseChangeFunctor_map_baseChangeFunctorHom_assoc g a) hV).symm
    refine .trans ?_
      (congrArg (g.left ≫ ·) (FamilyOverFlatSection.ofHom_app_id hF hπ _ _ _ hV)).symm
    exact Category.assoc _ _ _

/-- The section classified by a point `t` of the base change of `F V` has value the image of `t` in
`F V`. -/
theorem ofFamilyOverFlatRepresentableBy_homEquiv {X V : EllObj B} (hV : V.IsFlat) {a : X ⟶ V}
    {Z : Over X.base} {r : Z.left ⟶ F.obj V} (hr : IsPullback r Z.hom (π V) a.base)
    {T : Over X.base} (t : T ⟶ Z) :
    (ofFamilyOverFlatEquiv F π (X.baseChangeFunctor.obj T)
      ((ofFamilyOverFlatRepresentableBy hF hπ hV hr).homEquiv t)).app (𝟙 _)
        (X.baseChangeFunctorHom T ≫ a) hV = t.left ≫ r :=
  -- the section classified by `t` is `ofHom` with value `t.left ≫ r` by definition
  FamilyOverFlatSection.ofHom_app_id hF hπ _ _ _ _

private theorem isPullback_id_self (V : EllObj B) :
    IsPullback (𝟙 (F.obj V)) (Over.mk (π V)).hom (π V) (EllObj.Hom.base (𝟙 V)) :=
  EllObj.id_base V ▸ IsPullback.id_horiz (π V)

/-- **Over a flat object `V` the moduli problem of the family is represented by `F V`**: every
scheme representing its fibre over `V` is identified with `F V`. -/
noncomputable def ofFamilyOverFlatRepIso (D : (ofFamilyOverFlat F π).RelRepData) {V : EllObj B}
    (hV : V.IsFlat) : D.rep V ≅ Over.mk (π V) :=
  ((ofFamilyOverFlatRepresentableBy hF hπ hV (isPullback_id_self V)).uniqueUpToIso
    (D.representableBy V)).symm

/-- The identification `ofFamilyOverFlatRepIso` sends the point classifying a section to the value
of the section. -/
theorem comp_ofFamilyOverFlatRepIso_hom_left (D : (ofFamilyOverFlat F π).RelRepData) {V : EllObj B}
    (hV : V.IsFlat) {T : Over V.base} (t : T ⟶ D.rep V) :
    t.left ≫ (ofFamilyOverFlatRepIso hF hπ D hV).hom.left =
      (ofFamilyOverFlatEquiv F π (V.baseChangeFunctor.obj T) ((D.representableBy V).homEquiv t)).app
        (𝟙 _) (V.baseChangeFunctorHom T) hV := by
  have h := ofFamilyOverFlatRepresentableBy_homEquiv hF hπ hV (isPullback_id_self V)
    (t ≫ (ofFamilyOverFlatRepIso hF hπ D hV).hom)
  rw [Category.comp_id, Over.comp_left] at h
  -- the target of `(ofFamilyOverFlatRepIso hF hπ D hV).hom.left` is `F.obj V` by definition of
  -- `Over.mk`
  replace h := h.trans (Category.comp_id _)
  -- `ofFamilyOverFlatRepIso` is by definition the inverse of the comparison `uniqueUpToIso`
  exact h.symm.trans <|
    congrArg (fun s ↦ (ofFamilyOverFlatEquiv F π (V.baseChangeFunctor.obj T) s).app (𝟙 _)
      (V.baseChangeFunctorHom T) hV)
      (Functor.RepresentableBy.homEquiv_comp_uniqueUpToIso_inv _ (D.representableBy V) t)

/-- The identifications `ofFamilyOverFlatRepIso` are compatible with arrows between flat objects:
the morphism of representing schemes induced by `v : V ⟶ V'` corresponds to `F v`. -/
@[reassoc]
theorem repBaseChange_comp_ofFamilyOverFlatRepIso_hom_left
    (D : (ofFamilyOverFlat F π).RelRepData) {V V' : EllObj B} (hV : V.IsFlat) (hV' : V'.IsFlat)
    (v : V ⟶ V') :
    D.repBaseChange v ≫ (ofFamilyOverFlatRepIso hF hπ D hV').hom.left =
      (ofFamilyOverFlatRepIso hF hπ D hV).hom.left ≫ F.map v := by
  have key {W : EllObj B} (hW : W.IsFlat) : (ofFamilyOverFlatRepIso hF hπ D hW).hom.left =
      (ofFamilyOverFlatEquiv F π _ (D.universal W)).app (𝟙 _) (W.baseChangeFunctorHom (D.rep W))
        hW := by
    rw [← RelRepData.representableBy_homEquiv_id, ← comp_ofFamilyOverFlatRepIso_hom_left hF hπ]
    rw [Over.id_left, Category.id_comp]
  have h := FamilyOverFlatSection.pullback_app_id (D.universalMap v)
    (ofFamilyOverFlatEquiv F π _ (D.universal V')) (D.universalMap_comp_baseChangeFunctorHom v) hV'
  rw [← ofFamilyOverFlatEquiv_map, D.map_universalMap_universal,
    FamilyOverFlatSection.app_map _ _ _ _ hV] at h
  rw [key hV, key hV', RelRepData.repBaseChange_eq_universalMap_base]
  -- the base of `V.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`
  exact h.symm

end Representable

/-! ### Descent -/

/-- Descent of the value of a section at `g : Y ⟶ X` and `a : Y ⟶ V` along an fpqc arrow
`f : X' ⟶ X`: there is a unique point of `F V` with values in the base of `Y` which induces the
values of `s` over all `Z ⟶ Y` which lift to `X'`. -/
private theorem FamilyOverFlatSection.existsUnique_descent {X X' : EllObj B} (f : X' ⟶ X)
    [Surjective f.base] [Flat f.base] [QuasiCompact f.base] (s : FamilyOverFlatSection F π X')
    (hs : ∀ ⦃Z : EllObj B⦄ (k l : Z ⟶ X'), k ≫ f = l ≫ f → s.pullback k = s.pullback l)
    {Y V : EllObj B} (g : Y ⟶ X) (a : Y ⟶ V) (hV : V.IsFlat) :
    ∃! d : Y.base ⟶ F.obj V, ∀ ⦃Z : EllObj B⦄ (k : Z ⟶ Y) (l : Z ⟶ X'), k ≫ g = l ≫ f →
      k.base ≫ d = s.app l (k ≫ a) hV := by
  -- `p : Y' ⟶ Y` is the base change of `f` along `g`.
  obtain ⟨Y', p, g', hg', hsq⟩ := EllObj.exists_isPullback_base g f
  have : EffectiveEpi p.base := Scheme.effectiveEpi_of_isPullback_of_flat hsq
  have hd {T : Scheme.{u}} (z z' : T ⟶ Y'.base) (hz : z ≫ p.base = z' ≫ p.base) :
      z ≫ s.app g' (p ≫ a) hV = z' ≫ s.app g' (p ≫ a) hV := by
    obtain ⟨W, e, k, k', rfl, rfl, hk⟩ := EllObj.exists_comp_eq_comp p p z z' hz
    have h := congrArg (fun t ↦ t.app (𝟙 W) (k ≫ p ≫ a) hV) <|
      hs (k ≫ g') (k' ≫ g') (by simp [← hg', reassoc_of% hk])
    simp only [pullback_app, Category.id_comp] at h
    rw [Category.assoc, Category.assoc, ← s.app_comp, ← s.app_comp, h, reassoc_of% hk]
  refine ⟨EffectiveEpi.desc p.base (s.app g' (p ≫ a) hV) hd, fun Z k l hkl ↦ ?_, fun d hd' ↦ ?_⟩
  · have hb : k.base ≫ g.base = l.base ≫ f.base := by
      rw [← EllObj.comp_base, hkl, EllObj.comp_base]
    let m : Z ⟶ Y' := EllObj.Hom.lift p k (hsq.lift _ _ hb) (hsq.lift_fst _ _ _)
    have hm : m ≫ p = k := EllObj.Hom.lift_comp _ _ _ _
    have hml : m ≫ g' = l := by
      refine EllObj.hom_ext_of_comp f (by rw [Category.assoc, ← hg', reassoc_of% hm, hkl]) ?_
      rw [EllObj.comp_base, EllObj.Hom.lift_base, hsq.lift_snd]
    rw [← hm, EllObj.comp_base, Category.assoc, EffectiveEpi.fac, ← s.app_comp, hml, Category.assoc]
  · exact EffectiveEpi.uniq p.base _ hd d (hd' p g' hg')

/-- **The moduli problem of a family satisfies fpqc descent.** -/
theorem satisfiesFpqcDescent_ofFamilyOverFlat : (ofFamilyOverFlat F π).SatisfiesFpqcDescent where
  isSheafFor X' X f _ _ _ := by
    -- The values of a section are obtained by gluing morphisms to `F V` in the fpqc topology.
    rw [Presieve.isSheafFor_singleton]
    intro s hs
    choose d hd hdu using fun (Y V : EllObj B) (g : Y ⟶ X) (a : Y ⟶ V) (hV : V.IsFlat) ↦
      FamilyOverFlatSection.existsUnique_descent f (ofFamilyOverFlatEquiv F π X' s)
        (fun Z k l h ↦ by
          simpa only [ofFamilyOverFlatEquiv_map] using
            congrArg (ofFamilyOverFlatEquiv F π Z) (hs k l h))
        g a hV
    let t : FamilyOverFlatSection F π X :=
      { app {Y V} g a hV := d Y V g a hV
        app_over {Y V} g a hV := by
          obtain ⟨Y', p, g', hg', hsq⟩ := EllObj.exists_isPullback_base g f
          have : EffectiveEpi p.base := Scheme.effectiveEpi_of_isPullback_of_flat hsq
          rw [← cancel_epi p.base, reassoc_of% hd _ _ _ _ hV p g' hg',
            FamilyOverFlatSection.app_over, EllObj.comp_base]
        app_comp {Z Y V} h g a hV := by
          refine (hdu _ _ _ _ hV _ fun W k l hkl ↦ ?_).symm
          rw [← Category.assoc, ← EllObj.comp_base, hd _ _ _ _ hV (k ≫ h) l (by simpa using hkl),
            Category.assoc]
        app_map {Y V V'} g a v hV hV' := by
          refine (hdu _ _ _ _ hV' _ fun W k l hkl ↦ ?_).symm
          rw [reassoc_of% hd _ _ _ _ hV k l hkl, ← FamilyOverFlatSection.app_map _ _ _ _ _ hV',
            Category.assoc] }
    refine ⟨(ofFamilyOverFlatEquiv F π X).symm t, ?_, fun t' ht' ↦ ?_⟩
    · refine (ofFamilyOverFlatEquiv F π X').injective <| FamilyOverFlatSection.ext
        fun {Y V} g a hV ↦ ?_
      have := hd Y V (g ≫ f) a hV (𝟙 Y) g (Category.id_comp _)
      rw [EllObj.id_base, Category.id_comp, Category.id_comp] at this
      rw [ofFamilyOverFlatEquiv_map, FamilyOverFlatSection.pullback_app, Equiv.apply_symm_apply]
      exact this
    · refine (ofFamilyOverFlatEquiv F π X).injective <| FamilyOverFlatSection.ext
        fun {Y V} g a hV ↦ ?_
      refine hdu _ _ _ _ hV _ fun Z k l hkl ↦ ?_
      rw [← FamilyOverFlatSection.app_comp, hkl, ← ht', ofFamilyOverFlatEquiv_map,
        FamilyOverFlatSection.pullback_app]

/-- **Representability of the moduli problem of a family over an object covered by one with an arrow
to a flat object.** Let `π` be natural and let `F` be cartesian along flat arrows. Suppose that `X`
has an fpqc cover `f : X' ⟶ X` and `X'` an arrow to a flat object `V` such that `F V` is affine over
the base of `V`. Then the moduli problem of the family is represented over `X` by a scheme affine
over the base of `X`. -/
theorem exists_representableBy_fibre_ofFamilyOverFlat
    (hF : ∀ ⦃X Y : EllObj B⦄ (f : X ⟶ Y) [Flat f.base], IsPullback (F.map f) (π X) (π Y) f.base)
    (hπ : ∀ ⦃X Y : EllObj B⦄ (f : X ⟶ Y), F.map f ≫ π Y = π X ≫ f.base)
    {X X' V : EllObj B} (f : X' ⟶ X) [Surjective f.base] [Flat f.base] [QuasiCompact f.base]
    (a : X' ⟶ V) (hV : V.IsFlat) [IsAffineHom (π V)] :
    ∃ Z : Over X.base, IsAffineHom Z.hom ∧
      Nonempty (((ofFamilyOverFlat F π).fibre X).RepresentableBy Z) := by
  have hsq := IsPullback.of_hasPullback (π V) a.base
  have : IsAffineHom (Over.mk (pullback.snd (π V) a.base)).hom :=
    MorphismProperty.of_isPullback hsq ‹_›
  exact satisfiesFpqcDescent_ofFamilyOverFlat.exists_representableBy_fibre f
    (ofFamilyOverFlatRepresentableBy hF hπ hV (Z := Over.mk (pullback.snd (π V) a.base)) hsq)

end TauCeti.AlgebraicGeometry.ModuliProblem
