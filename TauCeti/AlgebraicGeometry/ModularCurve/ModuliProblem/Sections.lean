/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Rep

/-!
# The moduli problem of sections of a cartesian family of schemes

Let `F : Ell/B ⥤ Sch` be a functor with morphisms `π X : F X ⟶ S` for every object `X = (E/S)` of
`Ell/B`, such that the square of `F f` and `f.base` is cartesian for every arrow `f`. The sections
of `π X` pull back along arrows of `Ell/B`, and form a moduli problem over `Ell/B`
(`ModuliProblem.ofCartesianFamily`). It is relatively representable: its fibre over `X` is
represented by `F X` itself (`ModuliProblem.ofCartesianFamilyRelRepData`), and the morphism of
representing schemes induced by an arrow `f` is `F f`
(`ModuliProblem.ofCartesianFamilyRelRepData_repBaseChange`).

This constructs a relatively representable moduli problem from its representing schemes, given
compatibly with base change; it is used for quotients of moduli problems by free group actions in
`TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.Free`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.ofCartesianFamily`: the moduli problem of sections.
* `TauCeti.AlgebraicGeometry.ModuliProblem.ofCartesianFamilyEquiv`: its elements are the sections
  of `π X`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.ofCartesianFamilyRelRepData`: it is relatively
  representable, by the schemes `F X`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Chapter 4.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {F : EllObj B ⥤ Scheme.{u}} {π : ∀ X : EllObj B, F.obj X ⟶ X.base}
  (hπ : ∀ ⦃X Y : EllObj B⦄ (f : X ⟶ Y), IsPullback (F.map f) (π X) (π Y) f.base)

/-- The section of `π X` with component `a : S ⟶ F Y`, for an arrow `f : X ⟶ Y` and a morphism `a`
over `f.base`. -/
private noncomputable def sectionLift {X Y : EllObj B} (f : X ⟶ Y) (a : X.base ⟶ F.obj Y)
    (ha : a ≫ π Y = f.base) : {s : X.base ⟶ F.obj X // s ≫ π X = 𝟙 X.base} :=
  ⟨(hπ f).lift a (𝟙 _) (by simp [ha]), (hπ f).lift_snd _ _ _⟩

@[reassoc]
private theorem sectionLift_comp_map {X Y : EllObj B} (f : X ⟶ Y) (a : X.base ⟶ F.obj Y)
    (ha : a ≫ π Y = f.base) : (sectionLift hπ f a ha).val ≫ F.map f = a :=
  (hπ f).lift_fst _ _ _

/-- The pull-back of a section of `π Y` along an arrow `f : X ⟶ Y`. -/
private noncomputable def pullbackSection {X Y : EllObj B} (f : X ⟶ Y)
    (s : {s : Y.base ⟶ F.obj Y // s ≫ π Y = 𝟙 Y.base}) :
    {s : X.base ⟶ F.obj X // s ≫ π X = 𝟙 X.base} :=
  sectionLift hπ f (f.base ≫ s.val) (by simp [s.property])

@[reassoc]
private theorem pullbackSection_comp_map {X Y : EllObj B} (f : X ⟶ Y)
    (s : {s : Y.base ⟶ F.obj Y // s ≫ π Y = 𝟙 Y.base}) :
    (pullbackSection hπ f s).val ≫ F.map f = f.base ≫ s.val :=
  sectionLift_comp_map hπ f _ _

include hπ in
/-- A section of `π X` is determined by its composite with `F.map f`. -/
private theorem section_ext {X Y : EllObj B} (f : X ⟶ Y)
    {s t : {s : X.base ⟶ F.obj X // s ≫ π X = 𝟙 X.base}}
    (h : s.val ≫ F.map f = t.val ≫ F.map f) : s = t :=
  Subtype.ext ((hπ f).hom_ext h (s.property.trans t.property.symm))

/-- The **moduli problem of sections** of a family of morphisms `π X : F X ⟶ S`, for `X = (E/S)` in
`Ell/B`, compatible with base change: its value on `X` is the set of sections of `π X`
(`ofCartesianFamilyEquiv`), which pull back along arrows of `Ell/B`
(`ofCartesianFamilyEquiv_map_comp_map`). -/
noncomputable def ofCartesianFamily : ModuliProblem B where
  obj X := ULift.{u + 1} {s : X.unop.base ⟶ F.obj X.unop // s ≫ π X.unop = 𝟙 X.unop.base}
  map f := TypeCat.ofHom fun s ↦ ⟨pullbackSection hπ f.unop s.down⟩
  map_id X := by
    ext s : 3
    refine ULift.ext (section_ext hπ (𝟙 X.unop) ?_)
    simp only [TypeCat.hom_ofHom, unop_id]
    rw [pullbackSection_comp_map]
    simp
  map_comp f g := by
    ext s : 3
    refine ULift.ext (section_ext hπ (g.unop ≫ f.unop) ?_)
    simp only [TypeCat.hom_ofHom, unop_comp]
    rw [pullbackSection_comp_map, F.map_comp]
    simp [pullbackSection_comp_map, pullbackSection_comp_map_assoc]

/-- The elements of the moduli problem of sections over `X` are the sections of `π X`. -/
noncomputable def ofCartesianFamilyEquiv (X : EllObj B) :
    (ofCartesianFamily hπ).obj (op X) ≃ {s : X.base ⟶ F.obj X // s ≫ π X = 𝟙 X.base} :=
  Equiv.ulift

/-- The pull-back of a section `s` of `π Y` along `f : X ⟶ Y` is the section of `π X` whose
composite with `F f` is `f.base ≫ s`. -/
@[reassoc (attr := simp)]
theorem ofCartesianFamilyEquiv_map_comp_map {X Y : EllObj B} (f : X ⟶ Y)
    (s : (ofCartesianFamily hπ).obj (op Y)) :
    (ofCartesianFamilyEquiv hπ X ((ofCartesianFamily hπ).map f.op s)).val ≫ F.map f =
      f.base ≫ (ofCartesianFamilyEquiv hπ Y s).val :=
  pullbackSection_comp_map hπ f _

/-- The section over the base change of `X` to `T` with component a point `t : T ⟶ F X` over `S`. -/
private noncomputable def classifiedSection {X : EllObj B} {T : Over X.base}
    (t : T ⟶ Over.mk (π X)) : (ofCartesianFamily hπ).obj (op (X.baseChangeFunctor.obj T)) :=
  (ofCartesianFamilyEquiv hπ _).symm <|
    sectionLift hπ (X.baseChangeFunctorHom T) t.left <| by
      rw [EllObj.baseChangeFunctorHom_base]
      -- the base of `X.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`
      exact Over.w t

private theorem classifiedSection_comp_map {X : EllObj B} {T : Over X.base}
    (t : T ⟶ Over.mk (π X)) :
    (ofCartesianFamilyEquiv hπ _ (classifiedSection hπ t)).val ≫
      F.map (X.baseChangeFunctorHom T) = t.left := by
  rw [classifiedSection, Equiv.apply_symm_apply]
  -- `rw` fails here, as the source of `t.left` is `T.left`, which is the base of
  -- `X.baseChangeFunctor.obj T` only by definition of `baseChangeFunctor`
  exact sectionLift_comp_map hπ _ _ _

/-- The scheme `F X` over `S` represents the fibre over `X = (E/S)` of the moduli problem of
sections: a point `t : T ⟶ F X` over `S` corresponds to the section of the base change of `F X` to
`T` with component `t` (`ofCartesianFamilyRepresentableBy_homEquiv_comp_map`). -/
noncomputable def ofCartesianFamilyRepresentableBy (X : EllObj B) :
    ((ofCartesianFamily hπ).fibre X).RepresentableBy (Over.mk (π X)) where
  homEquiv {T} :=
    { toFun := classifiedSection hπ
      invFun s :=
        let s' := ofCartesianFamilyEquiv hπ (X.baseChangeFunctor.obj T) s
        Over.homMk (s'.val ≫ F.map (X.baseChangeFunctorHom T)) (by
          have h : (s'.val ≫ F.map (X.baseChangeFunctorHom T)) ≫ π X =
              (X.baseChangeFunctorHom T).base := by
            rw [Category.assoc, (hπ _).w, reassoc_of% s'.property]
          exact h.trans (EllObj.baseChangeFunctorHom_base T))
      left_inv t := Over.OverMorphism.ext (classifiedSection_comp_map hπ t)
      right_inv s := (ofCartesianFamilyEquiv hπ _).injective
        (section_ext hπ (X.baseChangeFunctorHom T) (classifiedSection_comp_map hπ _)) }
  homEquiv_comp {T' T} f g := (ofCartesianFamilyEquiv hπ _).injective <|
    section_ext hπ (X.baseChangeFunctorHom T') <| by
      refine (classifiedSection_comp_map hπ (f ≫ g)).trans (Eq.symm ?_)
      rw [← EllObj.baseChangeFunctor_map_baseChangeFunctorHom f, F.map_comp]
      -- the restriction map of the fibre along `f` is the one of the moduli problem along
      -- `X.baseChangeFunctor.map f`, by definition of `fibre`
      refine (ofCartesianFamilyEquiv_map_comp_map_assoc hπ (X.baseChangeFunctor.map f) _ _).trans ?_
      -- the morphism of bases of `X.baseChangeFunctor.map f` is `f.left` by definition
      exact congrArg (f.left ≫ ·) (classifiedSection_comp_map hπ g)

/-- The section classified by a point `t : T ⟶ F X` projects to `t`. -/
@[reassoc]
theorem ofCartesianFamilyRepresentableBy_homEquiv_comp_map {X : EllObj B} {T : Over X.base}
    (t : T ⟶ Over.mk (π X)) :
    (ofCartesianFamilyEquiv hπ (X.baseChangeFunctor.obj T)
      ((ofCartesianFamilyRepresentableBy hπ X).homEquiv t)).val ≫
      F.map (X.baseChangeFunctorHom T) = t.left :=
  -- `homEquiv t` is `classifiedSection hπ t` by definition of `ofCartesianFamilyRepresentableBy`
  classifiedSection_comp_map hπ t

/-- The moduli problem of sections is **relatively representable**, by the schemes `F X`. -/
@[expose, simps rep]
noncomputable def ofCartesianFamilyRelRepData : (ofCartesianFamily hπ).RelRepData where
  rep X := Over.mk (π X)
  representableBy X := ofCartesianFamilyRepresentableBy hπ X

-- Not a `simp` lemma, so that lemmas on the bijections `(D.representableBy X).homEquiv`, such as
-- `RelRepData.homEquiv_mapRep`, apply to `ofCartesianFamilyRelRepData`.
/-- The scheme `F X` represents the fibre over `X` by `ofCartesianFamilyRepresentableBy`. -/
theorem ofCartesianFamilyRelRepData_representableBy (X : EllObj B) :
    (ofCartesianFamilyRelRepData hπ).representableBy X = ofCartesianFamilyRepresentableBy hπ X :=
  (rfl)

/-- The universal section over the base change of `X` to `F X` projects to the identity of `F X`. -/
@[reassoc]
theorem ofCartesianFamilyEquiv_universal_comp_map (X : EllObj B) :
    (ofCartesianFamilyEquiv hπ _ ((ofCartesianFamilyRelRepData hπ).universal X)).val ≫
      F.map (X.baseChangeFunctorHom ((ofCartesianFamilyRelRepData hπ).rep X)) = 𝟙 (F.obj X) := by
  rw [← RelRepData.representableBy_homEquiv_id, ofCartesianFamilyRelRepData_representableBy]
  -- `rw` fails here, as `(ofCartesianFamilyRelRepData hπ).rep X` is `Over.mk (π X)` only by
  -- definition of `ofCartesianFamilyRelRepData`
  exact ofCartesianFamilyRepresentableBy_homEquiv_comp_map hπ (𝟙 (Over.mk (π X)))

/-- A morphism `φ` from a relatively representable moduli problem `𝒫` to the moduli problem of
sections sends a `𝒫`-structure `α` on `X = (E/S)` to the point of `𝒫_{E/S}` over `S` classifying
`α`, followed by the morphism `𝒫_{E/S} ⟶ F X` induced by `φ`. -/
theorem ofCartesianFamilyEquiv_app {P : ModuliProblem B} {D : P.RelRepData}
    (φ : P ⟶ ofCartesianFamily hπ) {X : EllObj B} (α : P.obj (op X)) :
    (ofCartesianFamilyEquiv hπ X (φ.app (op X) α)).val =
      D.classifyingPoint (𝟙 X) α ≫ (D.mapRep (ofCartesianFamilyRelRepData hπ) φ X).left := by
  rw [← RelRepData.classify_base]
  let D' := ofCartesianFamilyRelRepData hπ
  let a := D.classify (𝟙 X) α ≫ X.baseChangeFunctor.map (D.mapRep D' φ X)
  have ha : a ≫ X.baseChangeFunctorHom (D'.rep X) = 𝟙 X := by simp [a]
  have hα : (ofCartesianFamily hπ).map a.op (D'.universal X) = φ.app (op X) α := by
    simp only [a, RelRepData.classify_comp_baseChangeFunctor_map_mapRep,
      RelRepData.map_classify_universal]
  have h := ofCartesianFamilyEquiv_map_comp_map_assoc hπ a (D'.universal X)
    (F.map (X.baseChangeFunctorHom (D'.rep X)))
  rw [← F.map_comp, ha, F.map_id, Category.comp_id, hα,
    ofCartesianFamilyEquiv_universal_comp_map] at h
  -- the morphism of bases of `X.baseChangeFunctor.map k` is `k.left` by definition
  exact (h.trans (Category.comp_id _)).trans (EllObj.comp_base _ _)

/-- The morphism of representing schemes of the moduli problem of sections induced by an arrow `f`
is `F f`. -/
@[simp]
theorem ofCartesianFamilyRelRepData_repBaseChange {X Y : EllObj B} (f : X ⟶ Y) :
    (ofCartesianFamilyRelRepData hπ).repBaseChange f = F.map f := by
  let D := ofCartesianFamilyRelRepData hπ
  let a : X.baseChangeFunctor.obj (D.rep X) ⟶ Y.baseChangeFunctor.obj (D.rep Y) :=
    EllObj.Hom.lift (Y.baseChangeFunctorHom _) (X.baseChangeFunctorHom _ ≫ f) (F.map f)
      (by
        rw [EllObj.baseChangeFunctorHom_base, EllObj.comp_base, EllObj.baseChangeFunctorHom_base]
        exact (hπ f).w)
  have ha : a ≫ Y.baseChangeFunctorHom (D.rep Y) = X.baseChangeFunctorHom (D.rep X) ≫ f :=
    EllObj.Hom.lift_comp _ _ _ _
  have hab : a.base = F.map f := EllObj.Hom.lift_base _ _ _ _
  have h : D.universalMap f = a := by
    refine D.hom_ext_universal (by rw [ha, D.universalMap_comp_baseChangeFunctorHom]) ?_
    rw [D.map_universalMap_universal]
    refine (ofCartesianFamilyEquiv hπ _).injective
      (section_ext hπ (X.baseChangeFunctorHom (D.rep X) ≫ f) ?_)
    rw [F.map_comp, ofCartesianFamilyEquiv_universal_comp_map_assoc, ← F.map_comp, ← ha,
      F.map_comp, ofCartesianFamilyEquiv_map_comp_map_assoc,
      ofCartesianFamilyEquiv_universal_comp_map, hab]
    -- the base of `X.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`
    exact (Category.comp_id _).symm
  rw [RelRepData.repBaseChange_eq_universalMap_base, h, hab]

end TauCeti.AlgebraicGeometry.ModuliProblem
