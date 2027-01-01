/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.GroupTheory.GroupAction.Defs
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
import TauCeti.CategoryTheory.CosetPresheaf

/-!
# The orbit sheaf of a sheaf with a group action

Let `G` be a sheaf of groups on a site, `X` a sheaf of sets with an action of `G`, and `i : K ⟶ G`
a morphism of sheaves of groups. The orbit sheaf `K\X` is the sheafification of the presheaf
`U ↦ K(U)\X(U)`, where `K` acts on `X` through `i`. The quotient map `X ⟶ K\X` is universal among
the `K`-invariant morphisms from `X` to sheaves of sets.

## Main declarations

* `CategoryTheory.Sheaf.MulActionSheaf.orbitSheaf X i`: the orbit sheaf `K\X`.
* `CategoryTheory.Sheaf.MulActionSheaf.toOrbitSheaf X i`: the quotient map `X ⟶ K\X`. It is locally
  surjective.
* `CategoryTheory.Sheaf.MulActionSheaf.orbitSheafMk i x`: the class of a section `x` of `X`.
* `CategoryTheory.Sheaf.MulActionSheaf.orbitSheafMk_eq_orbitSheafMk_iff`: two sections have the
  same class if and only if they are locally in the same `K`-orbit.
* `CategoryTheory.Sheaf.MulActionSheaf.orbitSheafOfOrbit X i U`: the canonical map from the orbits
  `K(U)\X(U)` of sections to the sections of `K\X` over `U`.
* `CategoryTheory.Sheaf.MulActionSheaf.orbitSheafDesc u hu`: the morphism out of `K\X` induced by a
  `K`-invariant morphism `u`; `MulActionSheaf.orbitSheaf_hom_ext` is its uniqueness.
-/

public noncomputable section

open CategoryTheory Opposite

namespace CategoryTheory.Sheaf.MulActionSheaf

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {K G : Sheaf J GrpCat.{w}} (X : MulActionSheaf G) (i : K ⟶ G)

/-- The presheaf of orbits `U ↦ K(U)\X(U)` of the sections of `X` under the image of
`i : K ⟶ G`. -/
private def orbitPresheaf : Cᵒᵖ ⥤ Type w where
  obj U := MulAction.orbitRel.Quotient (i.hom.app U).hom.range (X.sheaf.obj.obj U)
  map {U V} f := ↾MulActionHom.orbitRelQuotientMap
    (σ := fun g : (i.hom.app U).hom.range ↦
      (⟨_, i.hom.map_mem_range_app f g.property⟩ : (i.hom.app V).hom.range))
    ⟨X.sheaf.obj.map f, fun g x ↦ X.map_smul f g x⟩
  map_id U := by
    ext q
    induction q using Quotient.inductionOn with
    | h x =>
      exact (MulActionHom.orbitRelQuotientMap_mk _ x).trans
        (congrArg (_root_.Quotient.mk _) (show X.sheaf.obj.map (𝟙 U) x = x by simp))
  map_comp f g := by
    ext q
    induction q using Quotient.inductionOn with
    | h x =>
      refine (MulActionHom.orbitRelQuotientMap_mk _ x).trans (Eq.trans ?_
        ((congrArg (MulActionHom.orbitRelQuotientMap _)
          (MulActionHom.orbitRelQuotientMap_mk _ x)).trans
            (MulActionHom.orbitRelQuotientMap_mk _ _)).symm)
      exact congrArg (_root_.Quotient.mk _)
        (show X.sheaf.obj.map (f ≫ g) x = X.sheaf.obj.map g (X.sheaf.obj.map f x) by simp)

private theorem orbitPresheaf_map_mk {U V : Cᵒᵖ} (f : U ⟶ V) (x : X.sheaf.obj.obj U) :
    (X.orbitPresheaf i).map f (_root_.Quotient.mk _ x) =
      _root_.Quotient.mk _ (X.sheaf.obj.map f x) :=
  MulActionHom.orbitRelQuotientMap_mk _ x

/-- The quotient map from `X` to the presheaf of orbits. -/
private def toOrbitPresheaf : X.sheaf.obj ⟶ X.orbitPresheaf i where
  app U := ↾fun x : X.sheaf.obj.obj U ↦ _root_.Quotient.mk _ x
  naturality _ _ f := by
    ext x
    exact (X.orbitPresheaf_map_mk i f x).symm

variable [HasWeakSheafify J (Type w)]

/-- The orbit sheaf `K\X`: the sheafification of the presheaf of orbits `U ↦ K(U)\X(U)`. Use
`toOrbitSheaf`, `orbitSheafMk`, `orbitSheafDesc` and `orbitSheaf_hom_ext` rather than unfolding
it. -/
def orbitSheaf : Sheaf J (Type w) :=
  (presheafToSheaf J (Type w)).obj (X.orbitPresheaf i)

/-- The quotient map `X ⟶ K\X`. -/
def toOrbitSheaf : X.sheaf ⟶ X.orbitSheaf i :=
  ObjectProperty.homMk (X.toOrbitPresheaf i ≫ toSheafify J (X.orbitPresheaf i))

variable {X}

/-- The class in the orbit sheaf of a section of `X`. -/
def orbitSheafMk {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) : (X.orbitSheaf i).obj.obj U :=
  (X.toOrbitSheaf i).hom.app U x

/-- The quotient map sends a section to its class. -/
@[simp]
theorem toOrbitSheaf_hom_app {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) :
    (X.toOrbitSheaf i).hom.app U x = orbitSheafMk i x :=
  (rfl)

variable {i}

/-- Restriction of the class of a section is the class of the restricted section. -/
@[simp]
theorem orbitSheaf_map_orbitSheafMk {U V : Cᵒᵖ} (f : U ⟶ V) (x : X.sheaf.obj.obj U) :
    (X.orbitSheaf i).obj.map f (orbitSheafMk i x) = orbitSheafMk i (X.sheaf.obj.map f x) :=
  (NatTrans.naturality_apply (X.toOrbitSheaf i).hom f x).symm

/-- A section of `K` does not change the class in the orbit sheaf. -/
@[simp]
theorem orbitSheafMk_smul {U : Cᵒᵖ} (k : K.obj.obj U) (x : X.sheaf.obj.obj U) :
    orbitSheafMk i (i.hom.app U k • x) = orbitSheafMk i x :=
  congrArg ((toSheafify J (X.orbitPresheaf i)).app U) (Quotient.sound' ⟨⟨_, k, rfl⟩, rfl⟩)

/-- For the action of `G` itself, a section of `G` does not change the class in the orbit sheaf. -/
@[simp]
theorem orbitSheafMk_id_smul {U : Cᵒᵖ} (g : G.obj.obj U) (x : X.sheaf.obj.obj U) :
    orbitSheafMk (𝟙 G) (g • x) = orbitSheafMk (𝟙 G) x := by
  have h := orbitSheafMk_smul (i := 𝟙 G) g x
  rwa [ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, GrpCat.id_apply] at h

/-- Two sections of `X` have the same class in the orbit sheaf if and only if they are locally in
the same `K`-orbit. -/
theorem orbitSheafMk_eq_orbitSheafMk_iff [J.WEqualsLocallyBijective (Type w)] {U : Cᵒᵖ}
    (x y : X.sheaf.obj.obj U) :
    orbitSheafMk i x = orbitSheafMk i y ↔
      ∃ S ∈ J U.unop, ∀ ⦃V : C⦄ (f : V ⟶ U.unop), S f →
        ∃ k : K.obj.obj (op V),
          X.sheaf.obj.map f.op y = i.hom.app _ k • X.sheaf.obj.map f.op x := by
  refine ⟨fun h ↦ ?_, fun ⟨S, hS, hS'⟩ ↦ ?_⟩
  · refine ⟨_, Presheaf.equalizerSieve_mem J (toSheafify J (X.orbitPresheaf i))
      (X := U) (_root_.Quotient.mk _ x) (_root_.Quotient.mk _ y) h, fun V f hf ↦ ?_⟩
    have hf' := (X.orbitPresheaf_map_mk i f.op x).symm.trans
      (hf.trans (X.orbitPresheaf_map_mk i f.op y))
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := Quotient.exact' hf'.symm
    exact ⟨k, hk.symm⟩
  · refine (((isSheaf_iff_isSheaf_of_type J _).1 (X.orbitSheaf i).property) S hS).isSeparatedFor.ext
      fun V f hf ↦ ?_
    obtain ⟨k, hk⟩ := hS' f hf
    rw [orbitSheaf_map_orbitSheafMk, orbitSheaf_map_orbitSheafMk, hk, orbitSheafMk_smul]

/-- For a free restricted action, local orbit equality glues to a single
translating section of `K`. -/
theorem orbitSheafMk_eq_iff_of_free [J.WEqualsLocallyBijective (Type w)]
    {Y : MulActionSheaf G}
    [∀ A, IsCancelSMul (K.obj.obj A) (((compHomFunctor i).obj Y).sheaf.obj.obj A)]
    {A : Cᵒᵖ} (p q : Y.sheaf.obj.obj A) :
    Y.orbitSheafMk i p = Y.orbitSheafMk i q ↔
      ∃ k : K.obj.obj A, i.hom.app A k • q = p := by
  constructor
  · intro e
    obtain ⟨S, hS, hs⟩ := (orbitSheafMk_eq_orbitSheafMk_iff _ _).mp e.symm
    obtain ⟨k, hk⟩ := ((compHomFunctor i).obj Y).exists_smul_eq_of_locally (𝟙 K)
      (x := q) (y := p) hS fun _ f hf ↦ by
        obtain ⟨a, ha⟩ := hs f hf
        refine ⟨a, ?_⟩
        rw [ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, GrpCat.id_apply,
          compHomFunctor_obj_smul]
        exact ha.symm
    rw [ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, GrpCat.id_apply] at hk
    exact ⟨k, (compHomFunctor_obj_smul i Y k q).symm.trans hk⟩
  · rintro ⟨g, rfl⟩
    exact orbitSheafMk_smul g q

variable (X i) in
/-- The canonical map from the orbits `K(U)\X(U)` of the sections over `U` to the sections of the
orbit sheaf `K\X` over `U`. -/
def orbitSheafOfOrbit (U : Cᵒᵖ) :
    MulAction.orbitRel.Quotient (i.hom.app U).hom.range (X.sheaf.obj.obj U) →
      (X.orbitSheaf i).obj.obj U :=
  (toSheafify J (X.orbitPresheaf i)).app U

/-- The canonical map sends the orbit of a section to its class in the orbit sheaf. -/
@[simp]
theorem orbitSheafOfOrbit_mk {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) :
    X.orbitSheafOfOrbit i U (_root_.Quotient.mk _ x) = orbitSheafMk i x :=
  (rfl)

/-- Two maps out of the orbit sheaf are equal if they agree on the classes of sections. -/
theorem orbitSheaf_hom_ext {Y : Sheaf J (Type w)} {f f' : X.orbitSheaf i ⟶ Y}
    (h : ∀ (U : Cᵒᵖ) (x : X.sheaf.obj.obj U),
      f.hom.app U (orbitSheafMk i x) = f'.hom.app U (orbitSheafMk i x)) : f = f' := by
  refine ObjectProperty.hom_ext _ (sheafify_hom_ext J _ _ Y.property ?_)
  ext U q
  induction q using Quotient.inductionOn with
  | h x => exact h U x

/-- A `K`-invariant morphism `u : X ⟶ Y` to a sheaf of sets factors through the orbit sheaf,
sending the class of `x` to `u x`. -/
def orbitSheafDesc {Y : Sheaf J (Type w)} (u : X.sheaf ⟶ Y)
    (hu : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (x : X.sheaf.obj.obj U),
      u.hom.app U (i.hom.app U k • x) = u.hom.app U x) : X.orbitSheaf i ⟶ Y :=
  ObjectProperty.homMk (sheafifyLift J
    { app U := ↾TauCeti.MulAction.orbitRelQuotientLift (fun x ↦ u.hom.app U x) (by
        rintro ⟨_, k, rfl⟩ x
        exact hu U k x)
      naturality U V f := by
        ext q
        induction q using Quotient.inductionOn with
        | h x =>
          exact (congrArg (TauCeti.MulAction.orbitRelQuotientLift _ _)
            (X.orbitPresheaf_map_mk i f x)).trans
              ((TauCeti.MulAction.orbitRelQuotientLift_mk _).trans
                ((NatTrans.naturality_apply u.hom f x).trans
                  (congrArg (Y.obj.map f) (TauCeti.MulAction.orbitRelQuotientLift_mk x).symm))) }
    Y.property)

/-- The morphism induced by a `K`-invariant `u` restricts to `u` along the quotient map. -/
@[reassoc (attr := simp)]
theorem toOrbitSheaf_orbitSheafDesc {Y : Sheaf J (Type w)} (u : X.sheaf ⟶ Y)
    (hu : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (x : X.sheaf.obj.obj U),
      u.hom.app U (i.hom.app U k • x) = u.hom.app U x) :
    X.toOrbitSheaf i ≫ orbitSheafDesc u hu = u := by
  ext U x
  exact (congrArg (fun t : X.orbitPresheaf i ⟶ Y.obj ↦ t.app U (_root_.Quotient.mk _ x))
    (toSheafify_sheafifyLift J _ Y.property)).trans
      (TauCeti.MulAction.orbitRelQuotientLift_mk x)

/-- Elementwise form of `toOrbitSheaf_orbitSheafDesc`. -/
@[simp]
theorem orbitSheafDesc_hom_app_orbitSheafMk {Y : Sheaf J (Type w)} (u : X.sheaf ⟶ Y)
    (hu : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (x : X.sheaf.obj.obj U),
      u.hom.app U (i.hom.app U k • x) = u.hom.app U x) {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) :
    (orbitSheafDesc u hu).hom.app U (orbitSheafMk i x) = u.hom.app U x :=
  congrArg (fun t ↦ t.hom.app U x) (toOrbitSheaf_orbitSheafDesc u hu)

variable (X i) in
/-- Every section of the orbit sheaf is locally the class of a section of `X`. -/
instance isLocallySurjective_toOrbitSheaf : IsLocallySurjective (X.toOrbitSheaf i) := by
  -- The quotient map factors through its image, so the universal property gives a section of the
  -- inclusion of the image.
  have hu (U : Cᵒᵖ) (k : K.obj.obj U) (x : X.sheaf.obj.obj U) :
      (Sheaf.toImage (X.toOrbitSheaf i)).hom.app U (i.hom.app U k • x) =
        (Sheaf.toImage (X.toOrbitSheaf i)).hom.app U x := Subtype.ext (orbitSheafMk_smul k x)
  let s : X.orbitSheaf i ⟶ Sheaf.image (X.toOrbitSheaf i) := orbitSheafDesc _ hu
  have hs : s ≫ Sheaf.imageι (X.toOrbitSheaf i) = 𝟙 _ := orbitSheaf_hom_ext fun U x ↦
    congrArg (fun z ↦ (Sheaf.imageι (X.toOrbitSheaf i)).hom.app U z)
      (orbitSheafDesc_hom_app_orbitSheafMk _ hu x)
  have : IsSplitEpi (Sheaf.imageι (X.toOrbitSheaf i)) := ⟨⟨s, hs⟩⟩
  exact (isLocallySurjective_iff_isIso _).2 (isIso_of_mono_of_isSplitEpi _)

end CategoryTheory.Sheaf.MulActionSheaf
