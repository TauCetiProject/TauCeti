/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.CategoryTheory.MorphismProperty.Comma

/-!
# Representatives of an object of a localization

Let `F : C ⥤ D` be a functor and `Y` an object of `D`. A *representative* of `Y` is an object `N` of
`C` with an isomorphism `F N ≅ Y`. A morphism of representatives is a morphism of `C` which commutes
with the isomorphisms to `Y`, so that `F` sends it to an isomorphism.

If `F` is the localization of `C` at a class `W` of morphisms with a calculus of left fractions,
then the category of representatives of `Y` is filtered. An isomorphism `F N ≅ F N'` is a left
fraction `N ⟶ M ⟵ N'`, and this gives two representatives a common target; two morphisms with the
same image under `F` agree after composition with a morphism in `W`. A construction on the objects
of `C` which inverts `W` up to homotopy can therefore be computed at `Y` as a filtered colimit over
the representatives. In the proof of Quillen's localization theorem, `F` is the quotient functor of
an abelian category by a Serre class.

## Main definitions

* `CategoryTheory.Functor.Representatives F Y`: the category of the representatives of `Y`.
* `CategoryTheory.Functor.Representatives.forget`: the functor to `C`, with the natural isomorphism
  `CategoryTheory.Functor.Representatives.forgetCompIso` from its composite with `F` to the constant
  functor at `Y`.

## Main results

* `CategoryTheory.Functor.Representatives.isFiltered`: the category of representatives is filtered
  for a localization with a calculus of left fractions.
* `CategoryTheory.Functor.Representatives.isTerminalMk`: if `Y` is terminal, then a terminal object
  of `C` which represents `Y` is a terminal representative.
* `CategoryTheory.Functor.Representatives.uniqueHom`: if `F` is fully faithful, then there is
  exactly one morphism between two representatives.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §5, proof of Theorem 5.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter V, Claim 5.1.7.
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) (Y : D)

/-- The category of representatives of `Y`: the objects `N` of `C` with an isomorphism `F N ≅ Y`,
and the morphisms of `C` which commute with these isomorphisms. It is the full subcategory of the
comma category `CostructuredArrow F Y` on the isomorphisms. -/
abbrev Representatives : Type _ :=
  ((MorphismProperty.isomorphisms D).costructuredArrowObj F (X := Y)).FullSubcategory

namespace Representatives

variable {F Y}

-- The bodies of `mk` and `homMk` are exposed because types depend on the underlying object of
-- `mk N e` and on the underlying morphism of `homMk f w`. As for `CostructuredArrow.mk`, the
-- attribute `implicit_reducible` of `mk` allows rewriting with `mk_obj_hom` in such types.
/-- The representative of `Y` given by an isomorphism `F N ≅ Y`. -/
@[expose, implicit_reducible, simps! obj_left obj_hom]
def mk (N : C) (e : F.obj N ≅ Y) : Representatives F Y :=
  ⟨CostructuredArrow.mk e.hom, (MorphismProperty.costructuredArrowObj_iff _ _).2
    ((MorphismProperty.isomorphisms.iff _).2 e.isIso_hom)⟩

/-- The morphism `F N ⟶ Y` of a representative is an isomorphism. -/
instance isIso_hom (R : Representatives F Y) : IsIso R.obj.hom :=
  (MorphismProperty.isomorphisms.iff _).1
    ((MorphismProperty.costructuredArrowObj_iff _ _).1 R.property)

/-- The isomorphism `F N ≅ Y` of a representative. -/
noncomputable def iso (R : Representatives F Y) : F.obj R.obj.left ≅ Y :=
  asIso R.obj.hom

/-- The isomorphism of a representative is its morphism `F N ⟶ Y`. -/
@[simp]
theorem iso_hom (R : Representatives F Y) : R.iso.hom = R.obj.hom :=
  (rfl)

/-- The morphism `Y ⟶ F N` inverse to that of a representative is a section of it. -/
@[reassoc (attr := simp)]
theorem iso_inv_comp_hom (R : Representatives F Y) : R.iso.inv ≫ R.obj.hom = 𝟙 Y := by
  rw [← iso_hom, Iso.inv_hom_id]

/-- The morphism `Y ⟶ F N` inverse to that of a representative is a retraction of it. -/
@[reassoc (attr := simp)]
theorem hom_comp_iso_inv (R : Representatives F Y) : R.obj.hom ≫ R.iso.inv = 𝟙 _ := by
  rw [← iso_hom, Iso.hom_inv_id]

/-- The isomorphism of the representative `mk N e` is `e`. -/
@[simp]
theorem iso_mk (N : C) (e : F.obj N ≅ Y) : (mk N e).iso = e :=
  Iso.ext ((iso_hom _).trans (mk_obj_hom N e))

/-- The morphism of representatives given by a morphism of `C` which commutes with the isomorphisms
to `Y`. -/
@[expose, simps! hom_left]
def homMk {R S : Representatives F Y} (f : R.obj.left ⟶ S.obj.left)
    (w : F.map f ≫ S.obj.hom = R.obj.hom) : R ⟶ S :=
  ObjectProperty.homMk (CostructuredArrow.homMk f w)

/-- Morphisms of representatives agree when the underlying morphisms of `C` do. -/
@[ext]
theorem hom_ext {R S : Representatives F Y} {f g : R ⟶ S} (h : f.hom.left = g.hom.left) : f = g :=
  ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ h)

/-- A morphism of representatives commutes with the isomorphisms to `Y`. -/
@[reassoc]
theorem w {R S : Representatives F Y} (f : R ⟶ S) : F.map f.hom.left ≫ S.obj.hom = R.obj.hom :=
  CostructuredArrow.w f.hom

/-- The morphism of `C` underlying a composite of morphisms of representatives is the composite of
the underlying morphisms. -/
theorem comp_hom_left {R S T : Representatives F Y} (f : R ⟶ S) (g : S ⟶ T) :
    (f ≫ g).hom.left = f.hom.left ≫ g.hom.left := by
  rw [ObjectProperty.FullSubcategory.comp_hom, CostructuredArrow.comp_left]

/-- The functor `F` sends a morphism of representatives to an isomorphism. -/
instance isIso_map_hom_left {R S : Representatives F Y} (f : R ⟶ S) : IsIso (F.map f.hom.left) :=
  IsIso.of_isIso_fac_right (w f)

/-- Composition with a morphism of representatives preserves the class of the morphisms which `F`
inverts. -/
theorem prop_comp_hom_left {W : MorphismProperty C}
    (hW : W = (MorphismProperty.isomorphisms D).inverseImage F) {R S : Representatives F Y}
    (g : R ⟶ S) ⦃X : C⦄ (h : X ⟶ R.obj.left) (hh : W h) : W (h ≫ g.hom.left) := by
  subst hW
  exact MorphismProperty.comp_mem _ h g.hom.left hh (isIso_map_hom_left g)

variable (F Y) in
-- The body is exposed because the types of `forget_map` and `forgetCompIso_hom_app` depend on the
-- values on objects.
/-- The functor which sends a representative of `Y` to the underlying object of `C`. -/
@[expose, simps!]
def forget : Representatives F Y ⥤ C :=
  ObjectProperty.ι _ ⋙ CostructuredArrow.proj F Y

variable (F Y) in
/-- The images under `F` of the representatives of `Y` are isomorphic to `Y`, naturally in the
representative. -/
noncomputable def forgetCompIso : forget F Y ⋙ F ≅ (Functor.const _).obj Y :=
  NatIso.ofComponents (fun R ↦ R.iso) fun f ↦ by
    rw [iso_hom, iso_hom]
    -- `rw [w f]` fails: the source and target of `f.hom.left` are values of `forget F Y` only by
    -- unfolding this functor.
    exact (w f).trans (Category.comp_id _).symm

/-- The component of `forgetCompIso` at a representative is its morphism `F N ⟶ Y`. -/
@[simp]
theorem forgetCompIso_hom_app (R : Representatives F Y) :
    (forgetCompIso F Y).hom.app R = R.obj.hom :=
  (rfl)

/-- The component of the inverse of `forgetCompIso` at a representative is the inverse of its
isomorphism `F N ≅ Y`. -/
@[simp]
theorem forgetCompIso_inv_app (R : Representatives F Y) :
    (forgetCompIso F Y).inv.app R = R.iso.inv :=
  (rfl)

/-- If `Y` is terminal, then a terminal object of `C` which represents `Y` is a terminal
representative. -/
def isTerminalMk (hY : Limits.IsTerminal Y) {N : C} (hN : Limits.IsTerminal N)
    (e : F.obj N ≅ Y) : Limits.IsTerminal (mk N e) :=
  Limits.IsTerminal.ofUniqueHom (fun _ ↦ homMk (hN.from _) (hY.hom_ext _ _))
    fun _ _ ↦ hom_ext (hN.hom_ext _ _)

/-- If `F` is fully faithful, then there is exactly one morphism between two representatives. -/
noncomputable instance uniqueHom [F.Full] [F.Faithful] (R S : Representatives F Y) :
    Unique (R ⟶ S) where
  default := homMk (F.preimage (R.iso.hom ≫ S.iso.inv)) (by simp)
  uniq _ := hom_ext (F.map_injective ((cancel_mono S.obj.hom).1 ((w _).trans (w _).symm)))

section Localization

variable (F Y) (W : MorphismProperty C) [F.IsLocalization W] [W.HasLeftCalculusOfFractions]

include W

/-- **Representatives are filtered.** If `F` is the localization at a class of morphisms with a
calculus of left fractions, then the category of representatives of an object of the target is
filtered. -/
theorem isFiltered : IsFiltered (Representatives F Y) where
  nonempty := by
    have := Localization.essSurj F W
    exact ⟨mk _ (F.objObjPreimageIso Y)⟩
  cocone_objs R S := by
    obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction F W (R.iso.hom ≫ S.iso.inv)
    let e := Localization.isoOfHom F W φ.s φ.hs
    have h : F.map φ.f = R.iso.hom ≫ S.iso.inv ≫ e.hom := by
      rw [Localization.isoOfHom_hom, ← φ.map_comp_map_s F (Localization.inverts F W), ← hφ,
        Category.assoc]
    exact ⟨mk φ.Y' (e.symm ≪≫ S.iso), homMk φ.f (by simp [h]), homMk φ.s (by simp [e]), trivial⟩
  cocone_maps R S f g := by
    obtain ⟨Z, s, hs, h⟩ := (MorphismProperty.map_eq_iff_postcomp F W f.hom.left g.hom.left).1
      ((cancel_mono S.obj.hom).1 ((w f).trans (w g).symm))
    let e := Localization.isoOfHom F W s hs
    exact ⟨mk Z (e.symm ≪≫ S.iso), homMk s (by simp [e]),
      hom_ext (by simpa only [comp_hom_left, homMk_hom_left] using h)⟩

end Localization

end Representatives

end CategoryTheory.Functor
