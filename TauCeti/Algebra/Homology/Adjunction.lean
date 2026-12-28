/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import TauCeti.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Shift.Adjunction
public import TauCeti.CategoryTheory.Shift.CommShift.Basic

/-!
# Adjunctions on homological complexes

An adjunction between functors preserving zero morphisms induces an adjunction on complexes
of any fixed shape. Its unit, counit and transposition of chain maps are computed degreewise.
In particular, applying this construction to extension and restriction of scalars gives the
adjunction on unbounded module complexes used to derive extension of scalars.

The construction on complexes uses Mathlib's `NatTrans.mapHomologicalComplex` for the unit
and counit; no exactness, boundedness or existence of homology is required.

An adjunction of additive functors also descends to homotopy categories
(`Adjunction.mapHomotopyCategory`) when the quotient functors localize at homotopy
equivalences. Its unit and counit are the images of those on complexes. For cochain complexes
indexed by `ℤ`, it is compatible with the shifts (`Adjunction.mapHomotopyCategory_commShift`).
On a complex `X[n]` with a single nonzero term, the counit on cochain complexes is the counit of
`L ⊣ R` placed in degree `n`.

For an adjunction from abelian groups with additive right adjoint, the Hom complex from the
image of the lifted integers in degree zero is the termwise right-adjoint complex, lifted to
the target morphism universe. The comparison uses the degreewise preadditive coyoneda
description of the Hom complex from any degree-zero object. These single-source constructions
are adapted from Paul-Lez/HodgeConjecture, commit
2ead713179628a3c738197d5996f51c8a9c886ac,
HodgeConjecture/Mathlib/Algebra/Homology/HomComplexSingle.lean.
-/

public section

namespace CategoryTheory.Adjunction

open Limits HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D]
  [HasZeroMorphisms C] [HasZeroMorphisms D]
  {F : C ⥤ D} {G : D ⥤ C} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  (adj : F ⊣ G) {ι : Type*} (c : ComplexShape ι)

/-- An adjunction of zero-preserving functors lifts degreewise to homological complexes. -/
def mapHomologicalComplex : F.mapHomologicalComplex c ⊣ G.mapHomologicalComplex c where
  unit := (Functor.mapHomologicalComplexIdIso C c).inv ≫
    adj.unit.mapHomologicalComplex c
  counit := adj.counit.mapHomologicalComplex c ≫
    (Functor.mapHomologicalComplexIdIso D c).hom
  left_triangle_components K := by
    ext i
    simp
  right_triangle_components K := by
    ext i
    simp

/-- The unit of the lifted adjunction is the original unit in each degree. -/
@[simp]
theorem mapHomologicalComplex_unit_app_f (K : HomologicalComplex C c) (i : ι) :
    ((adj.mapHomologicalComplex c).unit.app K).f i = adj.unit.app (K.X i) := by
  simp [mapHomologicalComplex]

/-- The counit of the lifted adjunction is the original counit in each degree. -/
@[simp]
theorem mapHomologicalComplex_counit_app_f (K : HomologicalComplex D c) (i : ι) :
    ((adj.mapHomologicalComplex c).counit.app K).f i = adj.counit.app (K.X i) := by
  simp [mapHomologicalComplex]

/-- Transposition of a chain map is transposition of its components. -/
@[simp]
theorem mapHomologicalComplex_homEquiv_f
    (K : HomologicalComplex C c) (L : HomologicalComplex D c)
    (f : (F.mapHomologicalComplex c).obj K ⟶ L) (i : ι) :
    ((adj.mapHomologicalComplex c).homEquiv K L f).f i =
      adj.homEquiv (K.X i) (L.X i) (f.f i) := by
  simp [homEquiv_unit]

/-- Inverse transposition of a chain map is inverse transposition of its components. -/
@[simp]
theorem mapHomologicalComplex_homEquiv_symm_f
    (K : HomologicalComplex C c) (L : HomologicalComplex D c)
    (f : K ⟶ (G.mapHomologicalComplex c).obj L) (i : ι) :
    (((adj.mapHomologicalComplex c).homEquiv K L).symm f).f i =
      (adj.homEquiv (K.X i) (L.X i)).symm (f.f i) := by
  simp [homEquiv_counit]

section Homotopy

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {L : C ⥤ D} {R : D ⥤ C} [L.Additive] (a : L ⊣ R) {ι : Type*} (c : ComplexShape ι)

variable [(HomotopyCategory.quotient C c).IsLocalization (homotopyEquivalences C c)]
  [(HomotopyCategory.quotient D c).IsLocalization (homotopyEquivalences D c)]

/-- An additive adjunction descends to homotopy categories when the quotients localize
at homotopy equivalences. -/
noncomputable def mapHomotopyCategory :
    letI := a.right_adjoint_additive
    L.mapHomotopyCategory c ⊣ R.mapHomotopyCategory c := by
  letI := a.right_adjoint_additive
  letI : CatCommSq (L.mapHomologicalComplex c) (HomotopyCategory.quotient _ _)
      (HomotopyCategory.quotient _ _) (L.mapHomotopyCategory c) :=
    ⟨(L.mapHomotopyCategoryFactors _).symm⟩
  letI : CatCommSq (R.mapHomologicalComplex c) (HomotopyCategory.quotient _ _)
      (HomotopyCategory.quotient _ _) (R.mapHomotopyCategory c) :=
    ⟨(R.mapHomotopyCategoryFactors _).symm⟩
  exact
  (a.mapHomologicalComplex c).localization (HomotopyCategory.quotient _ _)
    (homotopyEquivalences _ _) (HomotopyCategory.quotient _ _) (homotopyEquivalences _ _) _ _

/-- The unit of the adjunction on homotopy categories is the image of the unit on complexes. -/
@[simp]
lemma mapHomotopyCategory_unit_app (K : HomologicalComplex C c) :
    letI := a.right_adjoint_additive
    (a.mapHomotopyCategory c).unit.app ((HomotopyCategory.quotient C c).obj K) =
      (HomotopyCategory.quotient C c).map ((a.mapHomologicalComplex c).unit.app K) := by
  have := a.right_adjoint_additive
  have hL := (L.mapHomotopyCategoryFactors c).inv_hom_id_app K
  have hR := (R.mapHomotopyCategoryFactors c).inv_hom_id_app ((L.mapHomologicalComplex c).obj K)
  simp only [Functor.mapHomotopyCategoryFactors_hom_app, Category.comp_id] at hL hR
  simp [mapHomotopyCategory, hL, hR]

/-- The counit of the adjunction on homotopy categories is the image of the counit on
complexes. -/
@[simp]
lemma mapHomotopyCategory_counit_app (K : HomologicalComplex D c) :
    letI := a.right_adjoint_additive
    (a.mapHomotopyCategory c).counit.app ((HomotopyCategory.quotient D c).obj K) =
      (HomotopyCategory.quotient D c).map ((a.mapHomologicalComplex c).counit.app K) := by
  simp only [mapHomotopyCategory, localization_counit_app, Iso.symm_inv,
    Functor.mapHomotopyCategoryFactors_hom_app]
  exact (Functor.map_id _ _ =≫ _).trans ((Category.id_comp _).trans (Category.id_comp _))

end Homotopy

section Shift

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {L : C ⥤ D} {R : D ⥤ C} [L.Additive] (a : L ⊣ R)

/-- The unit of the adjunction on cochain complexes indexed by `ℤ` commutes with the shifts. -/
instance mapHomologicalComplex_unit_commShift :
    letI := a.right_adjoint_additive
    NatTrans.CommShift (a.mapHomologicalComplex (.up ℤ)).unit ℤ := by
  have := a.right_adjoint_additive
  refine ⟨fun n ↦ ?_⟩
  ext K i
  simp [Functor.commShiftIso_comp_hom_app]

variable [(HomotopyCategory.quotient C (.up ℤ)).IsLocalization (homotopyEquivalences C (.up ℤ))]
  [(HomotopyCategory.quotient D (.up ℤ)).IsLocalization (homotopyEquivalences D (.up ℤ))]

/-- The adjunction induced on the homotopy categories of cochain complexes indexed by `ℤ` is
compatible with the shifts. -/
instance mapHomotopyCategory_commShift :
    letI := a.right_adjoint_additive
    (a.mapHomotopyCategory (.up ℤ)).CommShift ℤ := by
  have := a.right_adjoint_additive
  refine Adjunction.CommShift.mk' _ _ ?_
  have h : Functor.whiskerLeft (HomotopyCategory.quotient C (.up ℤ))
      (a.mapHomotopyCategory (.up ℤ)).unit =
      (HomotopyCategory.quotient C (.up ℤ)).rightUnitor.hom ≫
      (HomotopyCategory.quotient C (.up ℤ)).leftUnitor.inv ≫
      Functor.whiskerRight (a.mapHomologicalComplex (.up ℤ)).unit _ ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft _ (R.mapHomotopyCategoryFactors _).inv ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (L.mapHomotopyCategoryFactors _).inv _ ≫
      (Functor.associator _ _ _).hom := by
    ext K
    simp [Functor.mapHomotopyCategoryFactors]
  have : NatTrans.CommShift (Functor.whiskerLeft (HomotopyCategory.quotient C (.up ℤ))
      (a.mapHomotopyCategory (.up ℤ)).unit) ℤ := by
    rw [h]
    infer_instance
  exact TauCeti.natTrans_commShift_of_whiskerLeft (HomotopyCategory.quotient C (.up ℤ))

end Shift

section Single

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive] (a : L ⊣ R)

/-- On the complex `X[n]` with a single nonzero term, the counit of the adjunction on cochain
complexes is the counit `L(R(X)) ⟶ X` placed in degree `n`. -/
lemma mapHomologicalComplex_map_mapCochainComplexSingleFunctor_inv_app_comp_counit_app
    (n : ℤ) (X : D) :
    (L.mapHomologicalComplex _).map ((R.mapCochainComplexSingleFunctor n).inv.app X) ≫
        (a.mapHomologicalComplex _).counit.app ((CochainComplex.singleFunctor D n).obj X) =
      (L.mapCochainComplexSingleFunctor n).hom.app (R.obj X) ≫
        (CochainComplex.singleFunctor D n).map (a.counit.app X) := by
  ext i
  by_cases hi : i = n
  · subst hi
    -- `CochainComplex.singleFunctor` abbreviates the single-complex functor, so its map
    -- is definitionally `HomologicalComplex.single.map`; expose that map for its component lemma.
    have e : (CochainComplex.singleFunctor D i).map (a.counit.app X) =
        (HomologicalComplex.single D (.up ℤ) i).map (a.counit.app X) := rfl
    simp [Functor.mapCochainComplexSingleFunctor, e, HomologicalComplex.single_map_f_self]
  · simp only [Functor.mapCochainComplexSingleFunctor, HomologicalComplex.comp_f,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_ne _ _ hi, zero_comp]
    exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) n X i hi).eq_of_tgt _ _

end Single

end CategoryTheory.Adjunction

open CategoryTheory CategoryTheory.Limits ZeroObject HomologicalComplex
open CochainComplex CochainComplex.HomComplex

universe v u w d

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- The Hom complex from an object in degree zero is the degreewise preadditive coyoneda complex.
Its differential is postcomposition with the differential of the target. -/
noncomputable def fromSingleZeroIsoPreadditiveCoyoneda (X : C) (K : CochainComplex C ℤ) :
    HomComplex ((singleFunctor C 0).obj X) K ≅
      ((preadditiveCoyoneda.obj (Opposite.op X)).mapHomologicalComplex (.up ℤ)).obj K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Cochain.fromSingleEquiv (zero_add n)).toAddCommGrpIso)
    (fun i j _ ↦ by
      apply AddCommGrpCat.hom_ext
      ext z
      obtain ⟨f, rfl⟩ := Cochain.fromSingleMk_surjective z i (zero_add i)
      -- isoOfComponents hides the two degreewise maps behind bundled Hom-complex morphisms.
      -- Expose their defining equivalences so the cochain differential lemma applies directly.
      change Cochain.fromSingleEquiv (zero_add i) (Cochain.fromSingleMk f (zero_add i)) ≫
          K.d i j =
        Cochain.fromSingleEquiv (zero_add j) (δ i j (Cochain.fromSingleMk f (zero_add i)))
      rw [Cochain.δ_fromSingleMk f (zero_add i) j j (zero_add j)]
      simp only [Cochain.fromSingleEquiv_fromSingleMk])

/-- The comparison evaluates a cochain at its only possible nonzero source component. -/
@[simp]
lemma fromSingleZeroIsoPreadditiveCoyoneda_hom_f_apply
    (X : C) (K : CochainComplex C ℤ) (n : ℤ)
    (z : Cochain ((singleFunctor C 0).obj X) K n) :
    DFunLike.coe (F := Cochain ((singleFunctor C 0).obj X) K n →+ (X ⟶ K.X n))
      ((fromSingleZeroIsoPreadditiveCoyoneda X K).hom.f n).hom z =
      Cochain.fromSingleEquiv (zero_add n) z := by
  -- isoOfComponents defines this component by the displayed fromSingleEquiv.
  rfl

private lemma fromSingleEquiv_postcomp
    {X : C} {K L : CochainComplex C ℤ} (g : K ⟶ L) {p q n : ℤ} (h : p + n = q)
    (z : Cochain ((singleFunctor C p).obj X) K n) :
    Cochain.fromSingleEquiv h (z.comp (.ofHom g) (add_zero n)) =
      Cochain.fromSingleEquiv h z ≫ g.f q := by
  obtain ⟨f, rfl⟩ := Cochain.fromSingleMk_surjective z q h
  rw [← Cochain.fromSingleMk_postcomp f h g]
  simp only [Cochain.fromSingleEquiv_fromSingleMk]

/-- The comparison commutes with postcomposition by a morphism of complexes. -/
lemma fromSingleZeroIsoPreadditiveCoyoneda_hom_f_naturality
    (X : C) (K L : CochainComplex C ℤ) (g : K ⟶ L) (n : ℤ)
    (z : Cochain ((singleFunctor C 0).obj X) K n) :
    (((Functor.mapHomologicalComplex
      (preadditiveCoyoneda.obj (Opposite.op X)) (.up ℤ)).map g).f n).hom
        (((fromSingleZeroIsoPreadditiveCoyoneda X K).hom.f n).hom z) =
      ((fromSingleZeroIsoPreadditiveCoyoneda X L).hom.f n).hom
        (z.comp (.ofHom g) (add_zero n)) := by
  -- The degreewise map of isoOfComponents is the fromSingleEquiv in its definition.
  change Cochain.fromSingleEquiv (zero_add n) z ≫ g.f n =
    Cochain.fromSingleEquiv (zero_add n) (z.comp (.ofHom g) (add_zero n))
  exact (fromSingleEquiv_postcomp g (zero_add n) z).symm

/-- The inverse comparison forms a cochain supported on the degree-zero source term. -/
@[simp]
lemma fromSingleZeroIsoPreadditiveCoyoneda_inv_f_apply
    (X : C) (K : CochainComplex C ℤ) (n : ℤ) (f : X ⟶ K.X n) :
    DFunLike.coe (F := (X ⟶ K.X n) →+ Cochain ((singleFunctor C 0).obj X) K n)
      ((fromSingleZeroIsoPreadditiveCoyoneda X K).inv.f n).hom f =
      Cochain.fromSingleMk f (zero_add n) := by
  -- isoOfComponents defines the inverse component by the inverse equivalence.
  change (Cochain.fromSingleEquiv (zero_add n)).symm f = _
  exact Cochain.fromSingleEquiv_symm_apply (h := zero_add n) f

end CochainComplex.HomComplex

namespace CategoryTheory.Adjunction

variable {D : Type d} [Category.{max v w} D] [Preadditive D] [HasZeroObject D]
  {L : AddCommGrpCat.{w} ⥤ D} {R : D ⥤ AddCommGrpCat.{w}} [hR : R.Additive]

include hR

/-- For an adjunction L ⊣ R from abelian groups with R additive, the Hom complex from
L.obj (AddCommGrpCat.of (ULift.{w} ℤ)), placed in degree zero, is isomorphic to the complex
obtained by applying R termwise to K and lifting its values to the universe of morphisms in D.
This holds for every cochain complex K. -/
noncomputable def homComplexULiftIntIso (adj : L ⊣ R)
    (K : CochainComplex D ℤ) :
    CochainComplex.HomComplex
        ((CochainComplex.singleFunctor D 0).obj
          (L.obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K ≅
      (Functor.mapHomologicalComplex
        (R ⋙ AddCommGrpCat.uliftFunctor.{v}) (.up ℤ)).obj K :=
  (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda
      (L.obj (AddCommGrpCat.of (ULift.{w} ℤ))) K) ≪≫
    (NatIso.mapHomologicalComplex (preadditiveCoyonedaObjULiftIntIso.{w, v, d} adj) (.up ℤ)).app K

/-- The comparison evaluates the adjoint of the degree-zero source component at one. -/
@[simp]
lemma homComplexULiftIntIso_hom_f_apply (adj : L ⊣ R)
    (K : CochainComplex D ℤ) (n : ℤ)
    (z : CochainComplex.HomComplex.Cochain
      ((CochainComplex.singleFunctor D 0).obj
        (L.obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K n) :
    DFunLike.coe
      (F := CochainComplex.HomComplex.Cochain
        ((CochainComplex.singleFunctor D 0).obj
          (L.obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K n →+ ULift.{v} (R.obj (K.X n)))
      ((homComplexULiftIntIso.{v, w, d} adj K).hom.f n).hom z =
      ULift.up ((adj.homEquiv _ _
        (Cochain.fromSingleEquiv (zero_add n) z)) (ULift.up 1)) := by
  -- Expose the component of the composite iso so the two component formulas apply in order.
  change ((preadditiveCoyonedaObjULiftIntIso.{w, v, d} adj).hom.app (K.X n)).hom
    (((CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda
      (L.obj (AddCommGrpCat.of (ULift.{w} ℤ))) K).hom.f n).hom z) = _
  exact (congrArg
    (((preadditiveCoyonedaObjULiftIntIso.{w, v, d} adj).hom.app (K.X n)).hom)
    (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda_hom_f_apply
      (L.obj (AddCommGrpCat.of (ULift.{w} ℤ))) K n z)).trans
    (preadditiveCoyonedaObjULiftIntIso_hom_app_apply.{w, v, d} adj (K.X n)
      (Cochain.fromSingleEquiv (zero_add n) z))

/-- The inverse comparison forms the cochain corresponding to the adjoint of a section. -/
@[simp]
lemma homComplexULiftIntIso_inv_f_apply (adj : L ⊣ R)
    (K : CochainComplex D ℤ) (n : ℤ) (s : ULift.{v} (R.obj (K.X n))) :
    DFunLike.coe
      (F := ULift.{v} (R.obj (K.X n)) →+
        CochainComplex.HomComplex.Cochain
          ((CochainComplex.singleFunctor D 0).obj
            (L.obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K n)
      ((homComplexULiftIntIso.{v, w, d} adj K).inv.f n).hom s =
      Cochain.fromSingleMk
        ((adj.homEquiv _ _).symm
          ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm s.down)) (zero_add n) := by
  -- The composite inverse exposes the additive inverse first, then the single-cochain inverse.
  change (Cochain.fromSingleEquiv (zero_add n)).symm
    (((preadditiveCoyonedaObjULiftIntIso.{w, v, d} adj).inv.app (K.X n)).hom s) = _
  exact (Cochain.fromSingleEquiv_symm_apply (h := zero_add n) _).trans
    (congrArg (fun f ↦ Cochain.fromSingleMk f (zero_add n))
      (preadditiveCoyonedaObjULiftIntIso_inv_app_apply adj (K.X n) s))

/-- The comparison commutes with postcomposition by morphisms of complexes. -/
lemma homComplexULiftIntIso_hom_f_naturality (adj : L ⊣ R)
    (K K' : CochainComplex D ℤ) (g : K ⟶ K') (n : ℤ)
    (z : CochainComplex.HomComplex.Cochain
      ((CochainComplex.singleFunctor D 0).obj
        (L.obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K n) :
    (R.map (g.f n)).hom (((homComplexULiftIntIso.{v, w, d} adj K).hom.f n).hom z).down =
      (((homComplexULiftIntIso.{v, w, d} adj K').hom.f n).hom
        (z.comp (.ofHom g) (add_zero n))).down := by
  have h₁ := homComplexULiftIntIso_hom_f_apply.{v, w, d} adj K n z
  have h₂ := homComplexULiftIntIso_hom_f_apply.{v, w, d} adj K' n
    (z.comp (.ofHom g) (add_zero n))
  calc
    _ = (R.map (g.f n)).hom
        ((adj.homEquiv _ _ (Cochain.fromSingleEquiv (zero_add n) z)) (ULift.up 1)) := by
          exact congrArg (fun t : ULift.{v} (R.obj (K.X n)) ↦
            (R.map (g.f n)).hom t.down) h₁
    _ = (adj.homEquiv _ _
        (Cochain.fromSingleEquiv (zero_add n) z ≫ g.f n)) (ULift.up 1) := by
          simpa only [ConcreteCategory.comp_apply] using
            (congrArg (fun f ↦ f (ULift.up 1))
              (adj.homEquiv_naturality_right
                (Cochain.fromSingleEquiv (zero_add n) z) (g.f n))).symm
    _ = (adj.homEquiv _ _
        (Cochain.fromSingleEquiv (zero_add n) (z.comp (.ofHom g) (add_zero n)))) (ULift.up 1) := by
          rw [fromSingleEquiv_postcomp g (zero_add n) z]
    _ = _ := by
      exact (congrArg ULift.down h₂).symm

end CategoryTheory.Adjunction
