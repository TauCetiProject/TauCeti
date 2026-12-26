/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import TauCeti.CategoryTheory.Adjunction.Additive

/-!
# Additive functors and the single functors of cochain complexes

For an additive functor `F : C ⥤ D`, Mathlib's `HomologicalComplex.singleMapHomologicalComplex`
identifies the termwise image of the complex `X[a]` concentrated in degree `a` with `(F X)[a]`.
This file shows that this comparison is compatible with the identifications
`(CochainComplex.singleFunctors C).shiftIso n a a' : X[a'][n] ≅ X[a]` for `n + a = a'`, and with
the commutation of `F` with the shift.

## Main results

* `CochainComplex.singleMapHomologicalComplex_inv_app_comp_shiftIso`: the comparison of single
  complexes commutes with the shift identifications.
* `CategoryTheory.Adjunction.homComplexULiftIntegersIso`: the Hom complex from a lifted integer
  generator compares with the lifted right-adjoint complex.

The integer comparison specializes the degreewise single-source equivalence and the additive
adjunction comparison. It is adapted from Paul-Lez/HodgeConjecture, commit
2ead713179628a3c738197d5996f51c8a9c886ac,
HodgeConjecture/Definitions/AlgebraicGeometry/Cohomology/GlobalSections.lean.
-/

public section

open CategoryTheory CategoryTheory.Limits ZeroObject

namespace CochainComplex

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive]

/-- **The comparison of single complexes commutes with shifts**: for `n + a = a'`, comparing
`F (X[a'])` with `(F X)[a']` and shifting by `n` agrees with identifying `X[a'][n] ≅ X[a]`,
comparing `F (X[a])` with `(F X)[a]`, and commuting `F` with the shift. -/
@[reassoc]
theorem singleMapHomologicalComplex_inv_app_comp_shiftIso (n a a' : ℤ) (h : n + a = a')
    (X : C) :
    (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) a).inv.app X ≫
        (F.mapHomologicalComplex (.up ℤ)).map
          (((singleFunctors C).shiftIso n a a' h).inv.app X) ≫
        ((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app _ =
      ((singleFunctors D).shiftIso n a a' h).inv.app (F.obj X) ≫
        ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) a').inv.app X)⟦n⟧' := by
  apply HomologicalComplex.from_single_hom_ext
  have h' : a + n = a' := by omega
  simp [singleFunctors, HomologicalComplex.singleMapHomologicalComplex, eqToHom_map, h']

end CochainComplex

open CategoryTheory Limits Opposite CochainComplex.HomComplex

namespace CategoryTheory.Adjunction

universe v w d

variable {D : Type d} [Category.{max v w} D] [Preadditive D] [HasZeroObject D]
  {L : AddCommGrpCat.{w} ⥤ D} {R : D ⥤ AddCommGrpCat.{w}} [hR : R.Additive]

include hR

/-- Hom from the degree-zero image of the lifted integers is the lifted right-adjoint
complex. This comparison holds for every complex. -/
noncomputable def homComplexULiftIntegersIso (adj : L ⊣ R)
    (K : CochainComplex D ℤ) :
    CochainComplex.HomComplex
        ((CochainComplex.singleFunctor D 0).obj
          (L.obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K ≅
      (Functor.mapHomologicalComplex
        (R ⋙ AddCommGrpCat.uliftFunctor.{v}) (.up ℤ)).obj K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n)).toAddCommGrpIso ≪≫
        (preadditiveCoyonedaObjULiftIntIso adj).app (K.X n))
    (fun i j _ ↦ by
      apply AddCommGrpCat.hom_ext
      ext z
      obtain ⟨f, rfl⟩ := Cochain.fromSingleMk_surjective z i (zero_add i)
      -- Expose the degreewise equivalences in the bundled component maps.
      change ((R ⋙ AddCommGrpCat.uliftFunctor.{v}).map
          (K.d i j)).hom
          (((preadditiveCoyonedaObjULiftIntIso adj).hom.app (K.X i)).hom
            (Cochain.fromSingleEquiv (zero_add i) (Cochain.fromSingleMk f (zero_add i)))) =
        ((preadditiveCoyonedaObjULiftIntIso adj).hom.app (K.X j)).hom
          (Cochain.fromSingleEquiv (zero_add j) (δ i j (Cochain.fromSingleMk f (zero_add i))))
      rw [Cochain.δ_fromSingleMk f (zero_add i) j j (zero_add j)]
      simp only [Cochain.fromSingleEquiv_fromSingleMk]
      exact (NatTrans.naturality_apply
        (preadditiveCoyonedaObjULiftIntIso adj).hom (K.d i j) f).symm)

/-- The comparison evaluates the adjoint of the degree-zero source component at one. -/
@[simp]
lemma homComplexULiftIntegersIso_hom_f_apply (adj : L ⊣ R)
    (K : CochainComplex D ℤ) (n : ℤ)
    (z : CochainComplex.HomComplex.Cochain
      ((CochainComplex.singleFunctor D 0).obj
        (L.obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K n) :
    DFunLike.coe
      (F := CochainComplex.HomComplex.Cochain
        ((CochainComplex.singleFunctor D 0).obj
          (L.obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K n →+ ULift.{v} (R.obj (K.X n)))
      ((adj.homComplexULiftIntegersIso K).hom.f n).hom z =
      ULift.up ((adj.homEquiv _ _ (Cochain.fromSingleEquiv (zero_add n) z)) (ULift.up 1)) := by
  change ((preadditiveCoyonedaObjULiftIntIso adj).hom.app (K.X n)).hom
    (Cochain.fromSingleEquiv (zero_add n) z) = _
  exact preadditiveCoyonedaObjULiftIntIso_hom_app_apply adj (K.X n)
    (Cochain.fromSingleEquiv (zero_add n) z)

/-- The inverse comparison constructs the cochain from the adjoint of the lifted section. -/
@[simp]
lemma homComplexULiftIntegersIso_inv_f_apply (adj : L ⊣ R)
    (K : CochainComplex D ℤ) (n : ℤ) (s : ULift.{v} (R.obj (K.X n))) :
    DFunLike.coe
      (F := ULift.{v} (R.obj (K.X n)) →+
        CochainComplex.HomComplex.Cochain
          ((CochainComplex.singleFunctor D 0).obj
            (L.obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K n)
      ((adj.homComplexULiftIntegersIso K).inv.f n).hom s =
      Cochain.fromSingleMk
        ((adj.homEquiv _ _).symm
          ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm s.down)) (zero_add n) := by
  change (Cochain.fromSingleEquiv (zero_add n)).symm
    (((preadditiveCoyonedaObjULiftIntIso adj).inv.app (K.X n)).hom s) = _
  exact (Cochain.fromSingleEquiv_symm_apply (h := zero_add n) _).trans
    (congrArg (fun f ↦ Cochain.fromSingleMk f (zero_add n))
      (preadditiveCoyonedaObjULiftIntIso_inv_app_apply adj (K.X n) s))

/-- The adjunction comparison commutes with postcomposition by morphisms of complexes. -/
lemma homComplexULiftIntegersIso_hom_f_naturality (adj : L ⊣ R)
    (K K' : CochainComplex D ℤ) (g : K ⟶ K') (n : ℤ)
    (z : CochainComplex.HomComplex.Cochain
      ((CochainComplex.singleFunctor D 0).obj
        (L.obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K n) :
    (R.map (g.f n)).hom (((adj.homComplexULiftIntegersIso K).hom.f n).hom z).down =
      (((adj.homComplexULiftIntegersIso K').hom.f n).hom
        (z.comp (.ofHom g) (add_zero n))).down := by
  -- The cochain equivalence is inverse to fromSingleMk, which commutes with postcomposition.
  have hSingle : Cochain.fromSingleEquiv (zero_add n) z ≫ g.f n =
      Cochain.fromSingleEquiv (zero_add n) (z.comp (.ofHom g) (add_zero n)) := by
    have h := Cochain.fromSingleMk_postcomp
      (Cochain.fromSingleEquiv (zero_add n) z) (zero_add n) g
    simpa using congrArg (Cochain.fromSingleEquiv (zero_add n)) h
  have hNat := (preadditiveCoyonedaObjULiftIntIso adj).hom.naturality_apply
    (g.f n) (Cochain.fromSingleEquiv (zero_add n) z)
  exact (congrArg ULift.down hNat.symm).trans
    (congrArg (fun f ↦ (((preadditiveCoyonedaObjULiftIntIso adj).hom.app (K'.X n)).hom f).down)
      hSingle)

end CategoryTheory.Adjunction
