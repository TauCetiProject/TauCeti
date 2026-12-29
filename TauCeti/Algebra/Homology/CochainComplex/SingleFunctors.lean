/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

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

/-- The degreewise comparison from a single complex commutes with postcomposition. -/
lemma fromSingleEquiv_postcomp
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
