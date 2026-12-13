/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.HomotopyEquiv
public import TauCeti.Algebra.Homology.TotalComplex.Homotopy
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Augmentation
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Data.Int.Interval

/-!
# Total Čech complexes of finite families in thin categories

Let `C` be a thin category with finite products, for instance the open or the compact subsets of
a topological space, and let `P` be a presheaf of integer-graded cochain complexes on `C`. For a
family `U` indexed by a linearly ordered type, restriction to the strictly increasing tuples is a
homotopy equivalence from the Čech complex `Č(U, P)` to the ordered Čech complex `Čₒ(U, P)`
(`TauCeti.CategoryTheory.strictMonoCechComplexHomotopyEquiv`), a homotopy equivalence of complexes
of complexes. Extended by zero and totalized, it remains one, so the induced map of total
complexes `Tot Č(U, P) ⟶ Tot Čₒ(U, P)` is a quasi-isomorphism, without any boundedness.

For a finite family, the ordered Čech complex has only finitely many nonzero columns, so the
total complex of a quasi-isomorphism of bicomplexes into it is computed row by row. Hence, if the
augmented Čech complex `P(T) ⟶ Č(U, P)` is exact as a complex of complexes, then the total
augmentation `P(T) ⟶ Tot Č(U, P)` is a quasi-isomorphism
(`TauCeti.CategoryTheory.quasiIso_cechTotalComplexAugmentation_of_quasiIso`), however unbounded
the values of `P` are. This applies for instance when a member of the family receives a map from
`T` (`TauCeti.CategoryTheory.quasiIso_cechAugmentation_of_hom`): the Čech complexes of the
restrictions of a K-presheaf to the compact subsets of a member of a finite compact cover compute
its sections, which is the local case of Pardon's comparison of sections with compact-cover Čech
hypercohomology.

## Main results

* `TauCeti.CategoryTheory.quasiIso_cechTotalComplexAugmentation_of_quasiIso`: for a finite
  family in a thin category, an exact augmented Čech complex of complexes has a quasi-isomorphic
  total augmentation.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex₂

universe w v u v' u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] [Quiver.IsThin C]
  {A : Type u'} [Category.{v'} A] [Abelian A] [HasProducts.{w} A] [HasCoproducts.{0} A]
  {ι : Type w} (U : ι → C) {T : C} (hT : IsTerminal T) (P : Cᵒᵖ ⥤ CochainComplex A ℤ)

/-- Restriction to the strictly increasing tuples, extended by zero and totalized, is a
quasi-isomorphism `Tot Č(U, P) ⟶ Tot Čₒ(U, P)`: it is a homotopy equivalence. -/
instance quasiIso_total_map_extendMap_toStrictMonoCechComplex [LinearOrder ι] :
    QuasiIso (total.map (HomologicalComplex.extendMap
    ((toStrictMonoCechComplex U).app P) ComplexShape.embeddingUpNat) (ComplexShape.up ℤ)) := by
  have := (((strictMonoCechComplexHomotopyEquiv U P).extend
    ComplexShape.embeddingUpNat).totalMap (ComplexShape.up ℤ)).quasiIso_hom
  rwa [HomotopyEquiv.totalMap_hom, HomotopyEquiv.extend_hom,
    strictMonoCechComplexHomotopyEquiv_hom] at this

omit [HasFiniteProducts C] [Quiver.IsThin C] [Abelian A] [HasProducts.{w} A]
  [HasCoproducts.{0} A] in
/-- The ordered Čech complex of a finite family, extended by zero to the integers, vanishes in
negative degrees and in degrees at least the number of members. -/
lemma isZero_strictMonoCechComplexFunctor_obj_extend_X [HasFiniteProducts C] [Preorder ι]
    [Finite ι] {B : Type*} [Category* B] [Preadditive B] [HasProducts.{w} B] [HasZeroObject B]
    (P : Cᵒᵖ ⥤ B) (p : ℤ) (hp : p < 0 ∨ Nat.card ι ≤ p) :
    IsZero ((((strictMonoCechComplexFunctor U).obj P).extend ComplexShape.embeddingUpNat).X p) := by
  by_cases h0 : 0 ≤ p
  · exact IsZero.of_iso (isZero_strictMonoCechComplexFunctor_obj_X U (n := p.toNat) (by omega) P)
      (((strictMonoCechComplexFunctor U).obj P).extendXIso ComplexShape.embeddingUpNat
        (i := p.toNat) (by simpa using Int.toNat_of_nonneg h0))
  · exact ((strictMonoCechComplexFunctor U).obj P).isZero_extend_X _ p fun i hi ↦ by
      -- the nonnegative-grading embedding sends a natural number to its integer cast
      change (i : ℤ) = p at hi
      omega

omit [Quiver.IsThin C] [HasCoproducts.{0} A] in
/-- The zero-column map of the total Čech augmentation followed by restriction to the strictly
increasing tuples is the column zero of the zero extension of the ordered augmentation. -/
private lemma cechTotalComplexAugmentationColumn_comp_toStrictMonoCechComplex [LinearOrder ι] :
    cechTotalComplexAugmentationColumn U hT P ≫ (HomologicalComplex.extendMap
        ((toStrictMonoCechComplex U).app P) ComplexShape.embeddingUpNat).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P.obj (op T))).inv ≫
        ((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat (P.obj (op T)) 0 0
          rfl).inv ≫ HomologicalComplex.extendMap
            (cechAugmentation U hT P ≫ (toStrictMonoCechComplex U).app P)
              ComplexShape.embeddingUpNat).f 0 := by
  rw [HomologicalComplex.comp_f, HomologicalComplex.extendMap_f _ _ (i := 0) (i' := (0 : ℤ)) rfl,
    HomologicalComplex.extendMap_f _ _ (i := 0) (i' := (0 : ℤ)) rfl,
    HomologicalComplex.extendSingleIso_inv_f ComplexShape.embeddingUpNat _ (0 : ℕ) (0 : ℤ) rfl,
    cechTotalComplexAugmentationColumn_def]
  simp

/-- **Total augmentations of finite families.** Let `U` be a finite family in a thin category
with finite products and terminal object `T`, and `P` a presheaf of integer-graded cochain
complexes. If the augmented Čech complex `P(T) ⟶ Č(U, P)` is exact as a complex of complexes, then
the total augmentation `P(T) ⟶ Tot Č(U, P)` is a quasi-isomorphism. No boundedness of the values of
`P` is needed: the ordered Čech complex of a finite family has finitely many nonzero columns. -/
theorem quasiIso_cechTotalComplexAugmentation_of_quasiIso [Finite ι]
    [QuasiIso (cechAugmentation U hT P)] :
    QuasiIso (cechTotalComplexAugmentation U hT P) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let : LinearOrder ι := LinearOrder.lift' e e.injective
  let K := ((strictMonoCechComplexFunctor U).obj P).extend ComplexShape.embeddingUpNat
  -- the augmentation of the ordered Čech complex, extended by zero, as a morphism of bicomplexes
  let φ : (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (P.obj (op T)) ⟶ K :=
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat (P.obj (op T)) 0 0 rfl).inv ≫
      HomologicalComplex.extendMap (cechAugmentation U hT P ≫ (toStrictMonoCechComplex U).app P)
        ComplexShape.embeddingUpNat
  -- the ordered Čech complex vanishes in degrees `p ≥ n`, so its antidiagonals are finite
  have hfin (m : ℤ) : {p : ℤ | ¬ IsZero ((K.X p).X (m - p))}.Finite := by
    refine (Set.finite_Ico (0 : ℤ) (Nat.card ι)).subset fun p hp ↦ ?_
    by_contra hp'
    simp only [Set.mem_Ico, not_and, not_lt] at hp'
    exact hp ((HomologicalComplex.eval A _ _).map_isZero
      (isZero_strictMonoCechComplexFunctor_obj_extend_X U P p (by omega)))
  have := HomologicalComplex₂.quasiIso_totalCoaugmentationUpInt_of_quasiIso K φ hfin
  -- followed by the quasi-isomorphism `Tot Č(U, P) ⟶ Tot Čₒ(U, P)`, the total augmentation is
  -- the total coaugmentation of `φ`
  have h : QuasiIso (cechTotalComplexAugmentation U hT P ≫ total.map
      (HomologicalComplex.extendMap ((toStrictMonoCechComplex U).app P)
        ComplexShape.embeddingUpNat) (ComplexShape.up ℤ)) := by
    rw [cechTotalComplexAugmentation_def, totalCoaugmentationUpInt_total_map]
    convert this using 2
    exact cechTotalComplexAugmentationColumn_comp_toStrictMonoCechComplex U hT P
  exact (quasiIso_iff_comp_right _ _).1 h

end TauCeti.CategoryTheory
