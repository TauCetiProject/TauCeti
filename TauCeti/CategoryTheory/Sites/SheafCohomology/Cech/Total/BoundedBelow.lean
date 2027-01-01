/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.MayerVietoris
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Augmentation
public import Mathlib.CategoryTheory.Abelian.Basic

import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Data.Int.Interval

/-!
# Bounded-below Čech totalization

A common strict lower bound on the coefficient complexes makes each total degree contain
only finitely many nonzero Čech summands. Termwise acyclic augmented Čech complexes then
make the canonical total augmentation a quasi-isomorphism. This applies to the restriction
`P(Y × -)` of a presheaf of complexes to a subterminal object `Y`, such as any object of a thin
category, mapping to a member of the family
(`TauCeti.CategoryTheory.quasiIso_cechTotalComplexAugmentation_prod_of_hom`).

## References

* The Stacks Project, Cohomology of Sheaves, Lemma 20.25.1 (tag 08BN): the bounded-below
  total Čech comparison.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex₂

universe w v u v' u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {A : Type u'} [Category.{v'} A] {ι : Type w} (U : ι → C)

section

variable [Preadditive A] [HasZeroObject A] [HasProducts.{w} A]
  (P : Cᵒᵖ ⥤ CochainComplex A ℤ)

private abbrev cechEvalXIso (q : ℤ) (p : ℕ) :
    (((cechComplexFunctor U).obj P).X p).X q ≅
      ((cechComplexFunctor U).obj (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) q)).X p :=
  (HomologicalComplex.eval A (ComplexShape.up ℕ) p).mapIso
    ((cechComplexFunctorMapIso U (HomologicalComplex.eval A (ComplexShape.up ℤ) q)).app P)

omit [HasZeroObject A] in
private lemma isZero_cechEvalX (b : ℤ)
    (hP : ∀ X q, q < b → IsZero ((P.obj X).X q)) (p : ℕ) (q : ℤ) (hq : q < b) :
    IsZero ((((cechComplexFunctor U).obj P).X p).X q) := by
  apply IsZero.of_iso _ (cechEvalXIso U P q p)
  apply IsZero.of_iso _ (cechXIso U
    (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) q) p)
  refine (IsZero.iff_id_eq_zero _).2 (Pi.hom_ext _ _ fun a ↦ ?_)
  exact (hP _ q hq).eq_of_tgt _ _

/-- The zero-extended Čech bicomplex vanishes in negative Čech degrees and below any
common lower bound on the coefficient complexes. -/
lemma isZero_cechComplexFunctor_extend_X (b : ℤ)
    (hP : ∀ X q, q < b → IsZero ((P.obj X).X q)) (p q : ℤ)
    (h : p < 0 ∨ q < b) :
    IsZero (((((cechComplexFunctor U).obj P).extend
      ComplexShape.embeddingUpNat).X p).X q) := by
  have hz (hp : p < 0) : IsZero (((((cechComplexFunctor U).obj P).extend
      ComplexShape.embeddingUpNat).X p).X q) := by
    apply (HomologicalComplex.eval A (ComplexShape.up ℤ) q).map_isZero
    apply ((cechComplexFunctor U).obj P).isZero_extend_X ComplexShape.embeddingUpNat p
    intro n hn
    -- The nonnegative-grading embedding sends a natural number to its integer cast.
    change (n : ℤ) = p at hn
    omega
  rcases h with hp | hq
  · exact hz hp
  · by_cases hp : 0 ≤ p
    · exact IsZero.of_iso (isZero_cechEvalX U P b hP p.toNat q hq)
        ((HomologicalComplex.eval A (ComplexShape.up ℤ) q).mapIso
          (((cechComplexFunctor U).obj P).extendXIso ComplexShape.embeddingUpNat
            (i := p.toNat) (by simpa using Int.toNat_of_nonneg hp)))
    · exact hz (by omega)

/-- On total degree `n`, the nonzero terms of the zero-extended Čech bicomplex have Čech
degree in `[0, n - b]`. In particular the support is empty when `n < b`. -/
lemma cechComplexFunctor_extend_support_subset (b : ℤ)
    (hP : ∀ X q, q < b → IsZero ((P.obj X).X q)) (n : ℤ) :
    {p : ℤ | ¬ IsZero (((((cechComplexFunctor U).obj P).extend
      ComplexShape.embeddingUpNat).X p).X (n - p))} ⊆ Set.Icc 0 (n - b) := by
  intro p hp
  constructor
  · by_contra h
    exact hp (isZero_cechComplexFunctor_extend_X U P b hP p (n - p) (Or.inl (by omega)))
  · by_contra h
    exact hp (isZero_cechComplexFunctor_extend_X U P b hP p (n - p) (Or.inr (by omega)))

variable {T : C} (hT : IsTerminal T)

private lemma extendedCechAugmentation_f_zero (q : ℤ) :
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      ((P.obj (op T)).X q)).inv ≫
      ((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
        ((P.obj (op T)).X q) 0 0 rfl).inv ≫
          HomologicalComplex.extendMap
            (cechAugmentation U hT (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) q))
              ComplexShape.embeddingUpNat).f 0 =
    (cechAugmentation U hT (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) q)).f 0 ≫
      (((cechComplexFunctor U).obj
        (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) q)).extendXIso
          ComplexShape.embeddingUpNat (i := 0) rfl).inv := by
  simp only [HomologicalComplex.comp_f]
  rw [HomologicalComplex.extendMap_f _ _ (i := 0) (i' := (0 : ℤ)) rfl,
    HomologicalComplex.extendSingleIso_inv_f ComplexShape.embeddingUpNat
      ((P.obj (op T)).X q) (0 : ℕ) (0 : ℤ) rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, CochainComplex.single₀ObjXSelf,
    Iso.refl_inv]
  dsimp only [Functor.comp_obj, HomologicalComplex.eval_obj, CochainComplex.single₀]
  simp only [Iso.inv_hom_id_assoc]
  exact Category.id_comp _

private lemma rowCoaugmentationUpInt_comp_extendedCechRowIso (q : ℤ) :
    rowCoaugmentationUpInt _ (cechTotalComplexAugmentationColumn U hT P)
        (cechTotalComplexAugmentationColumn_comp_d U hT P) q ≫
      (extendedCechRowIso U P q).hom =
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
      ((P.obj (op T)).X q) 0 0 rfl).inv ≫
        HomologicalComplex.extendMap
          (cechAugmentation U hT (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) q))
            ComplexShape.embeddingUpNat := by
  apply HomologicalComplex.from_single_hom_ext
  apply (cancel_epi (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    ((P.obj (op T)).X q)).inv).mp
  have hrow := extendedCechRowIso_hom_f U P q 0
  simp only [Int.natCast_zero] at hrow
  rw [HomologicalComplex.comp_f, rowCoaugmentationUpInt_f_zero_assoc,
    extendedCechAugmentation_f_zero, cechTotalComplexAugmentationColumn_f, hrow]
  simp only [HomologicalComplex.eval_map, Category.assoc]
  simp only [← HomologicalComplex.comp_f_assoc, Iso.inv_hom_id,
    HomologicalComplex.id_f, Category.id_comp]
  simpa only [HomologicalComplex.eval_map, cechComplexFunctorMapIso_hom] using
    (map_cechAugmentation_f_zero_comp_cechComplexFunctorMap_assoc U
      (HomologicalComplex.eval A (ComplexShape.up ℤ) q) hT P _)

end

section

variable [Abelian A] [HasProducts.{w} A] [HasCoproducts.{0} A]
  (P : Cᵒᵖ ⥤ CochainComplex A ℤ) {T : C} (hT : IsTerminal T)

/-- A presheaf of complexes with a common strict lower bound is computed by the total Čech
complex whenever every term has a quasi-isomorphic augmented Čech complex. -/
theorem quasiIso_cechTotalComplexAugmentation (b : ℤ)
    (hP : ∀ X q, q < b → IsZero ((P.obj X).X q))
    (hrows : ∀ q : ℤ, QuasiIso
      (cechAugmentation U hT (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) q))) :
    QuasiIso (cechTotalComplexAugmentation U hT P) := by
  have hfin (n : ℤ) : {p : ℤ | ¬ IsZero
      (((((cechComplexFunctor U).obj P).extend
        ComplexShape.embeddingUpNat).X p).X (n - p))}.Finite := by
    exact (Set.finite_Icc (0 : ℤ) (n - b)).subset
      (cechComplexFunctor_extend_support_subset U P b hP n)
  have hr (q : ℤ) : QuasiIso
      (rowCoaugmentationUpInt _ (cechTotalComplexAugmentationColumn U hT P)
        (cechTotalComplexAugmentationColumn_comp_d U hT P) q) := by
    have := hrows q
    have he : QuasiIso
        ((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
          ((P.obj (op T)).X q) 0 0 rfl).inv ≫
            HomologicalComplex.extendMap
              (cechAugmentation U hT (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) q))
                ComplexShape.embeddingUpNat) := by infer_instance
    rw [← rowCoaugmentationUpInt_comp_extendedCechRowIso] at he
    exact (quasiIso_iff_comp_right _ (extendedCechRowIso U P q).hom).1 he
  rw [cechTotalComplexAugmentation_def]
  exact quasiIso_totalCoaugmentationUpInt _ _ _ hfin hr

/-- **Restriction to an object mapping to a member has an acyclic augmented total Čech complex.**
If the subterminal object `Y` maps to a member of the family `U`, the augmentation of the total Čech
complex of `P(Y × -)` for `U` is a quasi-isomorphism, for a presheaf of complexes `P` vanishing
below a common degree. This is the total-complex form of `quasiIso_cechAugmentation_prod_of_hom`.
-/
theorem quasiIso_cechTotalComplexAugmentation_prod_of_hom (b : ℤ)
    (hP : ∀ X q, q < b → IsZero ((P.obj X).X q)) {Y : C} (hY : IsSubterminal Y) {i₀ : ι}
    (g : Y ⟶ U i₀) :
    QuasiIso (cechTotalComplexAugmentation U hT ((prod.functor.obj Y).op ⋙ P)) :=
  quasiIso_cechTotalComplexAugmentation U _ hT b (fun _ q hq ↦ hP _ q hq) fun q ↦
    quasiIso_cechAugmentation_prod_of_hom U hT (P ⋙ HomologicalComplex.eval A _ q) hY g

end

end TauCeti.CategoryTheory
