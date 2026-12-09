/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.Limit
public import TauCeti.Algebra.Homology.TotalComplex.MappingCone
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.BoundedBelow
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Colimit

import Mathlib.Data.Int.Interval

/-!
# Bounded-below Čech hypercohomology: low degrees and quasi-isomorphisms

Let `P` be a presheaf of integer-graded complexes whose values all vanish below a common degree
`b`. Then every total Čech complex of `P` vanishes below `b`, so Čech hypercohomology of `P`
vanishes in degrees `n < b` (`TauCeti.CategoryTheory.isZero_cechHypercohomology_obj_of_lt`).

A morphism of such presheaves which is a quasi-isomorphism at every object induces a
quasi-isomorphism of total Čech complexes on every family, when the coefficient category has
exact products of the Čech shapes, as categories of modules do. Hence it induces isomorphisms on
Čech hypercohomology in every degree
(`TauCeti.CategoryTheory.isIso_cechHypercohomology_map_of_quasiIso`). The common lower bound
makes each antidiagonal of the Čech bicomplex finite, which the comparison of totals uses.

These are the formal properties that let Čech hypercohomology of bounded-below complexes be
computed from truncations and resolutions taken object by object.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25: total Čech complexes of bounded-below
  complexes of presheaves.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex₂

universe w t v v' u u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {A : Type u'} [Category.{v'} A]

section Vanishing

variable [Preadditive A] [HasZeroObject A] [HasProducts.{w} A] [HasCoproducts.{0} A]
  {ι : Type w} (U : ι → C)

/-- The total Čech complex of a presheaf of complexes vanishing below `b` vanishes below `b`. -/
lemma isZero_cechTotalComplexFunctor_obj_X (P : Cᵒᵖ ⥤ CochainComplex A ℤ) (b : ℤ)
    (hP : ∀ X q, q < b → IsZero ((P.obj X).X q)) (n : ℤ) (hn : n < b) :
    IsZero (((cechTotalComplexFunctor U).obj P).X n) := by
  rw [cechTotalComplexFunctor_obj, IsZero.iff_id_eq_zero]
  ext p q h
  simp only [ComplexShape.π_def] at h
  apply IsZero.eq_of_src
  exact isZero_cechComplexFunctor_extend_X U P b hP p q (by omega)

variable [CategoryWithHomology A] {J : Type t} [Preorder J] (E : J → FormalCoproduct.{w} C)
  (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i)) [HasColimitsOfShape J A]

/-- **Čech hypercohomology vanishes below the lower bound.** For a presheaf of complexes whose
values all vanish below `b`, Čech hypercohomology vanishes in every degree `n < b`, for any
system of families. -/
lemma isZero_cechHypercohomology_obj_of_lt (P : Cᵒᵖ ⥤ CochainComplex A ℤ) (b : ℤ)
    (hP : ∀ X q, q < b → IsZero ((P.obj X).X q)) (n : ℤ) (hn : n < b) :
    IsZero ((cechHypercohomology A E hE n).obj P) := by
  refine (IsZero.iff_id_eq_zero _).2 (cechHypercohomology_obj_hom_ext fun j ↦ ?_)
  have h := ShortComplex.isZero_homology_of_isZero_X₂ (((cechTotalComplexFunctor (E j).obj).obj
    P).sc n) (isZero_cechTotalComplexFunctor_obj_X (E j).obj P b hP n hn)
  exact h.eq_of_src _ _

end Vanishing

section Iso

variable [Preadditive A] [HasZeroObject A] [HasProducts.{w} A] [HasCoproducts.{0} A]
  [CategoryWithHomology A] {ι : Type w} (U : ι → C) {T : C} (hT : IsTerminal T)

/-- Whether the augmentation of the total Čech complex is a quasi-isomorphism is invariant under
isomorphisms of presheaves of complexes. -/
theorem quasiIso_cechTotalComplexAugmentation_of_iso {P Q : Cᵒᵖ ⥤ CochainComplex A ℤ}
    (e : P ≅ Q) (h : QuasiIso (cechTotalComplexAugmentation U hT P)) :
    QuasiIso (cechTotalComplexAugmentation U hT Q) := by
  have h' : QuasiIso (e.hom.app (op T) ≫ cechTotalComplexAugmentation U hT Q) := by
    rw [← cechTotalComplexAugmentation_naturality]
    infer_instance
  exact (quasiIso_iff_comp_left _ _).1 h'

end Iso

section QuasiIso

variable [Abelian A] [HasProducts.{w} A] [HasCoproducts.{0} A]

/-- **Total Čech complexes preserve objectwise quasi-isomorphisms.** A morphism of presheaves of
complexes vanishing below a common degree `b`, which is a quasi-isomorphism at every object,
induces a quasi-isomorphism of total Čech complexes, provided products of the Čech shapes are
exact in the coefficient category. -/
theorem quasiIso_cechTotalComplexFunctor_map {ι : Type w} (U : ι → C)
    [∀ n : ℕ, HasExactLimitsOfShape (Discrete (Fin (n + 1) → ι)) A]
    {P Q : Cᵒᵖ ⥤ CochainComplex A ℤ} (α : P ⟶ Q) (b : ℤ)
    (hP : ∀ X q, q < b → IsZero ((P.obj X).X q)) (hQ : ∀ X q, q < b → IsZero ((Q.obj X).X q))
    (hα : ∀ X, QuasiIso (α.app X)) :
    QuasiIso ((cechTotalComplexFunctor U).map α) := by
  have hfin (R : Cᵒᵖ ⥤ CochainComplex A ℤ) (hR : ∀ X q, q < b → IsZero ((R.obj X).X q))
      (n : ℤ) : {p : ℤ | ¬ IsZero (((((cechComplexFunctor U).obj R).extend
        ComplexShape.embeddingUpNat).X p).X (n - p))}.Finite :=
    (Set.finite_Icc 0 (n - b)).subset (cechComplexFunctor_extend_support_subset U R b hR n)
  rw [cechTotalComplexFunctor_map]
  refine quasiIso_total_map_of_finite_antidiagonals _ (hfin P hP) (hfin Q hQ) (.inl fun p ↦ ?_)
  by_cases hp : ∃ m : ℕ, (m : ℤ) = p
  · obtain ⟨m, rfl⟩ := hp
    rw [HomologicalComplex.extendMap_f _ _ (i := m) (i' := (m : ℤ)) rfl]
    -- in Čech degree `m` the map is the product of the components of `α`
    have : QuasiIso (((cechComplexFunctor U).map α).f m) :=
      TauCeti.quasiIso_pi_map (fun a : Fin (m + 1) → ι ↦ α.app (op (∏ᶜ fun j ↦ U (a j))))
        fun a ↦ hα _
    infer_instance
  · have hz (R : Cᵒᵖ ⥤ CochainComplex A ℤ) :=
      ((cechComplexFunctor U).obj R).isZero_extend_X ComplexShape.embeddingUpNat p
        fun m hm ↦ hp ⟨m, hm⟩
    have := isIso_of_source_target_iso_zero
      ((HomologicalComplex.extendMap ((cechComplexFunctor U).map α)
        ComplexShape.embeddingUpNat).f p) (hz P).isoZero (hz Q).isoZero
    infer_instance

variable {J : Type t} [Preorder J] (E : J → FormalCoproduct.{w} C)
  (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i)) [HasColimitsOfShape J A]
  [∀ (j : J) (n : ℕ), HasExactLimitsOfShape (Discrete (Fin (n + 1) → (E j).I)) A]

/-- **Čech hypercohomology inverts objectwise quasi-isomorphisms of bounded-below complexes.**
A morphism of presheaves of complexes vanishing below a common degree `b`, which is a
quasi-isomorphism at every object, induces isomorphisms on Čech hypercohomology in every
degree, provided products of the Čech shapes are exact in the coefficient category. -/
theorem isIso_cechHypercohomology_map_of_quasiIso {P Q : Cᵒᵖ ⥤ CochainComplex A ℤ} (α : P ⟶ Q)
    (b : ℤ) (hP : ∀ X q, q < b → IsZero ((P.obj X).X q))
    (hQ : ∀ X q, q < b → IsZero ((Q.obj X).X q)) (hα : ∀ X, QuasiIso (α.app X)) (n : ℤ) :
    IsIso ((cechHypercohomology A E hE n).map α) := by
  have (j : J) : IsIso (((cechHypercohomologyDiagram A E hE n).flip.map α).app j) := by
    have := quasiIso_cechTotalComplexFunctor_map (E j).obj α b hP hQ hα
    dsimp only [Functor.flip_map_app, cechHypercohomologyDiagram_obj, Functor.comp_map,
      HomologicalComplex.homologyFunctor_map]
    infer_instance
  have := NatIso.isIso_of_isIso_app ((cechHypercohomologyDiagram A E hE n).flip.map α)
  rw [cechHypercohomology_map]
  exact Functor.map_isIso colim _

end QuasiIso

end TauCeti.CategoryTheory
