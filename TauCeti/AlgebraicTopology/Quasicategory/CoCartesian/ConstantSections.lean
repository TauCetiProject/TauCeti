/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Sections
public import TauCeti.AlgebraicTopology.Quasicategory.Localization
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# CoCartesian sections of a constant family

For the projection of a product to its first factor, coCartesian sections identify with
functors out of the base inverting every edge. The localization universal property thus
identifies their quasicategory with functors out of the groupoid completion.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet

variable {B C : SSet.{u}} [C.Quasicategory]

private theorem coCartesianFibration_terminal_from (C : SSet.{u}) [C.Quasicategory] :
    CoCartesianFibration (stdSimplex.isTerminalObj₀.from C) := by
  let t := stdSimplex.isTerminalObj₀.{u}
  have := kanComplex_of_isTerminal t
  exact (categoricalFibration_iff_coCartesianFibration_of_kanComplex _).1
    ((categoricalFibration_iff_of_isTerminal _ t).2 inferInstance)

/-- The projection classifying a constant family of quasicategories is coCartesian. -/
instance coCartesianFibration_fst (B C : SSet.{u}) [C.Quasicategory] :
    CoCartesianFibration (fst B C) := by
  have := coCartesianFibration_terminal_from C
  exact CoCartesianFibration.of_isPullback
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct B C) stdSimplex.isTerminalObj₀).flip

/-- An edge in a product is coCartesian over the first factor exactly when its
projection to the second factor is an equivalence. -/
@[simp]
theorem Edge.isCoCartesian_fst_iff {x y : (B ⊗ C) _⦋0⦌} (e : Edge x y) :
    e.IsCoCartesian (fst B C) ↔ (e.map (snd B C)).IsEquivalence := by
  let t := stdSimplex.isTerminalObj₀.{u}
  have := coCartesianFibration_terminal_from C
  have sq : IsPullback (fst B C) (snd B C) (t.from B) (t.from C) :=
    .of_is_product' (tensorProductIsBinaryProduct B C) t
  exact (isCoCartesian_iff_map_of_isPullback sq.flip e).trans
    (isEquivalence_iff_isCoCartesian _ _ t).symm

namespace coCartesianSections

variable (B C)

/-- A section of the product projection is coCartesian exactly when the corresponding
functor to the second factor takes all edges to equivalences. -/
lemma mem_fst_iff (s : (coherentSections (fst B C) : SSet) _⦋0⦌) :
    s ∈ (coCartesianSections (fst B C)).obj _ ↔
      (ihomOver.fstIso (𝟙 B) C).hom.app _ s ∈
        (functorsInverting (C := B) Set.univ C).obj _ := by
  rw [mem_coCartesianSections_obj_zero_iff, mem_functorsInverting_obj_zero_iff,
    ihomOver.fstIso_hom, NatTrans.comp_app_apply, ihomObj₀Equiv_ihom_map_app]
  have ha : (ihomOver.obj₀Equiv s).val = ihomObj₀Equiv B (B ⊗ C)
      ((ihomOver (fst B C) (𝟙 B)).ι.app _ s) := ihomOver.obj₀Equiv_apply_coe s
  rw [ha]
  constructor
  · intro h w _
    exact (Edge.isCoCartesian_fst_iff _).1 (h (Edge.mk' w))
  · intro h x y e
    apply (Edge.isCoCartesian_fst_iff _).2
    exact (Edge.isEquivalence_iff_of_edge_eq (by rw [Edge.map_edge, Edge.mk'_edge]; rfl)).1
      (h e.edge (Set.mem_univ _))

private lemma preimage_fst :
    (functorsInverting (C := B) Set.univ C).preimage (ihomOver.fstIso (𝟙 B) C).hom =
      coCartesianSections (fst B C) := by
  rw [functorsInverting_def, preimage_fullEnhancedSubcategory,
    coCartesianSections_eq_fullEnhancedSubcategory]
  apply congrArg (fullEnhancedSubcategory _)
  funext s
  apply propext
  have h := mem_fst_iff B C s
  rw [mem_coCartesianSections_obj_zero_iff, mem_functorsInverting_obj_zero_iff] at h
  exact h.symm

/-- CoCartesian sections of the constant family with fibre `C` form the full
subcategory of `Fun(B, C)` on the functors inverting every edge. -/
noncomputable def fstIso : (coCartesianSections (fst B C) : SSet) ≅
    (functorsInverting (C := B) Set.univ C : SSet) :=
  (Subcomplex.isoOfPreimageEq (ihomOver.fstIso (𝟙 B) C).symm (preimage_fst B C)).symm

@[reassoc (attr := simp)]
lemma fstIso_hom_ι : (fstIso B C).hom ≫ (functorsInverting (C := B) Set.univ C).ι =
    (coCartesianSections (fst B C)).ι ≫ (ihomOver.fstIso (𝟙 B) C).hom :=
  Subcomplex.isoOfPreimageEq_inv_ι _ (preimage_fst B C)

/-- CoCartesian sections over a constant family are functors from the localization
of the base at all its edges. -/
theorem equivalence_of_isLocalization {L : SSet.{u}} {f : B ⟶ L}
    (hf : IsLocalization f Set.univ) :
    Nonempty (Bicategory.Equivalence (⟨(ihom L).obj C, inferInstance⟩ : QCat.{u})
      (⟨coCartesianSections (fst B C), inferInstance⟩ : QCat.{u})) := by
  let i : (⟨functorsInverting (C := B) Set.univ C, inferInstance⟩ : QCat.{u}) ≅
      ⟨coCartesianSections (fst B C), inferInstance⟩ :=
    ObjectProperty.isoMk _ (fstIso B C).symm
  have h := (hf.isCategoricalEquivalence C).comp (.of_isIso i.hom)
  exact ⟨((QCat.isCategoricalEquivalence_iff_exists_equivalence _).1 h).choose⟩

end coCartesianSections

omit [C.Quasicategory] in
private lemma isEquivalence_map_interval {f : (Δ[1] : SSet.{u}) ⟶ C}
    (h : (Edge.mk' (f.app _ (stdSimplex.edge 1 0 1 (Fin.zero_le _)))).IsEquivalence)
    {x y : (Δ[1] : SSet.{u}) _⦋0⦌} (e : Edge x y) : (e.map f).IsEquivalence := by
  by_cases hxy : x = y
  · subst y
    rw [Subsingleton.elim e (Edge.id x)]
    exact (Edge.isEquivalence_id x).map f
  have hlt : e.edge 0 < e.edge 1 := by
    refine lt_of_le_of_ne (stdSimplex.monotone_apply e.edge (by decide)) ?_
    rw [stdSimplex.edge_edge_apply_zero, stdSimplex.edge_edge_apply_one]
    exact fun hh ↦ hxy (stdSimplex.obj₀Equiv.injective hh)
  have he : e.edge = stdSimplex.edge 1 0 1 (Fin.zero_le _) := by
    have hfin : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 := by decide
    exact stdSimplex.ext _ _ (Fin.forall_fin_two.2 (hfin _ _ hlt))
  exact (Edge.isEquivalence_iff_of_edge_eq (by rw [Edge.mk'_edge, Edge.map_edge, he])).1 h

/-- Functors out of the interval inverting every edge form the quasicategory of
equivalences. -/
lemma functorsInverting_univ_stdSimplex_one (C : SSet.{u}) :
    functorsInverting (C := Δ[1]) Set.univ C = isom C := by
  rw [functorsInverting_def, isom_def]
  apply congrArg (fullEnhancedSubcategory _)
  funext v
  apply propext
  constructor
  · intro h
    exact (Edge.isEquivalence_iff_of_edge_eq (by
      rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge])).1
      (h (stdSimplex.edge 1 0 1 (Fin.zero_le _)) (Set.mem_univ _))
  · intro h w _
    exact isEquivalence_map_interval h _

namespace coCartesianSections

/-- The section quasicategory over a constant interval is isomorphic to the
quasicategory of equivalences in the fibre. -/
noncomputable def intervalIso (C : SSet.{u}) [C.Quasicategory] :
    (coCartesianSections (fst Δ[1] C) : SSet) ≅ (isom C : SSet) :=
  fstIso Δ[1] C ≪≫ eqToIso (by rw [functorsInverting_univ_stdSimplex_one])

/-- Evaluation at either endpoint identifies the coCartesian sections over a
constant interval with the fibre, up to categorical equivalence. -/
theorem interval_isCategoricalEquivalence (C : SSet.{u}) [C.Quasicategory] (i : Fin 2) :
    QCat.IsCategoricalEquivalence
      (X := ⟨coCartesianSections (fst Δ[1] C), inferInstance⟩) (Y := ⟨C, inferInstance⟩)
      (ObjectProperty.homMk ((intervalIso C).hom ≫ (isom C).ι ≫
        evalAt (stdSimplex.obj₀Equiv.symm i) C)) := by
  let e : (⟨coCartesianSections (fst Δ[1] C), inferInstance⟩ : QCat.{u}) ≅
      ⟨isom C, inferInstance⟩ := ObjectProperty.isoMk _ (intervalIso C)
  have h : QCat.IsCategoricalEquivalence (X := ⟨isom C, inferInstance⟩)
      (Y := ⟨C, inferInstance⟩)
      (ObjectProperty.homMk ((isom C).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm i) C)) :=
    .of_rlp_monomorphisms (isom.rlp_evalAt i)
  exact (QCat.IsCategoricalEquivalence.of_isIso e.hom).comp h

end coCartesianSections

end SSet
