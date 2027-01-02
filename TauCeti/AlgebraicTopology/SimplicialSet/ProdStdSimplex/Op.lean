/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Op

/-!
# Opposites of products of standard simplices

The opposite of a product of two standard simplices is identified with the same product by
reversing each coordinate. The projection formulas and double-opposite identity express this
identification in terms of the existing reversals of individual standard simplices.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.prodStdSimplex

/-- Reversing the order in both factors of a product of standard simplices identifies its
opposite with the same product. -/
noncomputable def opIso (m n : ℕ) : (Δ[m] ⊗ Δ[n] : SSet.{u}).op ≅ Δ[m] ⊗ Δ[n] :=
  CartesianMonoidalCategory.prodComparisonIso opFunctor.{u} _ _ ≪≫
    tensorIso (stdSimplex.opIso ⦋m⦌) (stdSimplex.opIso ⦋n⦌)

/-- The opposite product isomorphism reverses the first coordinate. -/
@[reassoc (attr := simp)]
lemma opIso_hom_fst (m n : ℕ) : (opIso.{u} m n).hom ≫ fst _ _ =
    opFunctor.map (fst _ _) ≫ (stdSimplex.opIso ⦋m⦌).hom := by
  simp [opIso, CartesianMonoidalCategory.prodComparisonIso_hom]

/-- The opposite product isomorphism reverses the second coordinate. -/
@[reassoc (attr := simp)]
lemma opIso_hom_snd (m n : ℕ) : (opIso.{u} m n).hom ≫ snd _ _ =
    opFunctor.map (snd _ _) ≫ (stdSimplex.opIso ⦋n⦌).hom := by
  simp [opIso, CartesianMonoidalCategory.prodComparisonIso_hom]

/-- The opposite product isomorphism acts on a simplex by reversing each of its components. -/
lemma opIso_hom_app_apply (m n : ℕ) {k : SimplexCategoryᵒᵖ}
    (x : (Δ[m] ⊗ Δ[n] : SSet.{u}).op.obj k) :
    (opIso.{u} m n).hom.app k x =
      ((stdSimplex.opIso ⦋m⦌).hom.app k (opObjEquiv.symm (opObjEquiv x).1),
        (stdSimplex.opIso ⦋n⦌).hom.app k (opObjEquiv.symm (opObjEquiv x).2)) :=
  Prod.ext congr(($(opIso_hom_fst.{u} m n)).app k x) congr(($(opIso_hom_snd.{u} m n)).app k x)

/-- The first projection of the inverse product isomorphism is the inverse simplex reversal. -/
@[reassoc (attr := simp)]
lemma opIso_inv_fst (m n : ℕ) : (opIso.{u} m n).inv ≫ opFunctor.map (fst _ _) =
    fst _ _ ≫ (stdSimplex.opIso ⦋m⦌).inv := by
  apply (cancel_epi (opIso m n).hom).1
  simp

/-- The second projection of the inverse product isomorphism is the inverse simplex reversal. -/
@[reassoc (attr := simp)]
lemma opIso_inv_snd (m n : ℕ) : (opIso.{u} m n).inv ≫ opFunctor.map (snd _ _) =
    snd _ _ ≫ (stdSimplex.opIso ⦋n⦌).inv := by
  apply (cancel_epi (opIso m n).hom).1
  simp

/-- The inverse of the opposite product isomorphism reverses each factor and then applies the
monoidal structure map of the opposite functor. -/
lemma opIso_inv (m n : ℕ) : (opIso.{u} m n).inv =
    ((stdSimplex.opIso ⦋m⦌).inv ⊗ₘ (stdSimplex.opIso ⦋n⦌).inv) ≫
      Functor.LaxMonoidal.μ opFunctor _ _ := by
  rw [opIso, Iso.trans_inv, tensorIso_inv, Functor.Monoidal.μ_of_cartesianMonoidalCategory]

/-- The composite of the two opposite product isomorphisms is the double-opposite isomorphism. -/
@[reassoc (attr := simp)]
lemma opFunctor_map_opIso_hom_comp_opIso_hom (m n : ℕ) :
    opFunctor.map (opIso.{u} m n).hom ≫ (opIso m n).hom =
      opFunctorCompOpFunctorIso.hom.app _ := by
  apply CartesianMonoidalCategory.hom_ext
  · have h := opFunctorCompOpFunctorIso.{u}.hom.naturality (fst (Δ[m] : SSet.{u}) Δ[n])
    simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map] at h
    rw [Category.assoc, opIso_hom_fst, ← CategoryTheory.Functor.map_comp_assoc,
      opIso_hom_fst, CategoryTheory.Functor.map_comp, Category.assoc,
      stdSimplex.opFunctor_map_opIso_hom_comp_opIso_hom, h]
  · have h := opFunctorCompOpFunctorIso.{u}.hom.naturality (snd (Δ[m] : SSet.{u}) Δ[n])
    simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map] at h
    rw [Category.assoc, opIso_hom_snd, ← CategoryTheory.Functor.map_comp_assoc,
      opIso_hom_snd, CategoryTheory.Functor.map_comp, Category.assoc,
      stdSimplex.opFunctor_map_opIso_hom_comp_opIso_hom, h]

/-- Reversing both coordinates twice gives the canonical double-opposite isomorphism. -/
@[reassoc (attr := simp)]
lemma opIso_inv_comp_opFunctor_map_opIso_inv (m n : ℕ) :
    (opIso.{u} m n).inv ≫ opFunctor.map (opIso m n).inv =
      opFunctorCompOpFunctorIso.inv.app _ := by
  apply (cancel_mono (opFunctorCompOpFunctorIso.{u}.hom.app (Δ[m] ⊗ Δ[n]))).1
  rw [Category.assoc, Iso.inv_hom_id_app, ← opFunctor_map_opIso_hom_comp_opIso_hom,
    ← CategoryTheory.Functor.map_comp_assoc]
  simp

end SSet.prodStdSimplex
