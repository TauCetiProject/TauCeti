/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AdicCompletion
public import TauCeti.Algebra.Homology.Homotopy
public import TauCeti.Algebra.Homology.Linear
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic

/-!
# Uniform annihilation on completed sums of complexes

Suppose a family of cochain complexes has scalar null-homotopies, possibly for
different scalars, all dividing a single element `f`. The homotopies combine on the
direct sum and persist under termwise adic completion. Its cohomology is therefore
killed by `f`, and principal décalage is acyclic whenever the completed terms are
`f`-torsion-free. This is the uniform annihilation step for the nonintegral
weight summands in the toric calculation of Bhatt–Morrow–Scholze, §8.
-/

public section

open CategoryTheory Limits HomologicalComplex

universe v u

variable {R : Type u} [CommRing R]

instance ModuleCat.adicCompletion_linear (I : Ideal R) :
    (ModuleCat.adicCompletion.{u, v} I).Linear R where
  map_smul := by
    intro M N r φ
    apply ModuleCat.hom_ext
    rw [ModuleCat.adicCompletion_map_hom, ModuleCat.hom_smul, ModuleCat.hom_smul,
      ModuleCat.adicCompletion_map_hom, map_smul, LinearMap.restrictScalars_smul]

namespace CochainComplex

variable {J : Type v} {C : J → CochainComplex (ModuleCat.{v} R) ℤ}
  {a : J → R} {f : R} (I : Ideal R)
  (s : ∀ j, Homotopy (a j • 𝟙 (C j)) 0) (ha : ∀ j, a j ∣ f)

/-- A uniform scalar contraction of the direct sum, constructed from scalar contractions
of the summands. -/
noncomputable def homotopySmulCoproduct : Homotopy (f • 𝟙 (∐ C)) 0 := by
  refine Homotopy.ofIsColimit (s := colimit.cocone (Discrete.functor C))
    (fun i ↦ isColimitOfPreserves (HomologicalComplex.eval _ _ i) (colimit.isColimit _)) ?_
  intro j
  let b := (ha j.as).choose
  have hb : a j.as * b = f := (ha j.as).choose_spec.symm
  refine (Homotopy.ofEq ?_).trans
    ((((s j.as).smul b).compRight (Sigma.ι C j.as)).trans (Homotopy.ofEq ?_))
  · change Sigma.ι C j.as ≫ (f • 𝟙 (∐ C)) = _
    rw [Linear.comp_smul, Category.comp_id, ← mul_smul, mul_comm, hb, Linear.smul_comp,
      Category.id_comp]
  · rw [smul_zero, zero_comp, comp_zero]

/-- The termwise adic completion of the sum of the weight complexes. -/
noncomputable abbrev completedCoproduct (C : J → CochainComplex (ModuleCat.{v} R) ℤ) :
    CochainComplex (ModuleCat.{v} R) ℤ :=
  ((ModuleCat.adicCompletion I).mapHomologicalComplex (ComplexShape.up ℤ)).obj (∐ C)

/-- Completion preserves a common chain homotopy, without any exactness hypothesis
on the completion functor. -/
noncomputable def homotopySmulCompletedCoproduct :
    Homotopy (f • 𝟙 (completedCoproduct I C)) 0 := by
  refine (Homotopy.ofEq ?_).trans
    (((ModuleCat.adicCompletion I).mapHomotopy (homotopySmulCoproduct s ha)).trans
      (Homotopy.ofEq ?_))
  · refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
    rw [Functor.mapHomologicalComplex_map_f, smul_f_apply, smul_f_apply, id_f, id_f,
      Functor.map_smul, CategoryTheory.Functor.map_id]
    rfl
  · rw [Functor.map_zero]

include s ha in
lemma smul_homology_completedCoproduct_eq_zero (n : ℤ)
    (x : (completedCoproduct I C).homology n) : f • x = 0 := by
  have h := (homotopySmulCompletedCoproduct I s ha).homologyMap_eq n
  rw [homologyMap_smul, homologyMap_id, homologyMap_zero] at h
  exact ConcreteCategory.congr_hom h x

include s ha in
lemma exactAt_principalDecalage_completedCoproduct
    (hC : ∀ n, IsSMulRegular ((completedCoproduct I C).X n) f) (n : ℤ) :
    ((completedCoproduct I C).principalDecalage f hC).ExactAt n :=
  (exactAt_principalDecalage_iff hC).2 (smul_homology_completedCoproduct_eq_zero I s ha n)

end CochainComplex
