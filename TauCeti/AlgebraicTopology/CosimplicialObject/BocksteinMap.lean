/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CosimplicialObject.ReductionSequence

/-!
# Naturality of the Bockstein on cosimplicial algebra cochains

A quasi-isomorphism of the integral cochains induces an isomorphism on
the complexes of reduced cohomology with the Bockstein differential.
Only regularity of the chosen scalar on the source and target terms is
needed here.
-/

public noncomputable section

open CategoryTheory HomologicalComplex AlgebraicTopology
open scoped Simplicial

namespace CommAlgCat

universe u v

variable {R : Type u} [CommRing R] (r : R) {X Y : CosimplicialObject (CommAlgCat.{v} R)}
  (a : X ⟶ Y)

/-- The morphism of coefficient sequences associated to a map of algebra diagrams. -/
@[expose] def reductionSequenceMap : reductionSequence r X ⟶ reductionSequence r Y :=
  let F : CommAlgCat.{v} R ⥤ ModuleCat.{v} R :=
    forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R)
  let f := (alternatingCofaceMapComplex _).map (Functor.whiskerRight a F)
  { τ₁ := f
    τ₂ := f
    τ₃ := (alternatingCofaceMapComplex _).map (Functor.whiskerRight
      (Functor.whiskerRight a (reduction (Ideal.span {r}))) F)
    comm₁₂ := by
      ext n x
      exact (map_smul (a.app ⦋n⦌).hom r x).symm
    comm₂₃ := by
      ext n x
      exact ConcreteCategory.congr_hom ((toReduction (Ideal.span {r})).naturality
        (a.app ⦋n⦌)) x }

variable (hX : ∀ i, IsSMulRegular (X.obj i) r)
  (hY : ∀ i, IsSMulRegular (Y.obj i) r)

/-- Naturality on reduced cohomology. -/
@[reassoc]
theorem reductionBockstein_naturality (i : ℕ) :
    reductionBockstein r hX i ≫ homologyMap (reductionSequenceMap r a).τ₃ (i + 1) =
      homologyMap (reductionSequenceMap r a).τ₃ i ≫ reductionBockstein r hY i :=
  (reductionSequence_shortExact r hX).bockstein_naturality (𝟙 _)
    (reductionSequence_shortExact r hY) (𝟙 _) (reductionSequenceMap r a)
    ((Category.id_comp (reductionSequenceMap r a).τ₂).trans
      (Category.comp_id (reductionSequenceMap r a).τ₂).symm) i (i + 1) rfl

/-- The complex of reduced cohomology with Bockstein differential. -/
abbrev reductionBocksteinComplex : CochainComplex (ModuleCat.{v} R) ℕ :=
  (reductionSequence_shortExact r hX).bocksteinComplex (𝟙 _)

theorem reductionBocksteinComplex_d (i : ℕ) :
    (reductionBocksteinComplex r hX).d i (i + 1) = reductionBockstein r hX i :=
  (reductionSequence_shortExact r hX).bocksteinComplex_d (𝟙 _) i (i + 1) rfl

/-- The comparison on Bockstein complexes. -/
@[expose] def reductionBocksteinMap :
    reductionBocksteinComplex r hX ⟶ reductionBocksteinComplex r hY :=
  (reductionSequence_shortExact r hX).bocksteinMap (𝟙 _)
    (reductionSequence_shortExact r hY) (𝟙 _) (reductionSequenceMap r a)
    ((Category.id_comp (reductionSequenceMap r a).τ₂).trans
      (Category.comp_id (reductionSequenceMap r a).τ₂).symm)

theorem reductionBocksteinMap_f (i : ℕ) :
    (reductionBocksteinMap r a hX hY).f i = homologyMap (reductionSequenceMap r a).τ₃ i := rfl

/-- Integral quasi-isomorphisms induce isomorphisms of Bockstein complexes. -/
theorem isIso_reductionBocksteinMap (ha : QuasiIso (reductionSequenceMap r a).τ₂) :
    IsIso (reductionBocksteinMap r a hX hY) := by
  have : QuasiIso (reductionSequenceMap r a).τ₃ :=
    HomologySequence.quasiIso_τ₃ (reductionSequenceMap r a)
      (reductionSequence_shortExact r hX) (reductionSequence_shortExact r hY) ha ha
  have : ∀ i, IsIso ((reductionBocksteinMap r a hX hY).f i) := fun i ↦
    (quasiIsoAt_iff_isIso_homologyMap _ i).mp (this.quasiIsoAt i)
  exact HomologicalComplex.Hom.isIso_of_components _

end CommAlgCat
