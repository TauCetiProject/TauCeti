/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.BaseChange.Comparison
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Ordered

/-!
# Base change for ordered Čech complexes

The ordered Čech complex is homotopy equivalent to the full complex extended to integer degrees.
Homology isomorphisms before and after scalar extension transfer bijectivity of base change.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry ComplexShape
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules

universe u v

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- If the comparison induces homology isomorphisms before and after scalar extension,
base change is bijective for `P` at `(n : ℤ)` iff for the full Čech complex at `n`. -/
lemma homologyBaseChange_bijective_iff_cech_of_quasiIsoAt
    {ι : Type u} [LinearOrder ι] (M : X.Modules) (U : ι → X.Opens)
    {S : Type v} [CommRing S] [Algebra R S]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (ψ : P ⟶ orderedCechComplex R U M)
    (n : ℕ) [QuasiIsoAt ψ (n : ℤ)]
    [QuasiIsoAt (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (.up ℤ)).map ψ) (n : ℤ)] :
    Function.Bijective (P.homologyBaseChange (CochainComplex.prev ℤ (n : ℤ))
      (CochainComplex.next ℤ (n : ℤ)) S) ↔
      Function.Bijective (((cechComplexFunctor U).obj
        ((sectionsBasePresheafFunctor R).obj M)).homologyBaseChange
          (rfl : (ComplexShape.up ℕ).prev n = _)
          (CochainComplex.next ℕ n) S) := by
  let F := ModuleCat.extendScalars (algebraMap R S)
  let θ := orderedCechComplexToExtend R U M
  have hθ := homotopyEquivalences_orderedCechComplexToExtend R U M
  have : QuasiIso θ := homotopyEquivalences_le_quasiIso _ _ _ hθ
  have : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map θ) :=
    homotopyEquivalences_le_quasiIso _ _ _
      (F.homotopyEquivalences_mapHomologicalComplex_map θ hθ)
  exact (HomologicalComplex.homologyBaseChange_bijective_iff_of_quasiIsoAt ψ
    (CochainComplex.prev ℤ (n : ℤ)) (CochainComplex.next ℤ (n : ℤ)) S).trans
    ((HomologicalComplex.homologyBaseChange_bijective_iff_of_quasiIsoAt θ
      (CochainComplex.prev ℤ (n : ℤ)) (CochainComplex.next ℤ (n : ℤ)) S).trans
      (HomologicalComplex.homologyBaseChange_bijective_extend_iff
        ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M))
        embeddingUpNat (embeddingUpNat_f n) rfl (CochainComplex.next ℕ n)
        (CochainComplex.prev ℤ (n : ℤ)) (CochainComplex.next ℤ (n : ℤ)) S))

end TauCeti.AlgebraicGeometry
