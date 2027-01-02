/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.Extend

/-!
# Ordered Čech complexes of modules

The ordered Čech complex of a family of opens, built from strictly increasing tuples, is
homotopy equivalent to the full Čech complex. This module extends both complexes by zero to
integer degrees and proves that the comparison `orderedCechComplexToExtend` remains a
homotopy equivalence. In particular it is a quasi-isomorphism after every extension of scalars, and
so is its composite with any map to the ordered complex that is one
(`quasiIso_extendScalars_map_comp_orderedCechComplexToExtend`). For a finite family,
`isStrictlyLE_orderedCechComplex` shows that the ordered complex is zero in degrees at least the
size of the index type.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry ComplexShape
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules

universe u v

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] {ι : Type u}
  (U : ι → X.Opens) (M : X.Modules)

variable (R) in
/-- The ordered Čech complex of the `R`-modules of sections of `M` for an ordered family of opens
`U`, the complex of strictly increasing tuples of members of `U`, extended from `ℕ` to `ℤ` by zero
in negative degrees. -/
abbrev orderedCechComplex [LinearOrder ι] : CochainComplex (ModuleCat.{u} R) ℤ :=
  ((strictMonoCechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).extend
    embeddingUpNat

/-- In degrees at least the number of members of `U`, the ordered Čech complex is zero. -/
lemma isStrictlyLE_orderedCechComplex [LinearOrder ι] [Finite ι] :
    (orderedCechComplex R U M).IsStrictlyLE (Nat.card ι - 1) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact isZero_strictMonoCechComplexFunctor_obj_extend_X U _ i (by omega)

variable (R) in
/-- The comparison from the ordered Čech complex `Čₒ(U, M)` to the Čech complex `Č(U, M)`, both
extended from `ℕ` to `ℤ`: the extension of the inverse of
`TauCeti.CategoryTheory.strictMonoCechComplexHomotopyEquiv`. -/
def orderedCechComplexToExtend [LinearOrder ι] :
    orderedCechComplex R U M ⟶
      ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).extend
        embeddingUpNat :=
  HomologicalComplex.extendMap
    (strictMonoCechComplexHomotopyEquiv U ((sectionsBasePresheafFunctor R).obj M)).inv
    embeddingUpNat

variable (R) in
/-- `orderedCechComplexToExtend` is the extension from `ℕ` to `ℤ` of the inverse of
`TauCeti.CategoryTheory.strictMonoCechComplexHomotopyEquiv`. -/
lemma orderedCechComplexToExtend_def [LinearOrder ι] :
    orderedCechComplexToExtend R U M = HomologicalComplex.extendMap
      (strictMonoCechComplexHomotopyEquiv U ((sectionsBasePresheafFunctor R).obj M)).inv
      embeddingUpNat := (rfl)

variable (R) in
/-- The comparison from the ordered to the full Čech complex is a homotopy equivalence. -/
lemma homotopyEquivalences_orderedCechComplexToExtend [LinearOrder ι] :
    HomologicalComplex.homotopyEquivalences (ModuleCat R) (.up ℤ)
      (orderedCechComplexToExtend R U M) :=
  (HomologicalComplex.homotopyEquivalences_extendMap_iff _ embeddingUpNat).2
    ⟨(strictMonoCechComplexHomotopyEquiv U _).symm, rfl⟩

variable (R) in
/-- The comparison from the ordered to the full Čech complex is a quasi-isomorphism. -/
lemma quasiIso_orderedCechComplexToExtend [LinearOrder ι] :
    QuasiIso (orderedCechComplexToExtend R U M) :=
  homotopyEquivalences_le_quasiIso _ _ _ (homotopyEquivalences_orderedCechComplexToExtend R U M)

variable (R) in
/-- The comparison from the ordered to the full Čech complex is a quasi-isomorphism after extension
of scalars along any ring homomorphism `f : R → S`. -/
lemma quasiIso_extendScalars_map_orderedCechComplexToExtend [LinearOrder ι] {S : Type v}
    [CommRing S] (f : R →+* S) :
    QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map
      (orderedCechComplexToExtend R U M)) :=
  homotopyEquivalences_le_quasiIso _ _ _
    ((ModuleCat.extendScalars f).homotopyEquivalences_mapHomologicalComplex_map _
      (homotopyEquivalences_orderedCechComplexToExtend R U M))

variable {U M} in
/-- If a map `ψ` to the ordered Čech complex is a quasi-isomorphism after extension of scalars along
`f : R → S`, so is its composite with the comparison to the full Čech complex. -/
lemma quasiIso_extendScalars_map_comp_orderedCechComplexToExtend [LinearOrder ι] {S : Type v}
    [CommRing S] (f : R →+* S) {P : CochainComplex (ModuleCat.{u} R) ℤ}
    (ψ : P ⟶ orderedCechComplex R U M)
    [QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map ψ)] :
    QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map
      (ψ ≫ orderedCechComplexToExtend R U M)) := by
  have := quasiIso_extendScalars_map_orderedCechComplexToExtend R U M f
  rw [Functor.map_comp]
  infer_instance

end TauCeti.AlgebraicGeometry
