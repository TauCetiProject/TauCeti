/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.NormalCrossings.NonCrossing
public import TauCeti.AlgebraicGeometry.Normalization.Normal

/-!
# Normalization of a strict normal crossings divisor

Let `C : X.SNCData` be a strict normal crossings datum on a scheme `X`, with branch scheme
`C.branches = ∐ i, (C.comp i).subscheme` and branch map `C.branchMap : C.branches ⟶ X`.

The finite unramified morphism `C.branchToDivisor : C.branches ⟶ C.divisor.subscheme`
identifies `C.branches` with the relative normalization of `C.divisor.subscheme` in its dense
non-crossing open locus `C.nonCrossingOpen` for transverse data.

* `IsTransverse.isModification_branchToDivisor` and
  `IsTransverse.isIso_normalizationDesc_branchToDivisor`: `C.branchToDivisor` is a finite
  modification and satisfies the universal property of the relative normalization of
  `C.divisor.subscheme` in `C.nonCrossingOpen`.

## References

* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.4).
-/

public section

open CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.SNCData

universe u

variable {X : Scheme.{u}} (C : X.SNCData)

/-- For a transverse datum, `C.branchToDivisor` is a modification. -/
theorem IsTransverse.isModification_branchToDivisor {C : X.SNCData} (hC : C.IsTransverse) :
    IsModification C.branchToDivisor where
  exists_isIso_morphismRestrict :=
    ⟨C.nonCrossingOpen, hC.dense_nonCrossingOpen,
      hC.dense_preimage_branchToDivisor_nonCrossingOpen, inferInstance⟩

/-- **Normalization of a strict normal crossings divisor.** For a transverse datum,
`C.branches` is canonically the relative normalization of `C.divisor.subscheme`
in the non-crossing locus. -/
theorem IsTransverse.isIso_normalizationDesc_branchToDivisor {C : X.SNCData} (hC : C.IsTransverse) :
    haveI := hC.quasiCompact_nonCrossingOpen_ι
    IsIso (C.nonCrossingOpen.ι.normalizationDesc C.nonCrossingToBranches C.branchToDivisor
      C.nonCrossingToBranches_branchToDivisor.symm) := by
  have := hC.isRegular_branches
  have := hC.quasiCompact_nonCrossingOpen_ι
  have : QuasiCompact (C.nonCrossingToBranches ≫ C.branchToDivisor) := by
    rw [C.nonCrossingToBranches_branchToDivisor]
    infer_instance
  have := QuasiCompact.of_comp C.nonCrossingToBranches C.branchToDivisor
  have : IsDominant C.nonCrossingToBranches := by
    rw [isDominant_iff, DenseRange, ← Scheme.Hom.coe_opensRange, C.opensRange_nonCrossingToBranches]
    exact hC.dense_preimage_branchToDivisor_nonCrossingOpen
  exact C.nonCrossingToBranches.isIso_normalizationDesc_of_isOpenImmersion C.branchToDivisor
    C.nonCrossingOpen.ι C.nonCrossingToBranches_branchToDivisor.symm

end AlgebraicGeometry.Scheme.SNCData
