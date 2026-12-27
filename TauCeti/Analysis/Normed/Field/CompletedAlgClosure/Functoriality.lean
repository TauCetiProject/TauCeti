/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Field.CompletedAlgClosure.Transport

/-!
# Functoriality of completed algebraic closures

For a tower of complete ultrametric fields with compatible embeddings of their algebraic
closures, the isometric embeddings of completed algebraic closures compose. The compatibility
is expressed by a scalar tower on the algebraic closures themselves, since changing a lift
can change the map on completions by a Galois automorphism.
-/

public section

open UniformSpace

namespace TauCeti.SpectralAlgClosure

variable (K L M : Type*)

section Field

variable [Field K] [Field L] [Field M]

@[simp]
theorem mapOfAlgebra_self : mapOfAlgebra K K = RingHom.id _ := by
  ext x
  simp [mapOfAlgebra_apply]

/-- Compatible embeddings compose on the spectral norm synonyms. -/
theorem mapOfAlgebra_comp [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
    [Algebra (AlgebraicClosure L) (AlgebraicClosure M)]
    [Algebra (AlgebraicClosure K) (AlgebraicClosure M)]
    [IsScalarTower (AlgebraicClosure K) (AlgebraicClosure L) (AlgebraicClosure M)] :
    (mapOfAlgebra L M).comp (mapOfAlgebra K L) = mapOfAlgebra K M := by
  ext x
  simp [mapOfAlgebra_apply, ← IsScalarTower.algebraMap_apply]

end Field

variable [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L]
  [NontriviallyNormedField M] [CompleteSpace M] [IsUltrametricDist M]

@[simp]
theorem completionMapOfAlgebra_self : completionMapOfAlgebra K K = RingHom.id _ := by
  apply DFunLike.ext'
  refine Completion.ext (isometry_completionMapOfAlgebra K K).continuous continuous_id fun x ↦ ?_
  simp

/-- The completed embedding for a composite lift is the composite of the completed embeddings. -/
theorem completionMapOfAlgebra_comp [NormedAlgebra K L] [NormedAlgebra L M] [NormedAlgebra K M]
    [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
    [Algebra (AlgebraicClosure L) (AlgebraicClosure M)]
    [Algebra (AlgebraicClosure K) (AlgebraicClosure M)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]
    [IsScalarTower L (AlgebraicClosure L) (AlgebraicClosure M)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure M)]
    [IsScalarTower (AlgebraicClosure K) (AlgebraicClosure L) (AlgebraicClosure M)] :
    (completionMapOfAlgebra L M).comp (completionMapOfAlgebra K L) =
      completionMapOfAlgebra K M := by
  apply DFunLike.ext'
  refine Completion.ext ((isometry_completionMapOfAlgebra L M).continuous.comp
    (isometry_completionMapOfAlgebra K L).continuous)
    (isometry_completionMapOfAlgebra K M).continuous fun x ↦ ?_
  simp only [RingHom.comp_apply, completionMapOfAlgebra_coe]
  rw [← RingHom.comp_apply, mapOfAlgebra_comp]

end TauCeti.SpectralAlgClosure
