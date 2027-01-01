/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Adelic.Cocompact
public import TauCeti.RepresentationTheory.Automorphic.RightTranslation.Basic
public import TauCeti.RepresentationTheory.Continuous.CentralCharacter
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Group.Units

/-!
# The discrete spectrum of a quaternion division algebra

Let `F` be a number field, let `a, b ∈ Fˣ`, and let `D = ℍ[F,a,b]`, with adelic points
`D(𝔸) = ℍ[𝔸_F,a,b]`. Let `D(𝔸)¹` be the group of units of `D(𝔸)` whose reduced norm has idele norm
`1`. If `D` is a division algebra, the quotient `Dˣ \ D(𝔸)¹` is compact
(`TauCeti.QuaternionAlgebra.compactSpace_orbitRelQuotient_rationalUnitsSubgroupOfNormOne`). So
`L²(Dˣ \ D(𝔸)¹)`, with `D(𝔸)¹` acting by right translation, is a Hilbert direct sum of closed
irreducible subrepresentations, each isomorphism class occurring with finite multiplicity. The same
holds for the subspace on which a central subgroup acts through a given character.

The scalars of norm one are such a central subgroup
(`Subgroup.subgroupOf_range_unitsMap_algebraMap_le_center`). As
`D(𝔸)ˣ = 𝔸ˣ D(𝔸)¹`, a function on `Dˣ \ D(𝔸)ˣ` that transforms under `𝔸ˣ` by a character `ω` is
determined by its restriction to `D(𝔸)¹`, on which the scalars of norm one act through `ω`. For
unitary `ω`, the irreducible constituents of the space of square integrable functions of this kind
are the automorphic representations of `Dˣ` that the Jacquet–Langlands correspondence compares with
those of `GL₂`. That space, as a representation of `D(𝔸)ˣ`, and its one-dimensional constituents are
the subject of `TauCeti/NumberTheory/Quaternion/Adelic/CentralCharacterL2.lean`. For `GL₂` itself
the quotient is not compact, and the `L²` space has a continuous part.

The `L²` space is formed with any finite right invariant measure on `Dˣ \ D(𝔸)¹`. A nonzero one is
given by `Subgroup.exists_smulInvariantMeasure_isFiniteMeasure_ne_zero`, applied to
`TauCeti.QuaternionAlgebra.rationalUnitsSubgroupOfNormOne`.

## Main results

* `TauCeti.QuaternionAlgebra.isDiscretelyDecomposable_centralWeightSubrepresentation`,
  `TauCeti.QuaternionAlgebra.finiteDimensional_contIntertwiningMap_centralWeightSubrepresentation`:
  the spectrum of `Dˣ \ D(𝔸)¹` with fixed central character is discrete, with finite
  multiplicities.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, LNM 114, Springer (1970), §14.
-/

public section

open MeasureTheory Module MulAction NumberField TauCeti.GlobalNumberFields
open scoped ContRepresentation NumberField.AdeleRing Quaternion

namespace TauCeti.QuaternionAlgebra

variable {F : Type*} [Field F] [NumberField F] (a b : Fˣ)
  [IsDomain ℍ[F,(a : F),(b : F)]]
  [TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [MeasurableSpace (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])]
  [BorelSpace (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])]

variable (ν : Measure (orbitRel.Quotient (rationalUnitsSubgroupOfNormOne a b)
    (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])))
  [SMulInvariantMeasure (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])ᵐᵒᵖ _ ν]
  [IsFiniteMeasure ν]
  {Z : Subgroup (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])}

/-- **The spectrum of a quaternion division algebra is discrete.** Let `D = ℍ[F,a,b]` be a division
algebra and `ν` a finite right invariant measure on `Dˣ \ D(𝔸)¹`. For a character `c` of a central
subgroup `Z` of `D(𝔸)¹`, the functions in `L²(Dˣ \ D(𝔸)¹, ν)` on which `Z` acts through `c` form a
Hilbert direct sum of closed irreducible subrepresentations. -/
theorem isDiscretelyDecomposable_centralWeightSubrepresentation (hZ : Z ≤ Subgroup.center _)
    (c : Z →* ℂ) :
    ((lpRightTranslation (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])
      ℂ ℂ 2 ν).centralWeightSubrepresentation hZ c).IsDiscretelyDecomposable := by
  rw [ContRepresentation.centralWeightSubrepresentation_eq_subrepresentation]
  exact isUnitary_lpRightTranslation.isDiscretelyDecomposable_subrepresentation
    (rationalUnitsSubgroupOfNormOne a b).isDiscretelyDecomposable_lpRightTranslation _

/-- **The spectrum of a quaternion division algebra has finite multiplicities.** Let `D = ℍ[F,a,b]`
be a division algebra and `ν` a finite right invariant measure on `Dˣ \ D(𝔸)¹`. For a character `c`
of a central subgroup `Z` of `D(𝔸)¹`, every irreducible unitary representation of `D(𝔸)¹` has finite
multiplicity in the part of `L²(Dˣ \ D(𝔸)¹, ν)` on which `Z` acts through `c`. -/
theorem finiteDimensional_contIntertwiningMap_centralWeightSubrepresentation
    (hZ : Z ≤ Subgroup.center _) (c : Z →* ℂ) {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W]
    {σ : ContRepresentation ℂ (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) W}
    (hσ : σ.IsUnitary) (hirr : σ.IsTopologicallyIrreducible) :
    FiniteDimensional ℂ (σ →ⁱL (lpRightTranslation
      (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) ℂ ℂ 2
        ν).centralWeightSubrepresentation hZ c) := by
  have :=
    (rationalUnitsSubgroupOfNormOne a b).finiteDimensional_contIntertwiningMap_lpRightTranslation
      (ν := ν) hσ hirr
  rw [ContRepresentation.centralWeightSubrepresentation_eq_subrepresentation]
  exact ContRepresentation.finite_contIntertwiningMap_subrepresentation _

end TauCeti.QuaternionAlgebra
