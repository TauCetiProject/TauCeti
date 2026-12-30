/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.DivisionAlgebra.NormOne
public import TauCeti.NumberTheory.Quaternion.Adelic.Character
public import TauCeti.RepresentationTheory.Automorphic.RightTranslation
public import TauCeti.RepresentationTheory.Continuous.CentralCharacter
import TauCeti.Algebra.Quaternion.MulMatrix
import TauCeti.MeasureTheory.Group.QuotientMeasure.Discrete
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.DivisionAlgebra.Cocompact

/-!
# The discrete spectrum of a quaternion division algebra

Let `F` be a number field, let `a, b ∈ Fˣ`, and let `D = ℍ[F,a,b]`, with adelic points
`D(𝔸) = ℍ[𝔸_F,a,b]`. Let `D(𝔸)¹` be the group of units of `D(𝔸)` whose reduced norm has idele norm
`1`. If `D` is a division algebra, the quotients `Dˣ \ D(𝔸)¹` and `Dˣ 𝔸ˣ \ D(𝔸)ˣ` are compact. So
`L²(Dˣ \ D(𝔸)¹)`, with `D(𝔸)¹` acting by right translation, is a Hilbert direct sum of closed
irreducible subrepresentations, each isomorphism class occurring with finite multiplicity. The same
holds for the subspace on which a central subgroup acts through a given character.

The scalars of norm one are such a central subgroup
(`TauCeti.GlobalNumberFields.subgroupOf_range_unitsMap_algebraMap_le_center`). As
`D(𝔸)ˣ = 𝔸ˣ D(𝔸)¹`, a function on `Dˣ \ D(𝔸)ˣ` that transforms under `𝔸ˣ` by a character `ω` is
determined by its restriction to `D(𝔸)¹`, on which the scalars of norm one act through `ω`. For
unitary `ω`, the irreducible constituents of the space of square integrable functions of this kind
are the automorphic representations of `Dˣ` that the Jacquet–Langlands correspondence compares with
those of `GL₂`. For `GL₂` itself the quotient is not compact, and the `L²` space has a continuous
part.

The condition that `D` is a division algebra is stated as `IsDomain ℍ[F,a,b]`. It means that the
norm form is anisotropic (`QuaternionAlgebra.isDomain_iff_anisotropic_normForm`), and it holds for
totally definite `D` (`TauCeti.QuaternionAlgebra.isDomain_of_isTotallyDefinite`).

## Main definitions

* `TauCeti.QuaternionAlgebra.rationalUnitsOfNormOne`: the group `Dˣ` as a subgroup of `D(𝔸)¹`.

## Main results

* `TauCeti.QuaternionAlgebra.mem_normOneUnits_iff_ideleNorm_normForm`: `D(𝔸)¹` in terms of the
  reduced norm.
* `TauCeti.QuaternionAlgebra.discreteTopology_range_adelicUnitEmbedding`: `Dˣ` is discrete in
  `D(𝔸)ˣ`, for every `D`.
* `TauCeti.QuaternionAlgebra.compactSpace_orbitRelQuotient_rationalUnitsOfNormOne`,
  `TauCeti.QuaternionAlgebra.compactSpace_orbitRelQuotient_adelicUnits`: `Dˣ \ D(𝔸)¹` and
  `Dˣ 𝔸ˣ \ D(𝔸)ˣ` are compact if `D` is a division algebra.
* `TauCeti.QuaternionAlgebra.isDiscretelyDecomposable_centralWeight`,
  `TauCeti.QuaternionAlgebra.finiteDimensional_contIntertwiningMap_centralWeight`:
  the spectrum of `Dˣ \ D(𝔸)¹` with fixed central character is discrete, with finite
  multiplicities.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, LNM 114, Springer (1970), §14.
* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021), §27.6.
-/

public section

open MeasureTheory Module MulAction NumberField TauCeti.GlobalNumberFields
open scoped ContRepresentation NumberField.AdeleRing Quaternion
open _root_.QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

variable {F : Type*} [Field F] [NumberField F]

/-- A unit of a quaternion algebra over the adeles has algebra norm of idele norm `1` exactly when
its reduced norm has idele norm `1`: the algebra norm is the square of the reduced norm. -/
theorem mem_normOneUnits_iff_ideleNorm_normForm {c₁ c₂ c₃ : 𝔸[F]} {g : ℍ[𝔸[F],c₁,c₂,c₃]ˣ} :
    g ∈ normOneUnits F ℍ[𝔸[F],c₁,c₂,c₃] ↔
      ideleNorm (Units.map (normFormMonoidHom c₁ c₂ c₃) g) = 1 := by
  have h : Units.map (Algebra.norm 𝔸[F] : ℍ[𝔸[F],c₁,c₂,c₃] →* 𝔸[F]) g =
      Units.map (normFormMonoidHom c₁ c₂ c₃) g ^ 2 :=
    Units.ext (by simp [Algebra.norm_quaternionAlgebra_apply])
  rw [mem_normOneUnits_iff, h, map_pow, ← Units.val_inj, ← Units.val_inj, Units.val_pow_eq_pow_val,
    Units.val_one, pow_eq_one_iff_of_nonneg zero_le two_ne_zero]

variable (a b : Fˣ)

/-- On units, the coefficientwise algebra homomorphism `ℍ[F,a,b] → ℍ[𝔸_F,a,b]` is the diagonal
embedding. -/
theorem unitsMap_mapTwoParams :
    Units.map (mapTwoParams F 𝔸[F] (a : F) (b : F) :
      ℍ[F,(a : F),(b : F)] →* ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) =
        adelicUnitEmbedding a b :=
  MonoidHom.ext fun γ ↦ Units.ext (by simp)

/-- The rational units `ℍ[F,a,b]ˣ` as a subgroup of the units of `ℍ[𝔸_F,a,b]` of norm one, which
contain them by the product formula. -/
noncomputable abbrev rationalUnitsOfNormOne :
    Subgroup (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :=
  (adelicUnitEmbedding a b).range.subgroupOf _

variable [TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]

/-- **`Dˣ` is discrete in `D(𝔸)ˣ`**, for every quaternion algebra `D = ℍ[F,a,b]`. -/
instance discreteTopology_range_adelicUnitEmbedding :
    DiscreteTopology (adelicUnitEmbedding a b).range := by
  rw [← unitsMap_mapTwoParams]
  exact discreteTopology_range_unitsMap (isBaseChange_mapTwoParams F 𝔸[F] (a : F) (b : F))

/-- The units of `ℍ[𝔸_F,a,b]` of norm one form a locally compact group. -/
instance locallyCompactSpace_normOneUnits : LocallyCompactSpace
    (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :=
  (isClosed_normOneUnits F _).isClosedEmbedding_subtypeVal.locallyCompactSpace

section Division

variable [IsDomain ℍ[F,(a : F),(b : F)]]

/-- **`Dˣ \ D(𝔸)¹` is compact** for a quaternion division algebra `D = ℍ[F,a,b]`. -/
instance compactSpace_orbitRelQuotient_rationalUnitsOfNormOne :
    CompactSpace (orbitRel.Quotient (rationalUnitsOfNormOne a b)
      (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])) := by
  have h := compactSpace_orbitRelQuotient_normOneUnits
    (isBaseChange_mapTwoParams F 𝔸[F] (a : F) (b : F))
  rwa [unitsMap_mapTwoParams] at h

/-- **`Dˣ 𝔸ˣ \ D(𝔸)ˣ` is compact** for a quaternion division algebra `D = ℍ[F,a,b]`. -/
theorem compactSpace_orbitRelQuotient_adelicUnits :
    CompactSpace (orbitRel.Quotient ((adelicUnitEmbedding a b).range ⊔ (Units.map
      (algebraMap 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] : 𝔸[F] →*
        ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])).range : Subgroup _)
      ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) := by
  have h := compactSpace_orbitRelQuotient_units
    (isBaseChange_mapTwoParams F 𝔸[F] (a : F) (b : F))
  rwa [unitsMap_mapTwoParams] at h

variable [MeasurableSpace (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])]
  [BorelSpace (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])]

/-- For a quaternion division algebra `D = ℍ[F,a,b]`, the space `Dˣ \ D(𝔸)¹` carries a nonzero
finite right invariant measure. -/
theorem exists_smulInvariantMeasure_rationalUnitsOfNormOne :
    ∃ ν : Measure (orbitRel.Quotient (rationalUnitsOfNormOne a b)
        (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])),
      SMulInvariantMeasure (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])ᵐᵒᵖ
        _ ν ∧ IsFiniteMeasure ν ∧ ν ≠ 0 :=
  (rationalUnitsOfNormOne a b).exists_smulInvariantMeasure_isFiniteMeasure_ne_zero

variable (ν : Measure (orbitRel.Quotient (rationalUnitsOfNormOne a b)
    (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])))
  [SMulInvariantMeasure (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])ᵐᵒᵖ _ ν]
  [IsFiniteMeasure ν]
  {Z : Subgroup (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])}

/-- **The spectrum of a quaternion division algebra is discrete.** Let `D = ℍ[F,a,b]` be a division
algebra and `ν` a finite right invariant measure on `Dˣ \ D(𝔸)¹`. For a character `c` of a central
subgroup `Z` of `D(𝔸)¹`, the functions in `L²(Dˣ \ D(𝔸)¹, ν)` on which `Z` acts through `c` form a
Hilbert direct sum of closed irreducible subrepresentations. -/
theorem isDiscretelyDecomposable_centralWeight (hZ : Z ≤ Subgroup.center _)
    (c : Z →* ℂ) :
    ((lpRightTranslation (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])
      ℂ ℂ 2 ν).centralWeightSubrepresentation hZ c).IsDiscretelyDecomposable := by
  rw [ContRepresentation.centralWeightSubrepresentation_eq_subrepresentation]
  exact isUnitary_lpRightTranslation.isDiscretelyDecomposable_subrepresentation
    (rationalUnitsOfNormOne a b).isDiscretelyDecomposable_lpRightTranslation _

/-- **The spectrum of a quaternion division algebra has finite multiplicities.** Let `D = ℍ[F,a,b]`
be a division algebra and `ν` a finite right invariant measure on `Dˣ \ D(𝔸)¹`. For a character `c`
of a central subgroup `Z` of `D(𝔸)¹`, every irreducible unitary representation of `D(𝔸)¹` has finite
multiplicity in the part of `L²(Dˣ \ D(𝔸)¹, ν)` on which `Z` acts through `c`. -/
theorem finiteDimensional_contIntertwiningMap_centralWeight
    (hZ : Z ≤ Subgroup.center _) (c : Z →* ℂ) {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W]
    {σ : ContRepresentation ℂ (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) W}
    (hσ : σ.IsUnitary) (hirr : σ.IsTopologicallyIrreducible) :
    FiniteDimensional ℂ (σ →ⁱL (lpRightTranslation
      (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) ℂ ℂ 2
        ν).centralWeightSubrepresentation hZ c) := by
  have := (rationalUnitsOfNormOne a b).finiteDimensional_contIntertwiningMap_lpRightTranslation
    (ν := ν) hσ hirr
  rw [ContRepresentation.centralWeightSubrepresentation_eq_subrepresentation]
  exact ContRepresentation.finiteDimensional_contIntertwiningMap_subrepresentation _

end Division

end TauCeti.QuaternionAlgebra
