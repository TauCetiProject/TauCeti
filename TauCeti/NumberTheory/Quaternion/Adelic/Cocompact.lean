/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Algebra
public import TauCeti.NumberTheory.Quaternion.Adelic.Character
import TauCeti.Algebra.Quaternion.MulMatrix
import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.NumberTheory.NumberField.Global.DivisionAlgebra.Cocompact
import TauCeti.Topology.Algebra.Algebra.Units

/-!
# The adelic quotients of a quaternion algebra

Let `F` be a number field, let `a, b ∈ Fˣ`, and let `D = ℍ[F,a,b]`, with adelic points
`D(𝔸) = ℍ[𝔸_F,a,b]`. Let `D(𝔸)¹` be the group of units of `D(𝔸)` whose reduced norm has idele norm
`1`. The rational units `Dˣ` form a discrete subgroup of `D(𝔸)ˣ` contained in `D(𝔸)¹`. If `D` is a
division algebra, the quotients `Dˣ \ D(𝔸)¹` and `Dˣ 𝔸ˣ \ D(𝔸)ˣ` are compact. These are the
results on base changes of a general `F`-algebra for the model `ℍ[𝔸_F,a,b]` of the adelic points and
the diagonal embedding `TauCeti.QuaternionAlgebra.adelicUnitEmbedding`.

The condition that `D` is a division algebra is stated as `IsDomain ℍ[F,a,b]`. It means that the
norm form is anisotropic (`QuaternionAlgebra.isDomain_iff_anisotropic_normForm`), and it holds for
totally definite `D` (`TauCeti.QuaternionAlgebra.isDomain_of_isTotallyDefinite`).

## Main definitions

* `TauCeti.QuaternionAlgebra.rationalUnitsSubgroupOfNormOne`: the group `Dˣ` as a subgroup of
  `D(𝔸)¹`.
* `TauCeti.QuaternionAlgebra.rationalUnitsMulIdeles`: the subgroup `Dˣ 𝔸ˣ` of `D(𝔸)ˣ`.

## Main results

* `TauCeti.QuaternionAlgebra.mem_normOneUnits_iff_ideleNorm_normForm`: `D(𝔸)¹` in terms of the
  reduced norm.
* `TauCeti.QuaternionAlgebra.adelicUnitEmbedding_mem_normOneUnits`: the product formula,
  `Dˣ ≤ D(𝔸)¹`.
* `TauCeti.QuaternionAlgebra.discreteTopology_range_adelicUnitEmbedding`: `Dˣ` is discrete in
  `D(𝔸)ˣ`, for every `D`.
* `TauCeti.QuaternionAlgebra.isClosed_rationalUnitsMulIdeles`: `Dˣ 𝔸ˣ` is closed in `D(𝔸)ˣ`, for
  every `D`.
* `TauCeti.QuaternionAlgebra.compactSpace_orbitRelQuotient_rationalUnitsSubgroupOfNormOne`,
  `TauCeti.QuaternionAlgebra.compactSpace_orbitRelQuotient_rationalUnitsMulIdeles`:
  `Dˣ \ D(𝔸)¹` and `Dˣ 𝔸ˣ \ D(𝔸)ˣ` are compact if `D` is a division algebra.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021), §27.6.
-/

public section

open Module MulAction NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing Quaternion
open _root_.QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

variable {F : Type*} [Field F] [NumberField F]

/-- A unit of a quaternion algebra over the adeles has algebra norm of idele norm `1` exactly when
its reduced norm has idele norm `1`: the algebra norm is the square of the reduced norm. -/
theorem mem_normOneUnits_iff_ideleNorm_normForm {c₁ c₂ c₃ : 𝔸[F]} {g : ℍ[𝔸[F],c₁,c₂,c₃]ˣ} :
    g ∈ normOneUnits F ℍ[𝔸[F],c₁,c₂,c₃] ↔
      ideleNorm (Units.map (normFormMonoidHom c₁ c₂ c₃) g) = 1 := by
  have h : Algebra.normUnits 𝔸[F] g = Units.map (normFormMonoidHom c₁ c₂ c₃) g ^ 2 :=
    Units.ext (by simp [Algebra.norm_quaternionAlgebra_apply])
  rw [mem_normOneUnits_iff, h, map_pow, sq_eq_one]

variable (a b : Fˣ)

/-- On units, the coefficientwise algebra homomorphism `ℍ[F,a,b] → ℍ[𝔸_F,a,b]` is the diagonal
embedding. -/
theorem unitsMap_mapAlgHom :
    Units.map (mapAlgHom F 𝔸[F] (a : F) 0 (b : F) rfl (map_zero _) rfl :
      ℍ[F,(a : F),(b : F)] →* ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) =
        adelicUnitEmbedding a b :=
  MonoidHom.ext fun γ ↦ Units.ext (by simp)

/-- **The product formula.** The rational units `ℍ[F,a,b]ˣ` have norm one in `ℍ[𝔸_F,a,b]ˣ`. -/
@[simp]
theorem adelicUnitEmbedding_mem_normOneUnits (γ : ℍ[F,(a : F),(b : F)]ˣ) :
    adelicUnitEmbedding a b γ ∈
      normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] := by
  rw [← unitsMap_mapAlgHom]
  exact unitsMap_mem_normOneUnits
    (isBaseChange_mapAlgHom F 𝔸[F] (a : F) 0 (b : F) rfl (map_zero _) rfl) γ

/-- The rational units `ℍ[F,a,b]ˣ` as a subgroup of the units of `ℍ[𝔸_F,a,b]` of norm one. No
rational unit is lost, by `TauCeti.QuaternionAlgebra.adelicUnitEmbedding_mem_normOneUnits`. This is
an abbreviation, like `TauCeti.AdelicPoints.rationalSubgroupOfNormOne`, so that the lemmas and
instances for `Subgroup.subgroupOf` apply to it. -/
noncomputable abbrev rationalUnitsSubgroupOfNormOne :
    Subgroup (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :=
  (adelicUnitEmbedding a b).range.subgroupOf _

/-- The subgroup `Dˣ 𝔸ˣ` of the units of `ℍ[𝔸_F,a,b]`, for `D = ℍ[F,a,b]`. Here `Dˣ` is the image
of the coefficientwise map, as for a general base change, so that the results on base changes apply.
It is also the range of `TauCeti.QuaternionAlgebra.adelicUnitEmbedding`, by
`TauCeti.QuaternionAlgebra.unitsMap_mapAlgHom`. -/
noncomputable abbrev rationalUnitsMulIdeles :
    Subgroup ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ :=
  (Units.map (mapAlgHom F 𝔸[F] (a : F) 0 (b : F) rfl (map_zero _) rfl :
    ℍ[F,(a : F),(b : F)] →* ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])).range ⊔
      (Units.map (algebraMap 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] :
        𝔸[F] →* ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])).range

variable [TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]

/-- **`Dˣ` is discrete in `D(𝔸)ˣ`**, for every quaternion algebra `D = ℍ[F,a,b]`. -/
instance discreteTopology_range_adelicUnitEmbedding :
    DiscreteTopology (adelicUnitEmbedding a b).range := by
  rw [← unitsMap_mapAlgHom]
  exact discreteTopology_range_unitsMap
    (isBaseChange_mapAlgHom F 𝔸[F] (a : F) 0 (b : F) rfl (map_zero _) rfl)

/-- **`Dˣ 𝔸ˣ` is closed in `D(𝔸)ˣ`**, for every quaternion algebra `D = ℍ[F,a,b]`. -/
instance isClosed_rationalUnitsMulIdeles : IsClosed (rationalUnitsMulIdeles a b :
    Set ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) :=
  (isBaseChange_mapAlgHom F 𝔸[F] (a : F) 0 (b : F) rfl (map_zero _)
    rfl).isClosed_range_unitsMap_sup_range_algebraMap (isClosed_principalSubgroup F)

section Division

variable [IsDomain ℍ[F,(a : F),(b : F)]]

/-- **`Dˣ \ D(𝔸)¹` is compact** for a quaternion division algebra `D = ℍ[F,a,b]`. -/
instance compactSpace_orbitRelQuotient_rationalUnitsSubgroupOfNormOne :
    CompactSpace (orbitRel.Quotient (rationalUnitsSubgroupOfNormOne a b)
      (normOneUnits F ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])) := by
  have h := compactSpace_orbitRelQuotient_normOneUnits
    (isBaseChange_mapAlgHom F 𝔸[F] (a : F) 0 (b : F) rfl (map_zero _) rfl)
  rwa [unitsMap_mapAlgHom] at h

/-- **`Dˣ 𝔸ˣ \ D(𝔸)ˣ` is compact** for a quaternion division algebra `D = ℍ[F,a,b]`. -/
instance compactSpace_orbitRelQuotient_rationalUnitsMulIdeles :
    CompactSpace (orbitRel.Quotient (rationalUnitsMulIdeles a b)
      ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) :=
  compactSpace_orbitRelQuotient_range_unitsMap_sup_range_algebraMap
    (isBaseChange_mapAlgHom F 𝔸[F] (a : F) 0 (b : F) rfl (map_zero _) rfl)

end Division

end TauCeti.QuaternionAlgebra
