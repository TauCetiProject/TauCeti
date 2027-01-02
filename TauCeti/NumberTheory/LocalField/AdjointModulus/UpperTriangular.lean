/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.ModulusChar
public import TauCeti.NumberTheory.LocalField.AdjointModulus.Basic
public import TauCeti.NumberTheory.LocalField.Haar.Parabolic.Modulus
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Adjoint
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Topology
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.NumberTheory.LocalField.AdjointModulus.ModularCharacter

/-!
# The modular character of the upper triangular subgroup of `GLₙ` over a local field

Let `E` be a nonarchimedean local field and `Bₙ` the upper triangular subgroup of `GLₙ`. At
`b ∈ Bₙ(E)` the adjoint modulus of `Bₙ`, and hence the modular character of the locally compact
group `Bₙ(E)`, is

`δ_B(b) = ∏_{i < j} |bᵢᵢ| / |bⱼⱼ| = ∏ᵢ |bᵢᵢ| ^ (n - 1 - 2 i)`,

with the indices `i` running from `0` to `n - 1`. This is also the factor by which conjugation by
`b` scales Haar measure on the unipotent radical (`Subgroup.conjModulus`), so the two descriptions
of `δ_B` in the literature agree.

## Main results

* `TauCeti.LocalIntegration.adjointModulus_upperTriangular`,
  `TauCeti.LocalIntegration.adjointModulus_upperTriangular_eq_prod_zpow`: the adjoint modulus of
  `Bₙ`.
* `TauCeti.modularCharacter_upperTriangularGroup`,
  `TauCeti.modularCharacter_upperTriangularGroup_eq_prod_zpow`: the modular character of the group
  of invertible upper triangular matrices over `E`.
* `TauCeti.modularCharacter_upperTriangularGroup_eq_conjModulus`: it is the conjugation modulus of
  the unipotent radical.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5 and Lemma 1.5.1, p. 16.
-/

public section

open MeasureTheory TauCeti.GeneralLinear
open scoped NNReal TauCeti.PointTopology

universe u

namespace TauCeti

variable {k : Type u} {E : Type*} [CommRing k] [Field E] [Algebra k E] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E] {n : ℕ}

namespace LocalIntegration

/-- **The adjoint modulus of the upper triangular subgroup of `GLₙ`** is `|∏_{i < j} bᵢᵢ / bⱼⱼ|`. -/
theorem adjointModulus_upperTriangular
    (x : WithConv (UpperTriangular.coordinateHopfAlgebra k n →ₐ[k] E)) :
    adjointModulus k (UpperTriangular.coordinateHopfAlgebra k n) E x =
      (normalizedAbsoluteValue E (borelModulusChar (MonoidHom.id Eˣ)
        (UpperTriangularGroup.diag (UpperTriangular.pointsMulEquiv k n (A := E) x)) : Eˣ) :
          ℝ≥0) := by
  rw [adjointModulus_eq_normalizedAbsoluteValue_detChar,
    UpperTriangular.detChar_adjointRepresentation]

/-- The adjoint modulus of the upper triangular subgroup of `GLₙ` is
`∏ᵢ |bᵢᵢ| ^ (n - 1 - 2 i)`. -/
theorem adjointModulus_upperTriangular_eq_prod_zpow
    (x : WithConv (UpperTriangular.coordinateHopfAlgebra k n →ₐ[k] E)) :
    adjointModulus k (UpperTriangular.coordinateHopfAlgebra k n) E x =
      ∏ i, (normalizedAbsoluteValue E (UpperTriangularGroup.diag
        (UpperTriangular.pointsMulEquiv k n (A := E) x) i) : ℝ≥0) ^
          ((n : ℤ) - 1 - 2 * (i : ℤ)) := by
  rw [adjointModulus_upperTriangular, normalizedAbsoluteValue_borelModulusChar]
  simp only [← NNRat.coe_castHom, map_prod, map_zpow₀]

end LocalIntegration

/-- **The modular character of the group of invertible upper triangular matrices** over a local
field is `|∏_{i < j} bᵢᵢ / bⱼⱼ|`. -/
theorem modularCharacter_upperTriangularGroup (b : upperTriangularGroup (Fin n) E) :
    Measure.modularCharacter b =
      (normalizedAbsoluteValue E (borelModulusChar (MonoidHom.id Eˣ)
        (UpperTriangularGroup.diag b) : Eˣ) : ℝ≥0) := by
  obtain ⟨x, rfl⟩ := (UpperTriangular.pointsContinuousMulEquiv (k := E) (R := E) n).surjective b
  rw [ContinuousMulEquiv.modularCharacter_apply,
    LocalIntegration.modularCharacter_eq_adjointModulus,
    LocalIntegration.adjointModulus_upperTriangular,
    UpperTriangular.pointsContinuousMulEquiv_apply]

/-- The modular character of the group of invertible upper triangular matrices over a local field is
`∏ᵢ |bᵢᵢ| ^ (n - 1 - 2 i)`. -/
theorem modularCharacter_upperTriangularGroup_eq_prod_zpow (b : upperTriangularGroup (Fin n) E) :
    Measure.modularCharacter b =
      ∏ i, (normalizedAbsoluteValue E (UpperTriangularGroup.diag b i) : ℝ≥0) ^
        ((n : ℤ) - 1 - 2 * (i : ℤ)) := by
  rw [modularCharacter_upperTriangularGroup, normalizedAbsoluteValue_borelModulusChar]
  simp only [← NNRat.coe_castHom, map_prod, map_zpow₀]

/-- **The two descriptions of `δ_B` agree**: the modular character of the group of invertible upper
triangular matrices is the factor by which conjugation scales Haar measure on the subgroup of upper
unitriangular matrices. -/
theorem modularCharacter_upperTriangularGroup_eq_conjModulus
    (b : upperTriangularGroup (Fin n) E) :
    Measure.modularCharacter b =
      ((unitriangularSubgroup (id : Fin n → Fin n) E).conjModulus
        (Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup E id)
          (Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id) b)) :
            ℝ≥0) := by
  rw [modularCharacter_upperTriangularGroup, conjModulus_unitriangularSubgroup_id]

end TauCeti
