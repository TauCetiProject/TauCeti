/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Projective
public import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Group.ModularCharacter.ProperMap
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# `U(p, q)` and `PU(p, q)` are unimodular

For an invertible Hermitian matrix `A` over `ℂ`, the Cayley measure is a Haar measure on the unitary
group `U(A)` of the form with Gram matrix `A` which is invariant under translations on both sides
(`Matrix.unitaryGroupOf.isMulRightInvariant_cayleyMeasure`), so `U(A)` is unimodular: every left
Haar measure on `U(A)` is proportional to the Cayley measure, hence also right invariant. In
particular `U(p, q)` is unimodular.

The centre of `U(p, q)` is the group of unit scalars, which is compact, so the quotient map to
`PU(p, q)` is proper and the modular character of `PU(p, q)` is that of `U(p, q)`. Hence `PU(p, q)`
is unimodular: every Haar measure on it is invariant under right translation. For `p = Fin 1` and
`q = Fin n` this is the unimodularity of the holomorphic isometry group `PU(1, n)` of the complex
ball, with respect to which the covolume of a lattice is defined.

## Main results

* `Matrix.unitaryGroupOf.isMulRightInvariant_of_isHaarMeasure`: a Haar measure on `U(A)` is right
  invariant.
* `Matrix.unitaryGroupOf.modularCharacter_eq_one`: the modular character of `U(A)` is trivial.
* `TauCeti.Matrix.indefiniteUnitaryGroup.isCompact_center`: the centre of `U(p, q)` is compact.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.modularCharacter_eq_one`: `PU(p, q)` is
  unimodular.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.isMulRightInvariant`: every Haar measure on
  `PU(p, q)` is right invariant.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal

namespace Matrix.unitaryGroupOf

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

section Measure

variable [MeasurableSpace (unitaryGroupOf A)] [BorelSpace (unitaryGroupOf A)]

/-- **The unitary group of an invertible hermitian matrix is unimodular**: every left Haar measure
on it is right invariant. -/
theorem isMulRightInvariant_of_isHaarMeasure (hA : A.IsHermitian) (hA' : IsUnit A)
    (ν : Measure (unitaryGroupOf A)) [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by
  have := (isClosedEmbedding_val hA').locallyCompactSpace
  let μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ)) := addHaar
  have := isHaarMeasure_cayleyMeasure μ hA hA'
  have := isMulRightInvariant_cayleyMeasure μ hA hA'
  exact isMulRightInvariant_of_isHaarMeasure_of_isMulRightInvariant ν (cayleyMeasure A μ)

end Measure

/-- **The unitary group of a nondegenerate Hermitian form is unimodular**: the Cayley measure is a
Haar measure invariant under translations on both sides. -/
theorem modularCharacter_eq_one [LocallyCompactSpace (unitaryGroupOf A)] (hA : A.IsHermitian)
    (hA' : IsUnit A) : (modularCharacter : unitaryGroupOf A →* ℝ≥0) = 1 := by
  borelize ↥(unitaryGroupOf A)
  let μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ)) := addHaar
  have := isHaarMeasure_cayleyMeasure μ hA hA'
  have := isMulRightInvariant_cayleyMeasure μ hA hA'
  ext g
  rw [TauCeti.modularCharacter_apply,
    modularCharacterFun_eq_haarScalarFactor (cayleyMeasure A μ) g]
  simp only [map_mul_right_eq_self, haarScalarFactor_self, one_apply]

end Matrix.unitaryGroupOf

namespace TauCeti.Matrix

open LieAlgebra.Orthogonal

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

namespace indefiniteUnitaryGroup

/-- `U(p, q)` is unimodular. -/
theorem modularCharacter_eq_one :
    (modularCharacter : indefiniteUnitaryGroup p q ℂ →* ℝ≥0) = 1 :=
  Matrix.unitaryGroupOf.modularCharacter_eq_one isHermitian_indefiniteDiagonal
    isUnit_indefiniteDiagonal

/-- Every Haar measure on `U(p, q)` is invariant under right translation. -/
theorem isMulRightInvariant [MeasurableSpace (indefiniteUnitaryGroup p q ℂ)]
    [BorelSpace (indefiniteUnitaryGroup p q ℂ)] (μ : Measure (indefiniteUnitaryGroup p q ℂ))
    [μ.IsHaarMeasure] : μ.IsMulRightInvariant :=
  Matrix.unitaryGroupOf.isMulRightInvariant_of_isHaarMeasure isHermitian_indefiniteDiagonal
    isUnit_indefiniteDiagonal μ

/-- **The centre of `U(p, q)` is compact** over `ℝ` or `ℂ`: it is the image of the compact group of
unit scalars. -/
theorem isCompact_center {𝕜 : Type*} [RCLike 𝕜] :
    IsCompact (Subgroup.center (indefiniteUnitaryGroup p q 𝕜) :
      Set (indefiniteUnitaryGroup p q 𝕜)) := by
  have hcl : IsClosed (Subgroup.center (indefiniteUnitaryGroup p q 𝕜) :
      Set (indefiniteUnitaryGroup p q 𝕜)) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  refine isCompact_range_fromBlocksHom.of_isClosed_subset hcl fun g hg ↦ ?_
  rw [SetLike.mem_coe] at hg
  rw [center_eq_range_scalarHom] at hg
  obtain ⟨u, rfl⟩ := hg
  rw [SetLike.mem_coe, mem_range_fromBlocksHom_iff]
  ext i j
  simp [Matrix.toBlocks₂₁]

end indefiniteUnitaryGroup

namespace ProjectiveIndefiniteUnitaryGroup

/-- **`PU(p, q)` is unimodular.** For `p = Fin 1` and `q = Fin n` this is the unimodularity of the
group `PU(1, n)` of holomorphic isometries of the complex ball. -/
theorem modularCharacter_eq_one :
    (modularCharacter : ProjectiveIndefiniteUnitaryGroup p q ℂ →* ℝ≥0) = 1 :=
  (QuotientGroup.modularCharacter_eq_one_iff_of_isCompact
    indefiniteUnitaryGroup.isCompact_center).2 indefiniteUnitaryGroup.modularCharacter_eq_one

/-- **Every Haar measure on `PU(p, q)` is invariant under right translation.** -/
theorem isMulRightInvariant [MeasurableSpace (ProjectiveIndefiniteUnitaryGroup p q ℂ)]
    [BorelSpace (ProjectiveIndefiniteUnitaryGroup p q ℂ)]
    (μ : Measure (ProjectiveIndefiniteUnitaryGroup p q ℂ)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant :=
  isMulRightInvariant_of_modularCharacter_eq_one μ fun g ↦ by
    rw [modularCharacter_eq_one, one_apply]

end ProjectiveIndefiniteUnitaryGroup

end TauCeti.Matrix
