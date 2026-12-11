/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.ChangeDegree
public import TauCeti.Geometry.ScatteringDiagram.SkewLattice.Cone

/-!
# Completed BCH groups of a skew lattice datum

The coordinate degree of an adapted basis and a positive degree on its lattice cone
induce canonically isomorphic completed Baker–Campbell–Hausdorff groups.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.SkewLatticeDatum.AdaptedBasis

variable {N I : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  {d : SkewLatticeDatum N} (B : d.AdaptedBasis I)

/-- Canonical equivalence of completed BCH groups between `B.positiveDegrees` and any cone
grading on `B.posCone`. -/
def completedBCHGroupEquivOfCone [DecidableEq N] {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (ℒ : N → Submodule ℚ L) [GradedLieAlgebra ℒ] [IsPositiveGrading B.positiveDegrees ℒ]
    (δ : N →+ ℤ) (hδ : ∀ {n}, (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N) ∈ B.posCone → n ≠ 0 → 0 < δ n) :
    haveI := IsPositiveGrading.of_monoid_eq (ℒ := ℒ) (B.positiveDegrees_monoid_eq_ofCone δ hδ)
    B.positiveDegrees.completedBCHGroup ℒ ≃*
      (PositiveDegrees.ofCone B.isLatticeRational_posCone Toric.isIntegralLattice_mk_one δ
        hδ).completedBCHGroup ℒ :=
  haveI := IsPositiveGrading.of_monoid_eq (ℒ := ℒ) (B.positiveDegrees_monoid_eq_ofCone δ hδ)
  B.positiveDegrees.changeDegreeEquiv
    (PositiveDegrees.ofCone B.isLatticeRational_posCone Toric.isIntegralLattice_mk_one δ hδ) ℒ
    (B.positiveDegrees_monoid_eq_ofCone δ hδ)

/-- `B.completedBCHGroupEquivOfCone` is the change-of-degree equivalence along the equality of
allowed monoids `B.positiveDegrees_monoid_eq_ofCone`. -/
theorem completedBCHGroupEquivOfCone_def [DecidableEq N] {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (ℒ : N → Submodule ℚ L) [GradedLieAlgebra ℒ] [IsPositiveGrading B.positiveDegrees ℒ]
    (δ : N →+ ℤ) (hδ : ∀ {n}, (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N) ∈ B.posCone → n ≠ 0 → 0 < δ n) :
    haveI := IsPositiveGrading.of_monoid_eq (ℒ := ℒ) (B.positiveDegrees_monoid_eq_ofCone δ hδ)
    B.completedBCHGroupEquivOfCone ℒ δ hδ =
      B.positiveDegrees.changeDegreeEquiv
        (PositiveDegrees.ofCone B.isLatticeRational_posCone Toric.isIntegralLattice_mk_one δ hδ) ℒ
        (B.positiveDegrees_monoid_eq_ofCone δ hδ) :=
  (rfl)

end TauCeti.SkewLatticeDatum.AdaptedBasis
