/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.ChangeDegree

/-!
# Doubling the degree of a homogeneous exponential

The first nontrivial level changes from one to two when the degree function doubles.
-/

noncomputable section

namespace TauCeti.PositiveDegrees

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [SMul ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  (s : KSSpace h) (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

example {n : N} {y : L}
    (hy : y ∈ ℒ n) (hy₀ : y ≠ 0) (hd : d.degree n = 1) :
    let x : Quotient (CompletedDiagram.consistentSetoid s d ℒ) :=
      Quotient.mk _ ⟨d.reconstruct s ℒ (d.expToCompletion ℒ y), d.isConsistent_reconstruct s ℒ _⟩
    let y₂ := d.consistentChangeDegreeEquiv s (d.scale 2) ℒ (d.scale_monoid 2).symm x
    CompletedDiagram.levelClass 1 x ≠ (d.finiteReconstructionEquiv s ℒ 1).symm 1 ∧
      CompletedDiagram.levelClass 1 y₂ = ((d.scale 2).finiteReconstructionEquiv s ℒ 1).symm 1 ∧
      CompletedDiagram.levelClass 2 y₂ ≠ ((d.scale 2).finiteReconstructionEquiv s ℒ 2).symm 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := d.levelClass_consistentChangeDegreeEquiv_reconstruct_expToCompletion_eq_one_iff
      s d ℒ rfl hy hy₀ 1
    rw [consistentChangeDegreeEquiv_refl, Equiv.refl_apply, hd] at h1
    rw [ne_eq, h1]
    norm_num
  · rw [d.levelClass_consistentChangeDegreeEquiv_reconstruct_expToCompletion_eq_one_iff
      s (d.scale 2) ℒ (d.scale_monoid 2).symm hy hy₀ 1, PositiveDegrees.scale_degree,
      hd]
    norm_num
  · rw [ne_eq,
      d.levelClass_consistentChangeDegreeEquiv_reconstruct_expToCompletion_eq_one_iff
        s (d.scale 2) ℒ (d.scale_monoid 2).symm hy hy₀ 2, PositiveDegrees.scale_degree, hd]
    norm_num

end TauCeti.PositiveDegrees
