/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import TauCeti.Geometry.Manifold.Instances.Stiefel
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.Geometry.Manifold.Orientation.Stiefel

/-!
# Fundamental classes of Stiefel manifolds of two-frames

The Stiefel manifold `V₂(W)` of orthonormal two-frames of a real inner product space `W` of
dimension `n + 2` is a closed manifold of dimension `2n + 1`. Its orientation
`Orientation.stiefelTwoOrientation` gives it an integral fundamental class.

## Main results

* `TauCeti.exists_isFundamentalClass_stiefel_two`: `V₂(W)` has an integral fundamental class in
  degree `2n + 1`.
-/

public section

noncomputable section

open Module

namespace TauCeti

/-- **Stiefel manifolds of two-frames have integral fundamental classes.** If `W` has dimension
`n + 2`, the Stiefel manifold `V₂(W)`, of dimension `d = 2n + 1`, has an integral fundamental class,
that of its normal orientation `Orientation.stiefelTwoOrientation`. -/
theorem exists_isFundamentalClass_stiefel_two {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {n d : ℕ} (hW : finrank ℝ W = n + 2) (hd : d = 2 * n + 1) :
    ∃ μ : ((TopCat.toSSet.obj (TopCat.of (stiefel W 2))).homology (ModuleCat.of ℤ ℤ) d :
      ModuleCat.{0} ℤ), IsFundamentalClass μ := by
  subst hd
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_eq_succ hW
  have : Fact (finrank ℝ W = n + 1 + 1) := ⟨hW⟩
  have h2 : finrank ℝ (Fin 2 → W) = 2 * n + 4 := by
    rw [finrank_pi_fintype, Fin.sum_univ_two, hW]
    omega
  let o := (finBasisOfFinrankEq ℝ (Fin 2 → W) h2).orientation.stiefelTwoOrientation
  let h := o.toHomologicalOrientation finrank_stiefelTwoModel
  exact ⟨_, h.isFundamentalClass_intFundamentalClass finrank_stiefelTwoModel⟩

end TauCeti
