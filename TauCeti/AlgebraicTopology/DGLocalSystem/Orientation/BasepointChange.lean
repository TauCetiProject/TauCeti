/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Orientation.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.RankOne.BasepointChange

/-!
# The orientation local systems at different basepoints

Let `M` be a topological manifold and `δ` a Moore path in `M` from `x` to `y`. This file proves that
moving the orientation local system `o_M` at `x` along `δ`
(`TauCeti.RankOneLocalSystem.changeBasepoint`) gives the orientation local system at `y`: the
orientation character of the loop `δ ⋆ β ⋆ δ⁻¹` at `x` is that of the loop `β` at `y`. The same
holds for the relative orientation local system `o_M ⊗ g^* o_{M'}` of a map `g : M → M'`.

## Main results

* `TauCeti.RankOneLocalSystem.changeBasepoint_orientation`: the orientation local system at `x`,
  moved along a path from `x` to `y`, is the one at `y`.
* `TauCeti.RankOneLocalSystem.changeBasepoint_orientation_mul_pullback`: the same for the relative
  orientation local system of a map.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 and Section 3.H.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.3.
-/

public section

open Module

universe w

namespace TauCeti.RankOneLocalSystem

variable {M E : Type w} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {d : ℕ}
  {R : Type*} [CommRing R]

/-- **The orientation local system does not depend on the basepoint**: moved along a Moore path
from `x` to `y`, the orientation local system at `x` is the orientation local system at `y`. -/
@[simp]
theorem changeBasepoint_orientation (hd : finrank ℝ E = d) {x y : M} (δ : MoorePathBetween M x y) :
    changeBasepoint R δ (orientation R hd x) = orientation R hd y :=
  monodromy_injective <| by
    rw [monodromy_changeBasepoint, monodromy_orientation, monodromy_orientation,
      MonoidHom.comp_assoc]
    refine congrArg _ (MonoidHom.ext fun γ ↦ ?_)
    rw [MonoidHom.comp_apply, ← orientationCharacter_fundamentalGroupMulEquivOfPath hd δ.toPath]
    exact congrArg _ (MulEquiv.apply_symm_apply _ γ)

/-- **The relative orientation local system does not depend on the basepoint**: moved along a Moore
path from `x` to `y`, the local system `o_M ⊗ g^* o_{M'}` at `x` is the one at `y`. -/
theorem changeBasepoint_orientation_mul_pullback {M' E' : Type w} [TopologicalSpace M']
    [T2Space M'] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [ChartedSpace E' M'] {d' : ℕ} (hd : finrank ℝ E = d) (hd' : finrank ℝ E' = d') {x y : M}
    (δ : MoorePathBetween M x y) (g : C(M, M')) :
    changeBasepoint R δ (orientation R hd x * pullback g rfl (orientation R hd' (g x))) =
      orientation R hd y * pullback g rfl (orientation R hd' (g y)) := by
  rw [map_mul, changeBasepoint_orientation, changeBasepoint_pullback, changeBasepoint_orientation]

end TauCeti.RankOneLocalSystem
