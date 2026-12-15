/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.LatticeInterpolation
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic

/-!
# Rademacher bounds of tensor-hat extensions

Tensor-hat interpolation of an operator-valued lattice symbol preserves every admissible
finite-family Steinhaus bound, with the same constant. Conversely, restricting the extension
to the lattice recovers the original bound. Thus passage to a continuous symbol loses nothing
in the order-zero part of the periodic Mihlin condition.

The extension and its continuity, exact lattice values and smoothness on closed unit cubes
are supplied by `TauCeti.latticeHatExtension`. The estimate uses the pointwise closed
absolutely convex hull rule for Rademacher bounds.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.7.11.
-/

public noncomputable section

open Set
open scoped NNReal ComplexOrder

namespace TauCeti

variable {ι X Y : Type*} [Fintype ι]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {p : ℝ} {a : (ι → ℤ) → X →L[ℂ] Y} {C : ℝ≥0}

/-- Tensor-hat interpolation preserves the Rademacher bound of an operator-valued lattice
symbol. Neither Banach space completeness nor a UMD assumption is needed. -/
theorem RadBound.latticeHatExtension (h : RadBound p (range a) C) (hp : 1 ≤ p) :
    RadBound p (range (latticeHatExtension a)) C := by
  apply radBound_of_closedAbsConvexHull_image hp h
  rintro _ ⟨ξ, rfl⟩ x
  have heq : TauCeti.latticeHatExtension a ξ x =
      TauCeti.latticeHatExtension (fun n ↦ a n x) ξ := by
    simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℂ Y x).restrictScalars ℝ).toLinearMap.map_latticeHatExtension a ξ
  rw [heq]
  apply convexHull_min ?_ ((absConvex_convexClosedHull (𝕜 := ℂ)).2.lift ℝ)
    (latticeHatExtension_mem_convexHull (fun n ↦ a n x) ξ)
  rintro _ ⟨n, rfl⟩
  exact subset_closedAbsConvexHull ⟨a n, mem_range_self n, rfl⟩

/-- The continuous tensor-hat extension and its lattice values have exactly the same
admissible Rademacher bounds for `p ≥ 1`. -/
theorem radBound_latticeHatExtension_iff (hp : 1 ≤ p) :
    RadBound p (range (latticeHatExtension a)) C ↔ RadBound p (range a) C := by
  refine ⟨fun h ↦ h.mono ?_ le_rfl, fun h ↦ h.latticeHatExtension hp⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨fun i ↦ (n i : ℝ), latticeHatExtension_intCast a n⟩

end TauCeti
