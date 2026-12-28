/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Basic

/-!
# Parabolic elements and compact Fuchsian quotients

A parabolic element determines a cusp orbit through its fixed point.
`Subgroup.CompactifiedQuotient.isEmpty_cuspOrbit_of_compactSpace` excludes these orbits when
the coarse quotient is compact.

## Main declaration

* `Subgroup.not_isParabolic_of_mem_of_compactSpace` excludes parabolic elements in discrete
  subgroups with compact quotient.
-/

public section

open Matrix.ProjectiveSpecialLinearGroup (IsParabolic parabolicFixedPoint)
open MulAction UpperHalfPlane
open scoped MatrixGroups

namespace Subgroup

/-- A discrete subgroup with compact upper-half-plane quotient contains no parabolic elements.

The cusp-orbit argument follows the disc-action result
`FuchsianDisc.not_parabolic_of_compact_quotient` in lean-low-dimensional-topology.
[Source](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/CompactFuchsianQuotient.lean#L22-L29)
[Apache License 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE)
-/
theorem not_isParabolic_of_mem_of_compactSpace (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [CompactSpace (orbitRel.Quotient Γ ℍ)] {g : PSL(2, ℝ)} (hg : g ∈ Γ) :
    ¬ IsParabolic g := by
  intro hpar
  have hc : Γ.IsCuspPoint (parabolicFixedPoint g) :=
    isCuspPoint_iff_exists_parabolicFixedPoint_eq.mpr ⟨⟨g, hg⟩, hpar, rfl⟩
  exact (CompactifiedQuotient.isEmpty_cuspOrbit_of_compactSpace (Γ := Γ)).false
    (Γ.cuspOrbitMk ⟨_, mem_cuspPoints.mpr hc⟩)

end Subgroup
