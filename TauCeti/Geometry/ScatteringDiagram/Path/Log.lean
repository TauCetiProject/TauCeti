/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BCHGroup.Abelianization
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Sum

/-!
# Logarithms of wall path products

Modulo the brackets of a Lie subalgebra containing the crossed logarithms, the
logarithm of transport is the signed sum of the crossed logarithms.

Adapted from `Mei/Geometry/Convex/Polyhedron/Path/Logarithm.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979`
(Apache 2.0, original copyright 2026 Mei contributors).
-/

public section

open TauCeti TauCeti.BCHGroup

namespace Quiver.Path

variable {V ι L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
  [LieRing L] [LieAlgebra ℚ L] [LieRing.IsNilpotent L]
  {W : ι → Set V} {x y : WallComplement W}

/-- The difference between the logarithm of path transport and its signed crossing sum
lies in any submodule containing the brackets of a Lie subalgebra whose BCH subgroup
contains all the crossed labels. -/
theorem log_wallPathProduct_sub_wallCrossingSum_mem (p : AdmissiblePLPath x y)
    (ν : ι → V →ₗ[ℝ] ℝ) (label : ι → BCHGroup L)
    (hcomm : ∀ a b, affineSpan ℝ (W a) = affineSpan ℝ (W b) → Commute (label a) (label b))
    (K : LieSubalgebra ℚ L) (J : Submodule ℚ L) (hJ : ∀ u ∈ K, ∀ v ∈ K, ⁅u, v⁆ ∈ J)
    (hlabel : ∀ S ∈ p.signedCrossingEvents ν, ∀ a ∈ S, label a.1 ∈ K.bchSubgroup) :
    log (p.wallPathProduct ν label hcomm) - p.wallCrossingSum ν (log ∘ label) ∈ J := by
  let l := ((p.signedCrossingEvents ν).reverse.flatMap Finset.toList).map
    (fun a => label a.1 ^ a.2)
  have hl : ∀ g ∈ l, g ∈ K.bchSubgroup := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    obtain ⟨S, hS, ha⟩ := List.mem_flatMap.mp ha
    exact K.bchSubgroup.zpow_mem (hlabel S (List.mem_reverse.mp hS) a (Finset.mem_toList.mp ha)) _
  rw [wallPathProduct_eq_prod_flatMap, wallCrossingSum_eq_sum_flatMap]
  simpa only [l, List.map_map, Function.comp_def, log_zpow] using
    K.log_list_prod_sub_sum_mem J hJ hl

end Quiver.Path
