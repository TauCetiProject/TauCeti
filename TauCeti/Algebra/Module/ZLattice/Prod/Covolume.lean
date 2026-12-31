/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Prod.Basic
public import TauCeti.Topology.Algebra.Module.Submodule
import TauCeti.Algebra.Module.ZLattice.Basic

/-!
# The covolume of a product of lattices

For full lattices `L ⊆ E` and `L' ⊆ F` in finite-dimensional real normed spaces with Haar measures
`μ` and `ν`, the product `L × L' ⊆ E × F` is a full lattice, and its covolume for `μ × ν` is the
product of the covolumes of `L` and `L'`.

## Main results

* `ZLattice.covolume_prod`: the covolume of a product is the product of the covolumes.
-/

public section

open MeasureTheory Module

namespace ZLattice

/-- **The covolume of a product of lattices** is the product of their covolumes. -/
@[simp]
theorem covolume_prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (L' : Submodule ℤ F)
    [DiscreteTopology L'] [IsZLattice ℝ L'] (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F)
    [ν.IsAddHaarMeasure] :
    covolume (L.prod L') (μ.prod ν) = covolume L μ * covolume L' ν := by
  let b := Free.chooseBasis ℤ L
  let b' := Free.chooseBasis ℤ L'
  -- A `ℤ`-basis of the product lattice is the union of `ℤ`-bases of the factors.
  let c : Basis (_ ⊕ _) ℤ (L.prod L') := (b.prod b').map (L.prodEquiv L').symm
  have hc : c.ofZLatticeBasis ℝ (L.prod L') =
      (b.ofZLatticeBasis ℝ L).prod (b'.ofZLatticeBasis ℝ L') := by
    ext i <;> rcases i with i | i <;> simp [c, Submodule.prodEquiv]
  rw [covolume_eq_measure_fundamentalDomain _ _ (isAddFundamentalDomain c (μ.prod ν)),
    covolume_eq_measure_fundamentalDomain _ _ (isAddFundamentalDomain b μ),
    covolume_eq_measure_fundamentalDomain _ _ (isAddFundamentalDomain b' ν), hc,
    ZSpan.fundamentalDomain_prod, measureReal_prod_prod]

end ZLattice
