/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Manifold
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FlatCoefficients
import TauCeti.RingTheory.Flat.FractionRing

/-!
# Euler characteristic of a closed oriented surface

A compact connected Hausdorff surface with a homological orientation has rational Betti numbers
`b₀ = b₂ = 1` and `bᵢ = 0` for `i > 2`. If it has finite CW type, the native Euler--Poincaré
formula `TauCeti.eulerChar_eq_one_sub_finrank_add_finrank` therefore gives `χ = 2 - b₁`, and in
particular `χ ≤ 2`.

The surface is a topological manifold charted on a real two-dimensional normed space, with no
boundary. Its orientation is the genuine native `TauCeti.HomologicalOrientation`, not an assumed
Betti-number computation. The top Betti number follows from the fundamental class by flat base
change (`TauCeti.HomologicalOrientation.finrank_singularChains_homology_eq_one`); the zeroth
follows from connectedness and the local path connectedness of charts; the higher homology
vanishes by the compact-manifold local-homology theorem. Finite CW type is an explicit
hypothesis, and also ensures the first homology is finite-dimensional.

Evenness of `b₁`, from the nondegenerate alternating cup pairing of Poincaré duality, and the
resulting identity `χ = 2 - 2 · genus` are in
`TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus`
(`TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_two_mul_genus`). Conversion of a smooth
manifold orientation to a homological orientation and construction of a finite CW model are
separate inputs.

## References

* A. Hatcher, *Algebraic Topology*, Sections 2.2 and 3.3.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Module

namespace TauCeti.HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [FiniteCWType M] (o : HomologicalOrientation M E 2) (hn : finrank ℝ E = 2)

include o hn

/-- **The Euler characteristic of a closed oriented surface is `2 - b₁`.** The finite CW model
and the genuine homological orientation are explicit inputs; all required homology ranks and
vanishing are derived from the manifold hypotheses. -/
theorem eulerChar_eq_two_sub_finrank_singularHomology_one :
    eulerChar M = 2 - (finrank ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of M)) : ℤ) := by
  have h₂ : finrank ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) 2).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of M)) = 1 :=
    o.finrank_singularChains_homology_eq_one hn ℚ
  rw [eulerChar_eq_one_sub_finrank_add_finrank M ℚ hn, h₂]
  ring

/-- A closed connected homologically oriented surface of finite CW type has Euler characteristic
at most two. -/
theorem eulerChar_le_two : eulerChar M ≤ 2 := by
  rw [o.eulerChar_eq_two_sub_finrank_singularHomology_one hn]
  exact sub_le_self _ (by positivity)

end TauCeti.HomologicalOrientation
