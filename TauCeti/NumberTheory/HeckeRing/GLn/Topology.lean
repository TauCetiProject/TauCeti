/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.NumberTheory.HeckeRing.Commensurated
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# The topology of the integral points of `GL_n`

Let `R → K` be an algebra of topological commutative rings, such as the inclusion of a subring.
This file records when the subgroup `HeckeRing.GLn.integralGL R K n` of `GL n K` is open, compact,
and commensurated by `GL n K`.

## Main results

* `HeckeRing.GLn.isOpen_integralGL`: `integralGL R K n` is open when `R → K` is an open embedding.
* `HeckeRing.GLn.compactSpace_integralGL`: `integralGL R K n` is compact when `R` is compact and
  `R → K` is continuous.
* `HeckeRing.GLn.isHeckeTriple_integralGL`: `integralGL R K n` is commensurated by `GL n K` when
  `R` is compact and `R → K` is an open embedding.
-/

public section

open Matrix Topology

namespace HeckeRing.GLn

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [TopologicalSpace R]
  [TopologicalSpace K] (n : Type*) [Fintype n] [DecidableEq n]

/-- `GL_n(R)` is open in `GL_n(K)` when `R → K` is an open embedding. -/
theorem isOpen_integralGL (h : IsOpenEmbedding (algebraMap R K)) :
    IsOpen (integralGL R K n : Set (GL n K)) := by
  rw [MonoidHom.coe_range]
  exact h.generalLinearGroup_map.isOpen_range

variable [IsTopologicalRing R] [T2Space R] [CompactSpace R]

/-- The image of `GL_n(R)` in `GL_n(K)` is compact when `R` is a compact Hausdorff ring and `R → K`
is continuous. -/
theorem compactSpace_integralGL (h : Continuous (algebraMap R K)) :
    CompactSpace (integralGL R K n) := by
  refine isCompact_iff_compactSpace.1 ?_
  rw [MonoidHom.coe_range]
  exact isCompact_range h.generalLinearGroup_map

/-- `GL_n(R)` is commensurated by `GL_n(K)` when `R` is a compact Hausdorff ring and `R → K` is an
open embedding, so every double coset of it is a finite union of left cosets. -/
theorem isHeckeTriple_integralGL [IsTopologicalRing K] (h : IsOpenEmbedding (algebraMap R K)) :
    IsHeckeTriple (⊤ : Submonoid (GL n K)) (integralGL R K n) (integralGL R K n) :=
  .top_of_isCompact_of_isOpen
    (isCompact_iff_compactSpace.2 (compactSpace_integralGL n h.continuous)) (isOpen_integralGL n h)

end HeckeRing.GLn
