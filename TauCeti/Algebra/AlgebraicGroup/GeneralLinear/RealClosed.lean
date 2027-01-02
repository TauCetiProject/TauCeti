/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Closeness of the real points and of conjugation-fixed points of `GLₙ(ℂ)`

With the matrix-group topology on `GL(Fin n, ℂ)` (Mathlib `Topology.Algebra.Group.Matrix`),
complex conjugation is a continuous group homomorphism
(`continuous_generalLinearGroup_map_starRingEnd`), and the real matrices form a closed subgroup:
`Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ)` is a closed embedding
(`isClosedEmbedding_generalLinearGroup_map_ofReal`).

Consequently the fixed points of entrywise complex conjugation in `GL(Fin n, ℂ)` form a closed
set (`isClosed_setOf_generalLinearGroup_map_starRingEnd_eq`), and the image of `GL(Fin n, ℝ)` is
closed in `GL(Fin n, ℂ)` (`isClosed_range_generalLinearGroup_map_ofReal`). This is the topological
lift of the real-points-as-fixed-set identification: the real points of `GLₙ` are closed in the
complex points.

## Main results

* `TauCeti.GeneralLinear.continuous_generalLinearGroup_map_starRingEnd`: complex conjugation on
  `GL(Fin n, ℂ)` is continuous.
* `TauCeti.GeneralLinear.isClosedEmbedding_generalLinearGroup_map_ofReal`: the embedding
  `GL(Fin n, ℝ) → GL(Fin n, ℂ)` is a closed embedding.
* `TauCeti.GeneralLinear.isClosed_range_generalLinearGroup_map_ofReal`: its range is closed.
* `TauCeti.GeneralLinear.isClosed_setOf_generalLinearGroup_map_starRingEnd_eq`: the fixed set of
  entrywise complex conjugation is closed.
-/

public section

noncomputable section

open Matrix Topology

namespace TauCeti

namespace GeneralLinear

/-- Entrywise complex conjugation is continuous on `GL(Fin n, ℂ)`. -/
theorem continuous_generalLinearGroup_map_starRingEnd (n : ℕ) :
    Continuous (Matrix.GeneralLinearGroup.map (n := Fin n) (starRingEnd ℂ)) :=
  Continuous.generalLinearGroup_map (n := Fin n) Complex.continuous_conj

/-- The real matrices embed as a closed subgroup of `GL(Fin n, ℂ)`. -/
theorem isClosedEmbedding_generalLinearGroup_map_ofReal (n : ℕ) :
    Topology.IsClosedEmbedding
      (Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap ℝ ℂ)) := by
  have h : Topology.IsClosedEmbedding ((algebraMap ℝ ℂ : ℝ →+* ℂ) : ℝ → ℂ) :=
    Complex.isUniformEmbedding_ofReal.isClosedEmbedding
  exact h.generalLinearGroup_map

/-- The set of real matrices is closed in `GL(Fin n, ℂ)`. -/
theorem isClosed_range_generalLinearGroup_map_ofReal (n : ℕ) :
    IsClosed (Set.range (Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap ℝ ℂ))) :=
  (isClosedEmbedding_generalLinearGroup_map_ofReal n).isClosed_range

/-- The fixed points of entrywise complex conjugation form a closed subset of `GL(Fin n, ℂ)`. -/
theorem isClosed_setOf_generalLinearGroup_map_starRingEnd_eq (n : ℕ) :
    IsClosed {g : GL (Fin n) ℂ |
      Matrix.GeneralLinearGroup.map (n := Fin n) (starRingEnd ℂ) g = g} :=
  isClosed_eq (continuous_generalLinearGroup_map_starRingEnd n) continuous_id

end GeneralLinear

end TauCeti
