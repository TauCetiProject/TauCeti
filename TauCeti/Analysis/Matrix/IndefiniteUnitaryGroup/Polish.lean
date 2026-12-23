/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Topology.MetricSpace.Polish.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Unitary groups of forms are locally compact Polish spaces

Over `ℝ` or `ℂ`, the general linear group `GL n 𝕜` is locally compact, being open in the finite
dimensional space of matrices (`Matrix.GeneralLinearGroup.instLocallyCompactSpace`). The unitary
group `unitaryGroupOf A` of any form `A` is closed in it (`Matrix.isClosed_unitaryGroupOf`), so it
is locally compact (`Matrix.unitaryGroupOf.instLocallyCompactSpace`) and Polish
(`Matrix.unitaryGroupOf.instPolishSpace`). With these instances, a measure on `unitaryGroupOf A`
that is finite on compact sets is locally finite, s-finite and inner regular for compact sets.
-/

public section

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Over `ℝ` or `ℂ`, `GL n 𝕜` is locally compact: it is open in the matrices. -/
instance GeneralLinearGroup.instLocallyCompactSpace : LocallyCompactSpace (GL n 𝕜) := by
  open scoped Matrix.Norms.Operator in exact Units.isOpenEmbedding_val.locallyCompactSpace

/-- Over `ℝ` or `ℂ`, the unitary group of a form is locally compact, being closed in `GL n 𝕜`. -/
instance unitaryGroupOf.instLocallyCompactSpace (A : Matrix n n 𝕜) :
    LocallyCompactSpace (unitaryGroupOf A) :=
  (isClosed_unitaryGroupOf A).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- Over `ℝ` or `ℂ`, the unitary group of a form is Polish, being closed in `GL n 𝕜`. -/
instance unitaryGroupOf.instPolishSpace (A : Matrix n n 𝕜) : PolishSpace (unitaryGroupOf A) :=
  (isClosed_unitaryGroupOf A).polishSpace

end Matrix
