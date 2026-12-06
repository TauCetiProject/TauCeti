/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Analysis.QuantumMetric.LipNorm

/-!
# Closed Lip-norms

The predicate `IsClosedLipNorm` strengthens `IsLipNorm` by requiring lower semicontinuity,
equivalently norm-closed sublevel sets (`isClosedLipNorm_iff`). When the quotient by the scalar
line is complete, `IsClosedLipNorm.isCompact_image_setOf_le_one` gives compactness of the
quotient unit sublevel.
-/

public section

open scoped ENNReal Pointwise

namespace TauCeti.ExtendedLipschitzSeminorm

variable {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {e : E}

/-- A Lip-norm is closed when it is lower semicontinuous in the topology of the norm
(Rieffel, *Metrics on state spaces*, §4). -/
def IsClosedLipNorm (L : ExtendedLipschitzSeminorm e) : Prop :=
  L.IsLipNorm ∧ LowerSemicontinuous ⇑L

/-- Unfolding `IsClosedLipNorm` gives the Lip-norm and lower semicontinuity conditions. -/
theorem isClosedLipNorm_iff_isLipNorm_and_lowerSemicontinuous (L : ExtendedLipschitzSeminorm e) :
    L.IsClosedLipNorm ↔ L.IsLipNorm ∧ LowerSemicontinuous ⇑L := Iff.rfl

-- Neither characterization is a simp rule: callers choose between lower semicontinuity
-- and closed sublevels without globally expanding the closed Lip-norm predicate.
/-- Closed Lip-norms are precisely Lip-norms with norm-closed sublevel sets. -/
theorem isClosedLipNorm_iff (L : ExtendedLipschitzSeminorm e) :
    L.IsClosedLipNorm ↔ L.IsLipNorm ∧ ∀ r : ℝ≥0∞, IsClosed {a | L a ≤ r} :=
  (L.isClosedLipNorm_iff_isLipNorm_and_lowerSemicontinuous).trans
    (and_congr_right' lowerSemicontinuous_iff_isClosed_preimage)

/-- A closed Lip-norm is a Lip-norm. -/
theorem IsClosedLipNorm.isLipNorm {L : ExtendedLipschitzSeminorm e} (h : L.IsClosedLipNorm) :
    L.IsLipNorm :=
  (L.isClosedLipNorm_iff_isLipNorm_and_lowerSemicontinuous.mp h).1

/-- A closed Lip-norm is lower semicontinuous in the norm topology. -/
theorem IsClosedLipNorm.lowerSemicontinuous {L : ExtendedLipschitzSeminorm e}
    (h : L.IsClosedLipNorm) : LowerSemicontinuous ⇑L :=
  (L.isClosedLipNorm_iff_isLipNorm_and_lowerSemicontinuous.mp h).2

/-- A lower semicontinuous Lip-norm is a closed Lip-norm. -/
theorem IsClosedLipNorm.of_isLipNorm_of_lowerSemicontinuous {L : ExtendedLipschitzSeminorm e}
    (hL : L.IsLipNorm) (h : LowerSemicontinuous ⇑L) : L.IsClosedLipNorm :=
  L.isClosedLipNorm_iff_isLipNorm_and_lowerSemicontinuous.mpr ⟨hL, h⟩

/-- Every sublevel set of a closed Lip-norm is norm-closed. -/
theorem IsClosedLipNorm.isClosed_setOf_le {L : ExtendedLipschitzSeminorm e} (h : L.IsClosedLipNorm)
    (r : ℝ≥0∞) : IsClosed {a | L a ≤ r} :=
  h.lowerSemicontinuous.isClosed_preimage r

/-- A Lip-norm with norm-closed sublevel sets is a closed Lip-norm. -/
theorem IsClosedLipNorm.of_isLipNorm_of_isClosed_setOf_le
    {L : ExtendedLipschitzSeminorm e} (hL : L.IsLipNorm)
    (h : ∀ r : ℝ≥0∞, IsClosed {a | L a ≤ r}) : L.IsClosedLipNorm :=
  IsClosedLipNorm.of_isLipNorm_of_lowerSemicontinuous hL
    (lowerSemicontinuous_iff_isClosed_preimage.mpr h)

/-- The quotient unit sublevel of a closed Lip-norm is compact if the quotient by the
scalar line is complete, in particular when the original space is complete. -/
theorem IsClosedLipNorm.isCompact_image_setOf_le_one [CompleteSpace (E ⧸ (ℝ ∙ e))]
    {L : ExtendedLipschitzSeminorm e} (h : L.IsClosedLipNorm) :
    IsCompact (Submodule.Quotient.mk (p := ℝ ∙ e) '' {a | L a ≤ 1}) := by
  refine (L.isLipNorm_iff_totallyBounded.mp h.isLipNorm).isCompact_of_isClosed ?_
  have hq : Topology.IsQuotientMap (Submodule.Quotient.mk (p := ℝ ∙ e)) :=
    (ℝ ∙ e : Submodule ℝ E).isQuotientMap_mkQ
  apply hq.isCoinducing.isClosed_preimage.mp
  rw [L.preimage_image_mk_setOf_le]
  exact h.isClosed_setOf_le 1

end TauCeti.ExtendedLipschitzSeminorm
