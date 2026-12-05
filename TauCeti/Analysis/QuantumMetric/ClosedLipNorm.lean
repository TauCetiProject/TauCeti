/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.QuantumMetric.LipNorm

/-!
# Closed Lip-norms

The predicate `IsClosedLipNorm` strengthens `IsLipNorm` by requiring norm-closed sublevel
sets, as expressed by `isClosedLipNorm_iff_isClosed_setOf_le`.
-/

public section

open scoped ENNReal

namespace TauCeti.ExtendedLipschitzSeminorm

variable {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {e : E}

/-- A Lip-norm is closed when all of its sublevel sets are closed in the topology of the norm
(Rieffel, *Metrics on state spaces*, §4). -/
def IsClosedLipNorm (L : ExtendedLipschitzSeminorm e) : Prop :=
  L.IsLipNorm ∧ ∀ r : ℝ≥0∞, IsClosed {a | L a ≤ r}

/-- Closed Lip-norms are precisely Lip-norms with norm-closed sublevel sets. -/
theorem isClosedLipNorm_iff_isClosed_setOf_le (L : ExtendedLipschitzSeminorm e) :
    L.IsClosedLipNorm ↔ L.IsLipNorm ∧ ∀ r : ℝ≥0∞, IsClosed {a | L a ≤ r} := Iff.rfl

end TauCeti.ExtendedLipschitzSeminorm
