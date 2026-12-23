/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Extended norm bounds for quotients

For finite `D`, an extended norm bound `‖z‖ₑ ≤ D * m` gives the real bound
`‖z / m.toReal‖ ≤ D.toReal`. This converts extended-real mass estimates into
norm bounds for forms normalized by a mass.

Adapted from `norm_div_massRatio_le` in `New/Spanning/MainTerm/FiniteSieveSystem.lean`
of leanprover-community/riemann-hypothesis at `bc0e48a9c6`, from lsernau/grh-lean
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped ENNReal

namespace TauCeti

/-- If `‖z‖ₑ ≤ D * m` with `D` finite, then `‖z / m.toReal‖ ≤ D.toReal`. -/
theorem norm_div_toReal_le_of_enorm_le_mul {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} {m D : ℝ≥0∞}
    (hD : D ≠ ∞) (h : ‖z‖ₑ ≤ D * m) :
    ‖z / (m.toReal : 𝕜)‖ ≤ D.toReal := by
  have hdiv : ‖z‖ₑ / m ≤ D := ENNReal.div_le_of_le_mul h
  simpa [norm_div, RCLike.norm_ofReal, abs_of_nonneg ENNReal.toReal_nonneg] using
    ENNReal.toReal_mono hD hdiv

end TauCeti
