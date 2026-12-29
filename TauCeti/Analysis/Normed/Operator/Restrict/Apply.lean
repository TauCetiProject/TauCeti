/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# The bound of an operator on a submodule

On the vectors of a submodule `M`, a bounded operator `T` is bounded by the norm of its restriction
`T ∘L M.subtypeL` (`ContinuousLinearMap.norm_apply_le_norm_comp_subtypeL_mul`).
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- On the vectors of a submodule `M`, an operator is bounded by the norm of its restriction
to `M`. -/
theorem norm_apply_le_norm_comp_subtypeL_mul (T : E →L[𝕜] F) {M : Submodule 𝕜 E} {x : E}
    (hx : x ∈ M) : ‖T x‖ ≤ ‖T ∘L M.subtypeL‖ * ‖x‖ :=
  (T ∘L M.subtypeL).le_opNorm ⟨x, hx⟩

end ContinuousLinearMap
