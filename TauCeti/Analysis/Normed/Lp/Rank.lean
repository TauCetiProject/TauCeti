/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Rank of finite `lp` spaces

This file records the algebraic rank of finite-dimensional `lp` spaces.
-/

public section

open scoped ENNReal

namespace lp

/-- The rank of `lp` over a finite index type is its cardinality. -/
theorem rank_fin_fun {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] : Module.rank 𝕜 (lp (fun _ : Fin m ↦ 𝕜) p) = (m : Cardinal) := by
  rw [(lpPiLpₗᵢ (fun _ : Fin m ↦ 𝕜) 𝕜).toLinearEquiv.rank_eq,
    (WithLp.linearEquiv p 𝕜 (Fin m → 𝕜)).rank_eq, _root_.rank_fin_fun]

end lp
