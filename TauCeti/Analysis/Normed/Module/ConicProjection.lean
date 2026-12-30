/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Conic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.Normed.Module.Cone
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# Lipschitz inverses on sets ordered by a cone

If the differences of points of a set lie in a closed cone, a linear projection whose
kernel misses the nonzero vectors of the cone has a Lipschitz inverse on the projected
set in finite dimension. This allows a Lipschitz field to descend through the projection.
-/

public section

open Set TauCeti
open scoped NNReal

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {C L : Set E}

/-- A projection that kills no nonzero element of a closed cone admits a Lipschitz left
inverse on any set ordered by that cone. The inverse is Lipschitz on the image. -/
theorem exists_lipschitzOnWith_leftInvOn_of_isConic [ProperSpace E] (P : E →L[ℝ] F)
    (hC : IsClosed C) (hcone : IsConic ℝ C) (hP : ∀ v ∈ C, P v = 0 → v = 0)
    (hL : ∀ a ∈ L, ∀ b ∈ L, a - b ∈ C) :
    ∃ (K : ℝ≥0) (g : F → E), LipschitzOnWith K g (P '' L) ∧ LeftInvOn g P L := by
  obtain ⟨c, hc, h⟩ := P.exists_norm_le_mul_norm_apply_of_isClosed_cone_of_apply_eq_zero_imp
    hC (isConic_iff.mp hcone) hP
  refine ⟨⟨c, hc⟩, exists_lipschitzOnWith_image_of_dist_le (f := id) (p := P) (s := L) ?_⟩
  intro a ha b hb
  rw [id_eq, id_eq, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact h _ (hL a ha b hb)

end ContinuousLinearMap
