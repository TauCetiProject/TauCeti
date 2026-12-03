/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Lipschitz bounds for coordinatewise layers

`TauCeti.lipschitzWith_pi_map` bounds a coordinatewise layer in the sup extended metric
by a common bound for its coordinate maps, using `edist_pi_le_iff`. In particular, applying
a scalar activation to every coordinate of `Fin n → ℝ` preserves its Lipschitz bound in
the sup norm.
-/

public section

open scoped NNReal

namespace TauCeti

/-- If each coordinate map is `K`-Lipschitz, then `Pi.map` is `K`-Lipschitz for the
sup extended metrics on the finite products. -/
theorem lipschitzWith_pi_map {ι : Type*} [Fintype ι] {X Y : ι → Type*}
    [∀ i, PseudoEMetricSpace (X i)] [∀ i, PseudoEMetricSpace (Y i)]
    {K : ℝ≥0} {f : ∀ i, X i → Y i} (hf : ∀ i, LipschitzWith K (f i)) :
    LipschitzWith K (Pi.map f) := by
  intro x y
  refine edist_pi_le_iff.mpr fun i ↦ ?_
  have hi : edist (x i) (y i) ≤ edist x y := edist_le_pi_edist x y i
  exact (hf i (x i) (y i)).trans (mul_right_mono hi)

end TauCeti
