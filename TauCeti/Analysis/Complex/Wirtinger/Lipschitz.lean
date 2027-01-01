/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# A pointwise bound on the conjugate Wirtinger derivative of a Lipschitz map

If a map `g : V → W` between complex normed spaces is `K`-Lipschitz, then `‖\bar∂g(x) v‖ ≤ K ‖v‖`
at every point `x` (`LipschitzWith.norm_conjWirtingerDeriv_apply_le`). A Lipschitz map need not be
differentiable everywhere; where it is not, its derivative and `\bar∂g` are zero by convention, so
the bound holds at every point. Together with `TauCeti.support_conjWirtingerDeriv_apply_subset`,
this is what is needed to treat `\bar∂g` of a compactly supported Lipschitz map as a bounded,
compactly supported function.
-/

public section

open scoped NNReal

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The conjugate Wirtinger derivative of a `K`-Lipschitz map is bounded by `K`:
`‖\bar∂g(x) v‖ ≤ K ‖v‖` at every point `x`. -/
theorem _root_.LipschitzWith.norm_conjWirtingerDeriv_apply_le {g : V → W} {K : ℝ≥0}
    (hg : LipschitzWith K g) (x v : V) : ‖conjWirtingerDeriv g x v‖ ≤ K * ‖v‖ :=
  (TauCeti.norm_conjWirtingerDeriv_apply_le g x v).trans <|
    mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hg) (norm_nonneg v)

end TauCeti
