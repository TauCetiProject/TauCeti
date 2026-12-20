/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Dynamics.Flow.TimeDependent
import TauCeti.Dynamics.Flow.Variational

/-!
# The time maps of a time-dependent flow as diffeomorphisms

Let `v` be a time-dependent vector field on a Banach space `E` whose suspension is globally
Lipschitz, and which is jointly `C^r` in the time and the point. Its time-dependent flow
`φ(s, t)` (`TauCeti.timeDependentFlow`) is then `C^r` jointly in `(s, t, x)`
(`TauCeti.contDiff_timeDependentFlow`), and `φ(t, s)` is inverse to `φ(s, t)`. So each map
`φ(s, t)` is a `C^r` diffeomorphism of `E`
(`TauCeti.timeDependentFlowDiffeomorphOfLipschitz`), and from a fixed initial time these
diffeomorphisms and their inverses depend `C^r` on the final time and the point together.

`TauCeti.timeDependentFlowDiffeomorph` is the counterpart for the flow
`TauCeti.timeDependentFlowOf` of a time-dependent field with complete suspension on a manifold.

## Main results

* `TauCeti.timeDependentFlowDiffeomorphOfLipschitz`: the map `φ(s, t)` as a `C^r`
  diffeomorphism, with inverse `φ(t, s)`.
* `TauCeti.contDiff_timeDependentFlowDiffeomorphOfLipschitz`,
  `TauCeti.contDiff_timeDependentFlowDiffeomorphOfLipschitz_symm`: the family `t ↦ φ(s, t)` and
  the family of its inverses are jointly `C^r` in the time `t` and the point.
-/

public section

open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : ℝ≥0}
  {v : ℝ → E → E} (hv : LipschitzWith K (timeDependentSuspension v)) {r : ℕ∞}
  (hvs : ContDiff ℝ r fun p : ℝ × E ↦ v p.1 p.2)

/-- The time-dependent flow `φ(s, t)` of a jointly `C^r` field with globally Lipschitz suspension,
from time `s` to time `t`, as a `C^r` diffeomorphism of the space, with inverse the flow `φ(t, s)`
back from time `t` to time `s`. -/
noncomputable def timeDependentFlowDiffeomorphOfLipschitz (s t : ℝ) :
    E ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E where
  toFun := timeDependentFlow v hv s t
  invFun := timeDependentFlow v hv t s
  left_inv := leftInverse_timeDependentFlow v hv s t
  right_inv := rightInverse_timeDependentFlow v hv s t
  contMDiff_toFun := (contDiff_timeDependentFlow_apply hv hvs s t).contMDiff
  contMDiff_invFun := (contDiff_timeDependentFlow_apply hv hvs t s).contMDiff

/-- The diffeomorphism `TauCeti.timeDependentFlowDiffeomorphOfLipschitz` is the time-dependent
flow. -/
@[simp]
theorem coe_timeDependentFlowDiffeomorphOfLipschitz (s t : ℝ) :
    ⇑(timeDependentFlowDiffeomorphOfLipschitz hv hvs s t) = timeDependentFlow v hv s t :=
  (rfl)

/-- The inverse of the flow from time `s` to time `t` is the flow from time `t` to time `s`. -/
@[simp]
theorem timeDependentFlowDiffeomorphOfLipschitz_symm (s t : ℝ) :
    (timeDependentFlowDiffeomorphOfLipschitz hv hvs s t).symm =
      timeDependentFlowDiffeomorphOfLipschitz hv hvs t s :=
  (rfl)

/-- From a fixed initial time `s`, the flow `φ(s, t) x` is jointly `C^r` in the final time `t` and
the point `x`. -/
theorem contDiff_timeDependentFlowDiffeomorphOfLipschitz (s : ℝ) :
    ContDiff ℝ r fun q : ℝ × E ↦ timeDependentFlowDiffeomorphOfLipschitz hv hvs s q.1 q.2 :=
  (contDiff_timeDependentFlow hv hvs).comp
    (contDiff_const.prodMk contDiff_fst |>.prodMk contDiff_snd :
      ContDiff ℝ r fun q : ℝ × E ↦ ((s, q.1), q.2))

/-- From a fixed initial time `s`, the inverse `φ(t, s) x` of the flow is jointly `C^r` in the
final time `t` and the point `x`. -/
theorem contDiff_timeDependentFlowDiffeomorphOfLipschitz_symm (s : ℝ) :
    ContDiff ℝ r fun q : ℝ × E ↦ (timeDependentFlowDiffeomorphOfLipschitz hv hvs s q.1).symm q.2 :=
  (contDiff_timeDependentFlow hv hvs).comp
    (contDiff_fst.prodMk contDiff_const |>.prodMk contDiff_snd :
      ContDiff ℝ r fun q : ℝ × E ↦ ((q.1, s), q.2))

end TauCeti
