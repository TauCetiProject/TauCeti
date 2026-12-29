/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Uniform convergence from norm bounds

A family of functions into a seminormed group whose difference to a limit function on `s` is
eventually bounded in norm by a quantity tending to `0` converges uniformly on `s`. This is the norm
form of `TauCeti.tendstoUniformlyOn_of_dist_le`.

## Main results

* `TauCeti.tendstoUniformlyOn_of_norm_sub_le`: the criterion.
-/

public section

open Filter Topology

namespace TauCeti

/-- If, eventually along `l`, the norm of `F i - f` on `s` is at most `u i`, and `u` tends to `0`
along `l`, then `F` converges to `f` uniformly on `s`. -/
theorem tendstoUniformlyOn_of_norm_sub_le {ι α E : Type*} [SeminormedAddCommGroup E] {l : Filter ι}
    {s : Set α} {u : ι → ℝ} {F : ι → α → E} {f : α → E} (hu : Tendsto u l (𝓝 0))
    (h : ∀ᶠ i in l, ∀ x ∈ s, ‖F i x - f x‖ ≤ u i) : TendstoUniformlyOn F f l s :=
  tendstoUniformlyOn_of_dist_le hu (by simpa only [dist_eq_norm] using h)

end TauCeti
