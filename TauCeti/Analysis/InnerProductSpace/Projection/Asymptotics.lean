/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Orthogonal projections and rates of growth

An orthogonal projection does not increase norms, so projecting a section onto a family of
subspaces, one for each point, does not increase its rate of growth along any filter. No regularity
of the family of subspaces is needed. The rate of the derivative of a projected section, for a
moving line, is in `TauCeti.Analysis.InnerProductSpace.Projection.Deriv`.

## Main results

* `TauCeti.isBigO_starProjection_apply`: the projections of `f a` onto subspaces `K a` are `O(f)`.
-/

public section

open scoped Asymptotics

namespace TauCeti

/-- Projections onto a family of subspaces do not increase the rate of growth of a section. -/
theorem isBigO_starProjection_apply {𝕜 F α : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] {l : Filter α} (K : α → Submodule 𝕜 F)
    [∀ a, (K a).HasOrthogonalProjection] (f : α → F) :
    (fun a ↦ (K a).starProjection (f a)) =O[l] f :=
  Asymptotics.IsBigO.of_bound 1 (.of_forall fun a ↦ by
    rw [one_mul]; exact (K a).norm_starProjection_apply_le _)

end TauCeti
