/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.Analytic
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import TauCeti.Analysis.CStarAlgebra.Action.GaussianSmearing

/-!
# Dense entire analytic classes in the GNS Hilbert space

For a point-norm continuous real action `α` on a possibly nonunital C⋆-algebra `A` and a positive
linear functional `f : A →ₚ[ℂ] ℂ`, the classes `[a]_f = f.toGNS a` of entire analytic elements
`a ∈ α.entireAnalytic` form a dense subspace of `f.GNS`
(`TauCeti.CStarAction.denseRange_toGNS_entireAnalytic`).

## Main statements

* `TauCeti.CStarAction.denseRange_toGNS_entireAnalytic`: the classes of entire analytic elements
  are dense in `f.GNS`.
-/

public section

noncomputable section

open scoped ComplexOrder

namespace TauCeti.CStarAction

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The classes of entire analytic elements are dense in the GNS Hilbert space. -/
theorem denseRange_toGNS_entireAnalytic (α : CStarAction (Multiplicative ℝ) A)
    (f : A →ₚ[ℂ] ℂ) : DenseRange (fun a : α.entireAnalytic => f.toGNS (a : A)) :=
  f.denseRange_toGNS.comp α.dense_entireAnalytic.denseRange_subtypeVal f.toGNS.continuous

end TauCeti.CStarAction
