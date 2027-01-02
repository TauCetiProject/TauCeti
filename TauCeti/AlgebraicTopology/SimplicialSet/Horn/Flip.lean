/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# The flip of the span horn

The horn `Λ[2, 0]` is the pushout of its edges `01` and `02` along the vertex `0`. Interchanging
the two edges is an automorphism `SSet.horn₂₀.flipIso` of this horn. It is the restriction to spans
of the transposition of a square.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.horn₂₀

/-- The automorphism of the span horn interchanging its two legs. -/
noncomputable def flipIso : (Λ[2, 0] : SSet.{u}) ≅ Λ[2, 0] :=
  isPushout.isoIsPushout _ _ isPushout.flip

/-- The span flip sends the edge `01` to `02`. -/
@[reassoc (attr := simp)]
lemma ι₀₁_comp_flipIso_hom : ι₀₁ ≫ flipIso.{u}.hom = ι₀₂ :=
  isPushout.inl_isoIsPushout_hom _ _ _

/-- The span flip sends the edge `02` to `01`. -/
@[reassoc (attr := simp)]
lemma ι₀₂_comp_flipIso_hom : ι₀₂ ≫ flipIso.{u}.hom = ι₀₁ :=
  isPushout.inr_isoIsPushout_hom _ _ _

end SSet.horn₂₀
