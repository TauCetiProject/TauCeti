/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Local dimension of a closed subscheme

Let `x` lie in the support of the closed subscheme. If the ambient local dimension at
`x` is finite and minimal among its generizations in the support, the quotient by the
stalk ideal at `x` has dimension zero.
-/

public section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- The local ring of a closed subscheme at a point has dimension zero if the ambient
local dimension there is finite and no larger than at any of its generizations in the
subscheme. -/
theorem ringKrullDim_quotient_stalkIdeal_eq_zero_of_le
    (I : X.IdealSheafData) {x : X} (hx : x ∈ I.support)
    (hfin : ringKrullDim (X.presheaf.stalk x) ≠ ⊤)
    (hle : ∀ y ∈ I.support, y ⤳ x →
      ringKrullDim (X.presheaf.stalk x) ≤ ringKrullDim (X.presheaf.stalk y)) :
    ringKrullDim (X.presheaf.stalk x ⧸ I.stalkIdeal x) = 0 := by
  obtain ⟨z, rfl⟩ := I.range_subschemeι.symm.subset hx
  rw [ringKrullDim_eq_of_ringEquiv (I.stalkQuotientStalkIdealEquiv z),
    ringKrullDim_stalk_eq_coheight, ← WithBot.coe_zero, WithBot.coe_inj]
  refine Order.coheight_eq_zero.mpr (isMax_iff_forall_not_lt.mpr fun w hzw ↦ ?_)
  have hlt := I.subschemeι.strictMono hzw
  have hdim := hle (I.subschemeι w) (I.range_subschemeι.subset (Set.mem_range_self w))
    (Scheme.le_iff_specializes.mp hlt.le)
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight,
    WithBot.coe_le_coe] at hdim
  rw [ringKrullDim_stalk_eq_coheight, ← WithBot.coe_top, ne_eq, WithBot.coe_inj] at hfin
  exact (Order.coheight_strictAnti hlt
    ((Order.coheight_anti hlt.le).trans_lt (lt_top_iff_ne_top.mpr hfin))).not_ge hdim
end AlgebraicGeometry.Scheme.IdealSheafData
