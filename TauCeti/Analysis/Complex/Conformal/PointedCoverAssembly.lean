/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.PointedCover.Basic

/-!
# Assembling pointed covers from covering maps

This file provides the elementary constructor turning a holomorphic covering map
`G : 𝔻 → Ω` with `G 0 = a` into a `TauCeti.PointedCover Ω a`. The cover is stored as a scalar
function `ℂ → ℂ` taking the value `a` off the unit disc, so the constructor takes the scalar
representative `F` of `G` on the disc and a proof that `F` is the prescribed value off the disc.

## Main declarations

* `TauCeti.PointedCover.ofCovering`: build a pointed cover from a covering map of the unit disc
  onto `Ω`, a holomorphic scalar representative on the disc, and the constant extension off it.
-/

public section

namespace TauCeti

open Complex Metric Set
open scoped Topology

namespace PointedCover

variable {Ω : Set ℂ} {a : ℂ}

/-- **Assemble a pointed cover from a covering of the disc.** Given a covering map
`G : 𝔻 → Ω` with `G 0 = a`, a holomorphic function `F` on the unit disc representing the first
coordinate of `G`, and the constant extension of `F` by `a` off the disc, the scalar function
`F` is the underlying map of a pointed cover `PointedCover Ω a`. -/
noncomputable def ofCovering (G : UnitDisc → Ω) (hG : IsCoveringMap G)
    (hG0 : (G 0 : ℂ) = a) (hsurj : Function.Surjective G)
    (F : ℂ → ℂ) (hF : ∀ z : UnitDisc, (G z : ℂ) = F z)
    (hFdiff : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hFnot : ∀ z ∉ ball (0 : ℂ) 1, F z = a) : PointedCover Ω a where
  toFun := F
  differentiableOn := hFdiff
  mapsTo z hz := by
    rw [show F z = (G ⟨z, hz⟩ : ℂ) from (hF ⟨z, hz⟩).symm]
    exact (G ⟨z, hz⟩).property
  map_zero := by
    simpa using (hF (0 : UnitDisc)).symm.trans hG0
  isCoveringMap := by
    convert hG using 1
    funext z
    apply Subtype.ext
    simpa using (hF z).symm
  surjOn w hw := by
    obtain ⟨z, hz⟩ := hsurj ⟨w, hw⟩
    refine ⟨(z : ℂ), mem_ball_zero_iff.2 z.norm_lt_one, ?_⟩
    calc F (z : ℂ) = (G z : ℂ) := (hF z).symm
      _ = w := congrArg Subtype.val hz
  toFun_of_notMem := hFnot

/-- The scalar function of `PointedCover.ofCovering` agrees with the given representative on the
unit disc. -/
@[simp]
theorem ofCovering_toFun {G : UnitDisc → Ω} {hG : IsCoveringMap G} {hG0 : (G 0 : ℂ) = a}
    {hsurj : Function.Surjective G} {F : ℂ → ℂ} {hF : ∀ z : UnitDisc, (G z : ℂ) = F z}
    {hFdiff : DifferentiableOn ℂ F (ball (0 : ℂ) 1)}
    {hFnot : ∀ z ∉ ball (0 : ℂ) 1, F z = a} (z : ℂ) :
    (ofCovering G hG hG0 hsurj F hF hFdiff hFnot).toFun z = F z :=
  (rfl)

end PointedCover

end TauCeti

end
