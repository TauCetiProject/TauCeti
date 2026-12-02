/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.ClosedCylinder
public import TauCeti.Dynamics.TwistMap.TwistLift

/-!
# The billiard map of a convex table is a twist map

Let `γ` be a convex table of perimeter `ℓ`, of class `C^k` for some `k ≥ 1`, and let
`F' = T.closedBilliardLift` be its billiard lift extended to the closed strip `ℝ × [0, π]`
(`TauCeti.ConvexTable.closedBilliardLift`). Then `F'` is a positive twist lift with period `ℓ`
(`TauCeti.ConvexTable.isTwistLift_closedBilliardLift`): it commutes with the deck translation,
is the identity on `δ = 0` and the deck translation on `δ = π`, and its exit parameter
`s₁(s, ·)` is strictly increasing on `[0, π]`. The statement is topological and holds for every
table of class `C¹`.

The normalisation `s < s₁ < s + ℓ` of the lift is the one for which the boundary maps are the
identity and the deck translation. The lift `τ_ℓ⁻¹ ∘ F'` is also a twist lift
(`TauCeti.ConvexTable.isTwistLift_closedBilliardLift_trans_stripDeck`), with boundary maps the
inverse deck translation and the identity.

## References

* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press, 1995, Section 9.2.
-/

public section

open Set

namespace TauCeti

namespace ConvexTable

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- **The billiard map is a twist map.** The billiard lift of a convex table, extended to the
closed strip `ℝ × [0, π]`, is a positive twist lift with period `ℓ`. -/
theorem isTwistLift_closedBilliardLift : IsTwistLift ℓ T.closedBilliardLift where
  apply_add_period := T.closedBilliardLift_add_period
  snd_apply_of_eq_left p hp := by
    obtain ⟨s, δ⟩ := p
    obtain rfl : δ = ⟨0, le_rfl, Real.pi_pos.le⟩ := Subtype.ext hp
    simp
  snd_apply_of_eq_right p hp := by
    obtain ⟨s, δ⟩ := p
    obtain rfl : δ = ⟨Real.pi, Real.pi_pos.le, le_rfl⟩ := Subtype.ext hp
    simp
  strictMono_fst_apply := T.strictMono_closedBilliardLift_fst

/-- Composing the extended billiard lift with a deck translation `τ_ℓ^m` gives a twist lift; for
`m = -1` its boundary maps are `τ_ℓ⁻¹` on `δ = 0` and the identity on `δ = π`. -/
theorem isTwistLift_closedBilliardLift_trans_stripDeck (m : ℤ) :
    IsTwistLift ℓ (T.closedBilliardLift.trans (stripDeck ℓ m (Icc 0 Real.pi))) :=
  T.isTwistLift_closedBilliardLift.trans_stripDeck m

end ConvexTable

end TauCeti
