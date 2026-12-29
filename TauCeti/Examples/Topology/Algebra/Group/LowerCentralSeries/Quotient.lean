/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Quotient
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Heisenberg

/-!
# Class-two quotients of `ℤ_p²` and of the Heisenberg group over `ℤ_p`

Two checks of the maximal quotient `G²` of class at most two. The commutative group `ℤ_p²` is its
own class-two quotient. So is the Heisenberg group over `ℤ_p`, but its largest commutative Hausdorff
quotient is smaller: in general `G²` is not the abelianization of `G`.
-/

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- `ℤ_p²` is its own class-two quotient. -/
noncomputable example : maximalNilpotentQuotient 2 (Multiplicative (ℤ_[p] × ℤ_[p])) ≃ₜ*
    Multiplicative (ℤ_[p] × ℤ_[p]) :=
  maximalNilpotentQuotient.equivOfLowerCentralSeriesEqBot <| le_bot_iff.mp <|
    (Subgroup.lowerCentralSeries_antitone _ one_le_two).trans
      (Subgroup.lowerCentralSeries_one_eq_bot_iff.mpr inferInstance).le

/-- The Heisenberg group over `ℤ_p` is its own class-two quotient. -/
noncomputable example : maximalNilpotentQuotient 2 (HeisenbergGroup ℤ_[p]) ≃ₜ*
    HeisenbergGroup ℤ_[p] :=
  maximalNilpotentQuotient.equivOfLowerCentralSeriesEqBot
    (closedLowerCentralSeries_eq_bot_iff.mp HeisenbergGroup.closedLowerCentralSeries_two_eq_bot)

/-- The Heisenberg group over `ℤ_p` does not embed in its largest commutative Hausdorff quotient. -/
example : ¬ Function.Injective (maximalNilpotentQuotient.mk 1 (HeisenbergGroup ℤ_[p])) := by
  rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', closedLowerCentralSeries_eq_bot_iff,
    Subgroup.lowerCentralSeries_one_eq_bot_iff]
  intro h
  have h1 := congrArg HeisenbergGroup.z
    (h.is_comm.comm (⟨1, 0, 0⟩ : HeisenbergGroup ℤ_[p]) ⟨0, 1, 0⟩)
  simp at h1

end TauCeti
