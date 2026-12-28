/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.UnitsDecomposition.ClosedSubgroup

/-!
# Images of compact p-adic unit characters

The image of a continuous character of a compact group into `ℤ_pˣ` is finite or has an open
subgroup topologically isomorphic to the additive `ℤ_p`, by the classification of closed
subgroups of the p-adic units. This is the finite-or-one-dimensional character-image
hypothesis in the Tate–Sen character criterion.

## Main result

* `ContinuousMonoidHom.finite_range_or_exists_openSubgroup_padicInt_equiv`.
-/

public section

namespace ContinuousMonoidHom

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
  [CompactSpace G] (χ : G →ₜ* ℤ_[p]ˣ)

/-- The image of a continuous p-adic unit character of a compact group is finite or has an
open subgroup topologically isomorphic to the additive p-adic integers. -/
theorem finite_range_or_exists_openSubgroup_padicInt_equiv :
    Finite χ.toMonoidHom.range ∨
      ∃ V : OpenSubgroup χ.toMonoidHom.range, Nonempty (V ≃ₜ* Multiplicative ℤ_[p]) := by
  by_cases h : Finite χ.toMonoidHom.range
  · exact Or.inl h
  · exact Or.inr (χ.toMonoidHom.range.exists_openSubgroup_padicInt_equiv_of_isClosed_of_not_finite
      (isCompact_range χ.continuous).isClosed h)

end ContinuousMonoidHom
