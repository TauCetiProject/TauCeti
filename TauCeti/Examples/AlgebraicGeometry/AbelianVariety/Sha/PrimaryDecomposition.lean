/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Sha.PrimaryDecomposition

/-!
# Examples: the `p`-primary part of the Tate–Shafarevich group

* If `Sha(A/K)[p^∞]` has no nonzero divisible subgroup, it is finite.
-/

public section

open TauCeti.AlgebraicGeometry TauCeti.AddCommGroup

universe u

namespace TauCeti.Examples.AbelianVarietyShaPrimaryDecomposition

variable {K : Type u} [Field K] [NumberField K] (A : AbelianVariety K) (p : ℕ) [Fact p.Prime]

/-- The `p`-primary part of `Sha(A/K)` is finite as soon as its maximal divisible subgroup is
trivial. -/
example (h : maxDivisible (AddCommGroup.primaryComponent A.sha p) = ⊥) :
    Finite (AddCommGroup.primaryComponent A.sha p) := by
  have := A.finite_primaryComponent_sha_quotient_maxDivisible p
  rw [h] at this
  exact Finite.of_equiv _ (QuotientAddGroup.quotientBot
    (G := AddCommGroup.primaryComponent A.sha p)).toEquiv

end TauCeti.Examples.AbelianVarietyShaPrimaryDecomposition
