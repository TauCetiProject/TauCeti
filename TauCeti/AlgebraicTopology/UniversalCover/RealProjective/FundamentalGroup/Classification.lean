/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Line
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Zero
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization

/-!
# Fundamental groups of real projective spaces in every dimension

The fundamental group of real projective space has three dimension ranges:

* `RP⁰` is a point, so its fundamental group has one element;
* `RP¹` is a circle, so its fundamental group is infinite cyclic;
* `RPⁿ` has a two-element fundamental group for `2 ≤ n`.

The three group isomorphisms are constructed in the imported dimension-specific modules:
`TauCeti.RealProjectiveSpace.Zero.fundamentalGroupMulEquiv` in dimension zero,
`TauCeti.RealProjectiveSpace.Line.fundamentalGroupMulEquiv` in dimension one, and
`TauCeti.RealProjectiveSpace.fundamentalGroupMulEquiv` for `2 ≤ n`. This file records their
common cardinality consequence, and the nontriviality of the fundamental group in every positive
dimension for the real projectivization `ℙ ℝ (Fin (n + 1) → ℝ)`, the manifold model of `RPⁿ`
(through `TauCeti.RealProjectiveSpace.homeomorphProjectivization`). Recall that `Nat.card` is
zero on an infinite type, so the value zero in dimension one expresses infinitude, not an empty
fundamental group.

## Main results

* `TauCeti.RealProjectiveSpace.card_fundamentalGroup`: the cardinality trichotomy
  `1, 0, 2` in dimensions `0, 1, ≥ 2`, respectively.
* `TauCeti.RealProjectiveSpace.nontrivial_fundamentalGroup_projectivization`: for `n ≠ 0` the
  fundamental group of `ℙ ℝ (Fin (n + 1) → ℝ)` is nontrivial at every basepoint.

## References

* A. Hatcher, *Algebraic Topology*, Theorem 1.7 for the circle, and Example 1.43 for `RPⁿ` with
  `2 ≤ n`.
-/

public section

namespace TauCeti.RealProjectiveSpace

noncomputable section

/-- **The cardinality trichotomy for fundamental groups of real projective spaces.**

The values are `1` in dimension zero, `0` in dimension one because that fundamental group is
infinite, and `2` in every dimension at least two. -/
-- This is not a simp lemma: for symbolic `n`, its right-hand side is a stuck match on `n`.
theorem card_fundamentalGroup (n : ℕ) (x : RealProjectiveSpace n) :
    Nat.card (FundamentalGroup (RealProjectiveSpace n) x) =
      match n with
      | 0 => 1
      | 1 => 0
      | _ + 2 => 2 := by
  rcases n with _ | n
  · exact Zero.card_fundamentalGroup x
  · rcases n with _ | n
    · exact Line.card_fundamentalGroup x
    · exact card_fundamentalGroup_of_two_le (n + 2) (by omega) x

open scoped LinearAlgebra.Projectivization in
/-- For `n ≠ 0`, the fundamental group of the real projectivization `ℙ ℝ (Fin (n + 1) → ℝ)`, which
is homeomorphic to `RPⁿ` (`TauCeti.RealProjectiveSpace.homeomorphProjectivization`), is nontrivial
at every basepoint: it is infinite cyclic for `n = 1` and of order two for `n ≥ 2`. -/
theorem nontrivial_fundamentalGroup_projectivization {n : ℕ} (hn : n ≠ 0)
    (x : ℙ ℝ (Fin (n + 1) → ℝ)) : Nontrivial (FundamentalGroup (ℙ ℝ (Fin (n + 1) → ℝ)) x) := by
  have : Nontrivial (FundamentalGroup (RealProjectiveSpace n)
      ((homeomorphProjectivization n).symm x)) := by
    obtain rfl | hn₂ := eq_or_ne n 1
    · exact Line.nontrivial_fundamentalGroup _
    · exact nontrivial_fundamentalGroup n (by omega) _
  exact (FundamentalGroup.homeomorphMulEquiv (homeomorphProjectivization n).symm x).toEquiv
    |>.nontrivial

end

end TauCeti.RealProjectiveSpace
