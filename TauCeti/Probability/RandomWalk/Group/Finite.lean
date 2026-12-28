/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Harmonic
public import TauCeti.Probability.MarkovChain.RandomWalk
import TauCeti.Probability.RandomWalk.Group.Irreducible

/-!
# Random walks on finite groups and the Liouville property

Let `μ` be a probability measure on a finite group `G`. The random walk with step law `μ` moves from
`x` to `x * g` with `g ∼ μ`, and a function `u : G → ℝ` is harmonic for it when `u x` is the mean of
`u (x * g)` for every `x`. This file shows that all harmonic functions are constant exactly when the
points charged by `μ` generate `G`.

This contrasts with infinite groups, where a generating step law can have nonconstant bounded
harmonic functions: the simple random walk on a free group of rank at least two is an example
(`TauCeti.not_hasLiouvilleProperty_multiplicativeWalk_freeWalkStep`).

## Main results

* `MeasureTheory.Measure.hasLiouvilleProperty_multiplicativeWalk_iff_of_finite`: the walk has the
  Liouville property exactly when the points charged by `μ` generate `G`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §14.2.
-/

public section

open ProbabilityTheory

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- **The Liouville property on a finite group.** The random walk on a finite group with step law
`μ` has only constant harmonic functions exactly when the points charged by `μ` generate the
group. -/
theorem hasLiouvilleProperty_multiplicativeWalk_iff_of_finite (μ : Measure G)
    [IsProbabilityMeasure μ] :
    (multiplicativeWalk μ).HasLiouvilleProperty ↔ Subgroup.closure {g | μ {g} ≠ 0} = ⊤ := by
  rw [Kernel.hasLiouvilleProperty_iff_exists_forall_reaches,
    ← isIrreducible_count_multiplicativeWalk_iff_of_finite,
    isIrreducible_count_multiplicativeWalk_iff, Submonoid.eq_top_iff']
  simp only [reaches_multiplicativeWalk_iff]
  exact ⟨fun ⟨y, hy⟩ g => by simpa using hy (y * g⁻¹), fun h => ⟨1, fun x => h _⟩⟩

end MeasureTheory.Measure
