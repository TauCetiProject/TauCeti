/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Algebra.Order.BigOperators.Majorization
import TauCeti.Analysis.Convex.HardyLittlewoodPolya
import TauCeti.Analysis.Convex.Majorization

/-!
# Permutation-invariant seminorms are contracted by doubly stochastic matrices

Let `p` be a seminorm on real vectors `ι → ℝ`, for a finite index type `ι`, that is invariant under
permutations of the coordinates. If `x` is majorized by `y`, then `x` is a convex combination of
rearrangements `y ∘ σ` of `y`, at each of which `p` takes the value `p y`, so `p x ≤ p y`. In
particular `p (D *ᵥ x) ≤ p x` for every doubly stochastic matrix `D`.

No sign invariance is assumed, so this covers more than the symmetric gauges
(`Seminorm.IsSymmetricGauge`): for instance, the seminorm `x ↦ |∑ i, x i|` on all of `ι → ℝ`, or the
oscillation of the coordinates of `x`. Among the symmetric gauges are the `ℓᵖ` norms for
`1 ≤ p ≤ ∞`, for which the two statements are recorded separately.

## Main results

* `TauCeti.Majorizes.seminorm_le`: a permutation-invariant seminorm is monotone for majorization.
* `Seminorm.apply_mulVec_le_of_mem_doublyStochastic`: a doubly stochastic matrix contracts every
  permutation-invariant seminorm.
* `TauCeti.Majorizes.norm_toLp_le`, `Matrix.norm_toLp_mulVec_le_of_mem_doublyStochastic`: the same
  for the `ℓᵖ` norms, `1 ≤ p ≤ ∞`. For `p = 2` the latter restates the operator norm bound
  `Matrix.l2_opNorm_le_one_of_mem_doublyStochastic`.

## References

* A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer (2011), 3.C.2 (p. 97).
-/

public section

open Matrix WithLp
open scoped ENNReal

variable {ι : Type*} [Fintype ι]

/-- **Permutation-invariant seminorms are monotone for majorization.** If `x` is majorized by `y`,
then `p x ≤ p y` for every seminorm `p` on `ι → ℝ` that is invariant under permutations of the
coordinates. -/
theorem TauCeti.Majorizes.seminorm_le {x y : ι → ℝ} (hxy : Majorizes x y)
    {p : Seminorm ℝ (ι → ℝ)} (hp : ∀ (σ : Equiv.Perm ι) (x : ι → ℝ), p (x ∘ σ) = p x) :
    p x ≤ p y := by
  -- A convex function on a convex hull is bounded by its value at some generator.
  obtain ⟨_, ⟨σ, rfl⟩, h⟩ := p.convexOn.exists_ge_of_mem_convexHull (Set.subset_univ _)
    ((mem_convexHull_range_comp_perm_iff_majorizes x y).2 hxy)
  exact h.trans_eq (hp σ y)

/-- **Doubly stochastic matrices contract permutation-invariant seminorms.** If the seminorm `p` on
`ι → ℝ` is invariant under permutations of the coordinates and `D` is doubly stochastic, then
`p (D *ᵥ x) ≤ p x`. -/
theorem Seminorm.apply_mulVec_le_of_mem_doublyStochastic [DecidableEq ι]
    {p : Seminorm ℝ (ι → ℝ)} (hp : ∀ (σ : Equiv.Perm ι) (x : ι → ℝ), p (x ∘ σ) = p x)
    {D : Matrix ι ι ℝ} (hD : D ∈ doublyStochastic ℝ ι) (x : ι → ℝ) : p (D *ᵥ x) ≤ p x :=
  (TauCeti.majorizes_mulVec_of_mem_doublyStochastic hD x).seminorm_le hp

/-- The `ℓᵖ` norms, `1 ≤ p ≤ ∞`, are monotone for majorization. -/
theorem TauCeti.Majorizes.norm_toLp_le {x y : ι → ℝ} (hxy : Majorizes x y) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : ‖toLp p x‖ ≤ ‖toLp p y‖ := by
  classical
  simpa using hxy.seminorm_le (Seminorm.isSymmetricGauge_piLp p).map_comp_perm

/-- A doubly stochastic matrix contracts the `ℓᵖ` norm for every `1 ≤ p ≤ ∞`. -/
theorem Matrix.norm_toLp_mulVec_le_of_mem_doublyStochastic [DecidableEq ι] {D : Matrix ι ι ℝ}
    (hD : D ∈ doublyStochastic ℝ ι) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : ι → ℝ) :
    ‖toLp p (D *ᵥ x)‖ ≤ ‖toLp p x‖ :=
  (TauCeti.majorizes_mulVec_of_mem_doublyStochastic hD x).norm_toLp_le p
