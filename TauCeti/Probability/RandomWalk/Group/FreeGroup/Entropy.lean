/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Group.AvezEntropy
public import TauCeti.Probability.RandomWalk.Group.FreeGroup.Speed
import Mathlib.SetTheory.Cardinal.Free
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.RandomWalk.Group.EntropyLowerBound

/-!
# The entropy of the simple random walk on a free group

Let `α` be a finite type with `k = |α|` elements. The simple random walk on `FreeGroup α` has the
step law `μ = TauCeti.freeWalkStep α`, uniform on the `2k` free generators and their inverses. This
file computes the entropy `H(μ) = log (2k)` of one step and bounds the Avez entropy
`h(μ) = lim H(μ^{*n}) / n` from below:

```text
2 log (k / √(2k - 1)) ≤ h(μ).
```

This is Avez's inequality `2 log (1 / ρ) ≤ h(μ)` for symmetric walks, evaluated at Kesten's
spectral radius `ρ = √(2k - 1) / k`. Since `k² - (2k - 1) = (k - 1)²`, the bound is positive for
`k ≥ 2`, so the simple random walk on a free group of rank at least two has positive entropy. For
`k = 1` the group is `ℤ` and the lower bound is `0`.

## Main results

* `TauCeti.countablePartitionEntropy_freeWalkStep`: `H(μ) = log (2k)`.
* `TauCeti.two_mul_log_div_sqrt_le_avezEntropy_freeWalkStep`: `2 log (k / √(2k - 1)) ≤ h(μ)`.
* `TauCeti.avezEntropy_freeWalkStep_pos`: `0 < h(μ)` for `k ≥ 2`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 14.6, p. 473 (Avez's inequality), and §6.3, pp. 188–189 (the spectral radius of the
  regular tree).
* H. Kesten, *Symmetric random walks on groups*, Trans. Amer. Math. Soc. 92 (1959), 336–354.
-/

public section

open MeasureTheory Measure FreeGroup
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [Fintype α] [MeasurableSpace (FreeGroup α)]
  [MeasurableSingletonClass (FreeGroup α)]

/-- **The entropy of one step** of the simple random walk on the free group on `k = |α|` generators
is `log (2k)`, since the step law is uniform on the `2k` free generators and their inverses. -/
@[simp]
theorem countablePartitionEntropy_freeWalkStep :
    countablePartitionEntropy (freeWalkStep α) id =
      ENNReal.ofReal (Real.log (2 * Fintype.card α)) := by
  classical
  simp [freeWalkStep_eq_uniformOfFinset, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    countablePartitionEntropy_uniformOn_of_injOn (Set.injOn_id _), card_sphere_one]

/-- **Entropy lower bound for the simple random walk on a free group.** With `k = |α|`, the Avez
entropy of the walk is at least `2 log (k / √(2k - 1))`. This is Avez's inequality at Kesten's
spectral radius `√(2k - 1) / k`. For `k ≤ 1` the bound is `0`. -/
theorem two_mul_log_div_sqrt_le_avezEntropy_freeWalkStep :
    ENNReal.ofReal (2 * Real.log (Fintype.card α / √(2 * Fintype.card α - 1))) ≤
      (freeWalkStep α).avezEntropy := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · simp
  have h := two_mul_log_inv_walkSpectralRadius_le_avezEntropy (freeWalkStep α) fun g ↦ by simp
  simpa only [freeWalkStep_real_singleton, walkSpectralRadius_freeGroupStep, inv_div] using h

/-- **The simple random walk on a free group of rank at least two has positive Avez entropy.** -/
theorem avezEntropy_freeWalkStep_pos [Nontrivial α] : 0 < (freeWalkStep α).avezEntropy := by
  refine lt_of_lt_of_le ?_ two_mul_log_div_sqrt_le_avezEntropy_freeWalkStep
  -- `√(2k - 1) < k` for `k ≥ 2`, as `k² - (2k - 1) = (k - 1)² > 0`
  have hk : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.one_lt_card
  have hlog : 0 < Real.log (Fintype.card α / √(2 * Fintype.card α - 1)) := by
    refine Real.log_pos ((one_lt_div (Real.sqrt_pos.2 (by linarith))).2 ?_)
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  exact ENNReal.ofReal_pos.2 (by positivity)

end TauCeti
