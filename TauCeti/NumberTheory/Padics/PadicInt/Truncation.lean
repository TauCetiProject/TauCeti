/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Truncations of `p`-adic integers as continuous maps

The truncation `x ↦ (toZModPow n x).val` sends a `p`-adic integer `x` to its representative
`x.appr n ∈ {0, …, pⁿ - 1}` modulo `pⁿ`. It is a locally constant continuous map
`PadicInt.truncContinuousMap n : C(ℤ_[p], ℤ_[p])` within distance `p⁻ⁿ` of the identity, so these
maps converge uniformly to the identity. Composing with them approximates every continuous function
`f` on `ℤ_p`, with values in any topological space, by the functions `f ∘ truncContinuousMap n`,
which are constant on the residue classes modulo `pⁿ` and equal to `f a` on the class of `a`.

## Main definitions

* `PadicInt.truncContinuousMap n`: the truncation `x ↦ (toZModPow n x).val`, as a continuous map.

## Main results

* `PadicInt.tendsto_truncContinuousMap`: the truncations converge to the identity of `ℤ_p`, by
  `PadicInt.norm_sub_appr_le_of_le`.
* `PadicInt.tendsto_comp_truncContinuousMap`: `f ∘ truncContinuousMap n` converges to `f`.
-/

public noncomputable section

open Filter Topology

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]

/-- The truncation `x ↦ (toZModPow n x).val` of a `p`-adic integer to its representative
`x.appr n` in `{0, …, pⁿ - 1}` modulo `pⁿ`, as a (locally constant) continuous map. -/
def truncContinuousMap (n : ℕ) : C(ℤ_[p], ℤ_[p]) where
  toFun x := ((toZModPow n x).val : ℤ_[p])
  continuous_toFun := by
    simp_rw [val_toZModPow_eq_appr]
    exact (continuous_of_discreteTopology (f := ((↑) : ℕ → ℤ_[p]))).comp (continuous_appr n)

@[simp]
theorem truncContinuousMap_apply (n : ℕ) (x : ℤ_[p]) :
    truncContinuousMap n x = ((toZModPow n x).val : ℤ_[p]) :=
  (rfl)

/-- The truncations modulo `pⁿ` converge uniformly to the identity of `ℤ_p`. -/
theorem tendsto_truncContinuousMap :
    Tendsto (truncContinuousMap (p := p)) atTop (𝓝 (ContinuousMap.id ℤ_[p])) := by
  refine (Metric.tendsto_atTop (u := truncContinuousMap (p := p))).2 fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_pow_neg_lt p hε
  refine ⟨k, fun n hn ↦ lt_of_le_of_lt ((ContinuousMap.dist_le
    (zpow_nonneg (Nat.cast_nonneg p) _)).2 fun x ↦ ?_) hk⟩
  rw [ContinuousMap.id_apply, truncContinuousMap_apply, val_toZModPow_eq_appr, dist_eq_norm,
    norm_sub_rev]
  exact norm_sub_appr_le_of_le x hn

/-- **Approximation by step functions.** A continuous function `f` on `ℤ_p` is the limit of the
functions `f ∘ truncContinuousMap n`, constant on the residue classes modulo `pⁿ`. -/
theorem tendsto_comp_truncContinuousMap {X : Type*} [TopologicalSpace X] (f : C(ℤ_[p], X)) :
    Tendsto (fun n ↦ f.comp (truncContinuousMap n)) atTop (𝓝 f) := by
  simpa only [ContinuousMap.comp_id, Function.comp_def] using
    ((ContinuousMap.continuous_postcomp f).tendsto _).comp tendsto_truncContinuousMap

end PadicInt
