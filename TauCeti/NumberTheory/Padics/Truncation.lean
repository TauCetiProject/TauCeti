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

* `PadicInt.dist_truncContinuousMap_le`: the truncation modulo `pⁿ` moves points by at most `p⁻ⁿ`.
* `PadicInt.tendsto_truncContinuousMap`: the truncations converge to the identity of `ℤ_p`.
* `PadicInt.tendsto_comp_truncContinuousMap`: `f ∘ truncContinuousMap n` converges to `f`.
-/

public noncomputable section

open Filter Topology

namespace PadicInt

variable {p : ℕ} [hp : Fact p.Prime]

/-- The truncation `x ↦ (toZModPow n x).val` of a `p`-adic integer to its representative
`x.appr n` in `{0, …, pⁿ - 1}` modulo `pⁿ`, as a (locally constant) continuous map. -/
@[expose] def truncContinuousMap (n : ℕ) : C(ℤ_[p], ℤ_[p]) where
  toFun x := ((toZModPow n x).val : ℤ_[p])
  continuous_toFun :=
    (continuous_of_discreteTopology (f := fun a : ZMod (p ^ n) ↦ (a.val : ℤ_[p]))).comp
      (continuous_toZModPow n)

@[simp]
theorem truncContinuousMap_apply (n : ℕ) (x : ℤ_[p]) :
    truncContinuousMap n x = ((toZModPow n x).val : ℤ_[p]) :=
  rfl

/-- The truncation modulo `pⁿ` moves every `p`-adic integer by at most `p⁻ⁿ`. -/
theorem dist_truncContinuousMap_le (n : ℕ) (x : ℤ_[p]) :
    dist (truncContinuousMap n x) x ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [dist_le_pow_iff_toZModPow_eq, truncContinuousMap_apply, map_natCast, ZMod.natCast_zmod_val]

/-- The truncations modulo `pⁿ` converge uniformly to the identity of `ℤ_p`. -/
theorem tendsto_truncContinuousMap :
    Tendsto (truncContinuousMap (p := p)) atTop (𝓝 (ContinuousMap.id ℤ_[p])) := by
  refine (Metric.tendsto_atTop (u := truncContinuousMap (p := p))).2 fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_pow_neg_lt p hε
  refine ⟨k, fun n hn ↦ lt_of_le_of_lt ?_ hk⟩
  refine ((ContinuousMap.dist_le (C := (p : ℝ) ^ (-(n : ℤ)))
    (zpow_nonneg (Nat.cast_nonneg p) _)).2 fun x ↦ ?_).trans
    (zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (neg_le_neg (by exact_mod_cast hn)))
  rw [ContinuousMap.id_apply]
  exact dist_truncContinuousMap_le n x

/-- **Approximation by step functions.** A continuous function `f` on `ℤ_p` is the limit of the
functions `f ∘ truncContinuousMap n`, constant on the residue classes modulo `pⁿ`. -/
theorem tendsto_comp_truncContinuousMap {X : Type*} [TopologicalSpace X] (f : C(ℤ_[p], X)) :
    Tendsto (fun n ↦ f.comp (truncContinuousMap n)) atTop (𝓝 f) := by
  simpa only [ContinuousMap.comp_id, Function.comp_def] using
    ((ContinuousMap.continuous_postcomp f).tendsto _).comp tendsto_truncContinuousMap

end PadicInt
