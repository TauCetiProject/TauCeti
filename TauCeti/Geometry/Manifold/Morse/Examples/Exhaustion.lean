/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Geometry.Manifold.Exhaustion
import TauCeti.Geometry.Manifold.Morse.Examples.QuadraticWell
import TauCeti.Topology.Algebra.Polynomial.Basic
import TauCeti.Topology.Maps.Proper.Metric
import TauCeti.Topology.MetricSpace.ProperSpace

/-!
# Examples of proper exhaustions and proper Morse functions

A proper Morse function bounded below is produced by approximating a smooth proper exhaustion
within distance `1` (`ContMDiffMap.exists_isMorse_isProperMap_mem_ball`,
`TauCeti.exists_isMorse_isProperMap_bddBelow`), and the exhaustion itself can be controlled by a
prescribed compact exhaustion (`CompactExhaustion.exists_contMDiffMap_isProperMap`). This file
tests these statements on `ℝ`, on an empty manifold and on the discrete manifold `ℕ`.

* **A controlled exhaustion.** For the compact exhaustion of `ℝ` by the intervals `[-n, n]`, the
  closed balls of natural radius about `0` (`CompactExhaustion.closedBall`), a point `x` first
  enters at the index `⌈|x|⌉₊` (`CompactExhaustion.find_closedBall`). So there is a smooth proper
  function `g` with `g x ≥ ⌈|x|⌉₊ ≥ 0` whose sublevel `{g ≤ n}` lies in `[-n, n]`
  (`TauCeti.exists_contMDiffMap_isProperMap_natCeil_abs_le`).
* **A bounded function is no exhaustion.** The sublevel `{arctan ≤ 2}` is all of `ℝ`
  (`TauCeti.setOf_arctan_le_two`), so `arctan` is not proper (`TauCeti.not_isProperMap_arctan`).
  In general a proper map into a proper metric space has bounded range exactly when its source is
  compact (`IsProperMap.isBounded_range_iff_compactSpace`).

* **A proper Morse function bounded below, and its perturbations.** The function `x ↦ x²` on `ℝ`
  is Morse (`TauCeti.isMorse_sq_real`), proper (`TauCeti.isProperMap_pow`) and bounded below by
  `0`. A continuous function within distance less than `1` of it is again proper
  (`IsProperMap.of_dist_le`) and bounded below by `-1`. An unbounded perturbation can destroy
  this: adding `-x²` gives the constant `0`, which is not proper on the noncompact space `ℝ`
  (`isProperMap_const_iff`).
* **The empty manifold.** On an empty manifold the unique function is Morse
  (`TauCeti.isMorse_of_isEmpty`), proper, as a continuous map from a compact space
  (`Continuous.isProperMap`), and bounded below.
* **A countable discrete manifold.** With the charts of `ChartedSpace.ofDiscreteTopology` over the
  zero-dimensional model `Fin 0 → ℝ`, every function on `ℕ` is Morse
  (`TauCeti.isMorse_of_subsingleton`), every point is a critical point
  (`TauCeti.criticalPoints_eq_univ_of_subsingleton`) and every Morse index is `0`
  (`TauCeti.manifoldMorseIndex_eq_zero_of_subsingleton`). The function `n ↦ n` is proper, being a
  closed embedding (`Nat.isClosedEmbedding_coe_real`), while a constant function is not, since `ℕ`
  is not compact (`isProperMap_const_iff`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer, 2013, Proposition 2.28
  (smooth exhaustion functions).
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §6, Corollary 6.8, for the existence of a Morse function with compact sublevels.
-/

public section

open Set Real
open scoped ContDiff Manifold

namespace TauCeti

/-! ### A controlled exhaustion of the real line -/

/-- **A controlled exhaustion of the real line.** There is a smooth proper function `g` on `ℝ`
with `g x ≥ ⌈|x|⌉₊` for every `x`, so that its sublevel `{g ≤ n}` at a natural height `n` lies in
`[-n, n]`. It is the exhaustion controlled by the compact exhaustion of `ℝ` by the intervals
`[-n, n]`, which `x` first enters at the index `⌈|x|⌉₊`. -/
theorem exists_contMDiffMap_isProperMap_natCeil_abs_le :
    ∃ g : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯, IsProperMap g ∧ (∀ x, (⌈|x|⌉₊ : ℝ) ≤ g x) ∧
      ∀ n : ℕ, {x | g x ≤ n} ⊆ Icc (-n : ℝ) n := by
  let K := CompactExhaustion.closedBall (0 : ℝ)
  obtain ⟨g, hg, hgK⟩ := K.exists_contMDiffMap_isProperMap 𝓘(ℝ)
  have hfind (x : ℝ) : K.find x = ⌈|x|⌉₊ := by simp [K]
  refine ⟨g, hg, fun x ↦ hfind x ▸ hgK x, fun n x hx ↦ ?_⟩
  rw [← Real.closedBall_zero_eq_Icc, ← CompactExhaustion.closedBall_apply, K.mem_iff_find_le]
  exact_mod_cast (hgK x).trans hx

/-! ### A bounded function is no exhaustion -/

/-- The sublevel `{arctan ≤ 2}` is all of `ℝ`, since `arctan < π / 2 < 2`. -/
theorem setOf_arctan_le_two : {x : ℝ | arctan x ≤ 2} = univ :=
  eq_univ_of_forall fun x ↦ (arctan_lt_pi_div_two x).le.trans (by linarith [pi_le_four])

/-- The bounded function `arctan` is not proper on `ℝ`. -/
theorem not_isProperMap_arctan : ¬ IsProperMap arctan := fun h ↦
  not_compactSpace_iff.2 inferInstance
    (h.isBounded_range_iff_compactSpace.1 (range_arctan ▸ Metric.isBounded_Ioo _ _))

/-! ### A proper Morse function bounded below, and its perturbations -/

-- `x ↦ x²` is a proper Morse function on `ℝ`, bounded below by `0`.
example : IsMorse 𝓘(ℝ) (fun x : ℝ ↦ x ^ 2) ∧ IsProperMap (fun x : ℝ ↦ x ^ 2) ∧
    ∀ x : ℝ, 0 ≤ x ^ 2 :=
  ⟨isMorse_sq_real, isProperMap_pow two_ne_zero, sq_nonneg⟩

-- A continuous perturbation of `x ↦ x²` of size less than `1` is proper and bounded below by
-- `-1`.
example (g : ℝ → ℝ) (hg : Continuous g) (hfg : ∀ x, |g x - x ^ 2| < 1) :
    IsProperMap g ∧ ∀ x, -1 < g x := by
  refine ⟨(isProperMap_pow two_ne_zero).of_dist_le hg (C := 1) fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [dist_comm, Real.dist_eq]
    exact (hfg x).le
  · linarith [(abs_lt.1 (hfg x)).1, sq_nonneg x]

-- The unbounded perturbation `-x²` of `x ↦ x²` is the constant `0`, which is not proper.
example : ¬ IsProperMap (fun x : ℝ ↦ x ^ 2 + -x ^ 2) := by
  simp only [add_neg_cancel, isProperMap_const_iff]
  exact not_compactSpace_iff.2 inferInstance

/-! ### The empty manifold -/

-- On an empty manifold the unique function is Morse, proper and bounded below.
example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] [IsEmpty M] (I : ModelWithCorners ℝ E H) (f : M → ℝ) :
    IsMorse I f ∧ IsProperMap f ∧ BddBelow (range f) :=
  ⟨isMorse_of_isEmpty, continuous_of_discreteTopology.isProperMap, by simp⟩

/-! ### A countable discrete manifold -/

section Nat

attribute [local instance] ChartedSpace.ofDiscreteTopology

-- On `ℕ`, modelled on the zero-dimensional space `Fin 0 → ℝ`, the function `n ↦ n` is a proper
-- Morse function bounded below, all of whose points are critical points of index `0`.
example : IsMorse 𝓘(ℝ, Fin 0 → ℝ) (fun n : ℕ ↦ (n : ℝ)) ∧
    IsProperMap (fun n : ℕ ↦ (n : ℝ)) ∧ BddBelow (range fun n : ℕ ↦ (n : ℝ)) ∧
    criticalPoints 𝓘(ℝ, Fin 0 → ℝ) (fun n : ℕ ↦ (n : ℝ)) = univ ∧
    ∀ n : ℕ, manifoldMorseIndex 𝓘(ℝ, Fin 0 → ℝ) (fun n : ℕ ↦ (n : ℝ)) n = 0 :=
  ⟨isMorse_of_subsingleton, Nat.isClosedEmbedding_coe_real.isProperMap,
    ⟨0, by rintro _ ⟨n, rfl⟩; exact n.cast_nonneg⟩, criticalPoints_eq_univ_of_subsingleton,
    fun _ ↦ manifoldMorseIndex_eq_zero_of_subsingleton⟩

-- A constant function on `ℕ` is not proper, since `ℕ` is not compact.
example : ¬ IsProperMap (fun _ : ℕ ↦ (0 : ℝ)) := by
  rw [isProperMap_const_iff]
  exact not_compactSpace_iff.2 inferInstance

end Nat

end TauCeti
