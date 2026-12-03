/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Vanishing at infinity in `ℓ∞`

`lp.isClosed_setOf_tendsto_norm` shows that the families whose coordinate norms tend to zero
along a filter form a closed subset of `ℓ∞`. For the cofinite filter,
`TauCeti.closure_finite_support_eq_tendsto_cofinite` identifies this subset as the closure of
the finitely supported families. For `ℕ`-indexed sequences this describes the classical space
`c₀` inside `ℓ∞`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace lp

/-- The bounded families whose coordinate norms tend to zero along a filter `l` form a closed
subset of `lp E ∞`. -/
theorem isClosed_setOf_tendsto_norm {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (l : Filter ι) :
    IsClosed {a : lp E ∞ | Tendsto (fun i ↦ ‖a i‖) l (𝓝 0)} := by
  have h : UniformEquicontinuous (fun (i : ι) (a : lp E ∞) ↦ ‖a i‖) :=
    LipschitzWith.uniformEquicontinuous _ 1 fun i ↦ by
      simpa only [one_mul, Function.comp_def] using
        lipschitzWith_one_norm.comp (lp.lipschitzWith_one_eval ∞ i)
  exact h.equicontinuous.isClosed_setOfPred_tendsto continuous_const

end lp

namespace TauCeti

/-- In the bounded product `lp E ∞` of a family of normed additive commutative groups, the
closure of the finitely supported families consists of the families whose coordinate norms tend
to `0` along `Filter.cofinite`. For sequences indexed by `ℕ`, this is the usual `c₀`
condition of tending to `0` as the index tends to infinity. -/
theorem closure_finite_support_eq_tendsto_cofinite {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] :
    closure {a : lp E ∞ | Set.Finite {i | a i ≠ 0}} =
      {a | Tendsto (fun i ↦ ‖a i‖) cofinite (𝓝 0)} := by
  classical
  refine le_antisymm (closure_minimal ?_ (lp.isClosed_setOf_tendsto_norm cofinite)) ?_
  · intro a ha
    have hz : ∀ᶠ i in cofinite, a i = 0 := eventually_cofinite.2 ha
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with i hi
    simp only [hi, norm_zero]
  · intro a ha
    have hsum : HasSum (fun i ↦ lp.single ∞ i (a i)) a :=
      lp.hasSum_single_of_tendsto_cofinite ha
    refine mem_closure_of_tendsto hsum (Eventually.of_forall fun s ↦ ?_)
    refine s.finite_toSet.subset ?_
    have hs := lp.support_sum_single_subset (p := ∞) (s := s) (g := id) (v := fun i ↦ a i)
    rw [Set.image_id] at hs
    simpa only [id_eq] using hs

end TauCeti
