/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Order.Filter.Cofinite
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Vanishing at infinity in `ℓ∞`

`lp.isClosed_setOf_tendsto_cofinite` shows that the families vanishing at infinity form a
closed subset of `ℓ∞`. The theorem `TauCeti.closure_finite_support_eq_tendsto_cofinite`
identifies this subset as the closure of the finitely supported families. For `ℕ`-indexed
sequences this describes the classical space `c₀` inside `ℓ∞`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace lp

/-- The bounded families whose coordinate norms tend to zero along `Filter.cofinite` form a
closed subset of `lp E ∞`. -/
theorem isClosed_setOf_tendsto_cofinite {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] :
    IsClosed {a : lp E ∞ | Tendsto (fun i ↦ ‖a i‖) cofinite (𝓝 0)} := by
  refine isClosed_of_closure_subset fun a ha ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.1 ha (ε / 2) (half_pos hε)
  simp only [Set.mem_ofPred_eq] at hb
  filter_upwards [Metric.tendsto_nhds.1 hb (ε / 2) (half_pos hε)] with i hi
  rw [Real.dist_eq, sub_zero, abs_norm] at hi ⊢
  have hdist : ‖a i - b i‖ ≤ dist a b := by
    simpa only [dist_eq_norm, lp.coeFn_sub, Pi.sub_apply] using
      norm_apply_le_norm ENNReal.top_ne_zero (a - b) i
  calc ‖a i‖ ≤ ‖a i - b i‖ + ‖b i‖ := norm_le_norm_sub_add _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hdist.trans hab.le) hi
    _ = ε := add_halves ε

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
  refine le_antisymm (closure_minimal ?_ lp.isClosed_setOf_tendsto_cofinite) ?_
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
