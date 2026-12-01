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

`TauCeti.closure_finsupp_eq_c0` identifies the closure of the finitely supported families
with the families vanishing at infinity. The approximation uses
`lp.hasSum_single_of_tendsto_cofinite`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace TauCeti

/-- In the bounded product `lp E ∞` of a family of normed additive commutative groups, the
closure of the finitely supported families consists of the families whose coordinate norms tend
to `0` along `Filter.cofinite`. For sequences indexed by `ℕ`, this is the usual `c₀`
condition of tending to `0` as the index tends to infinity. -/
theorem closure_finsupp_eq_c0 {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] :
    closure {a : lp E ∞ | Set.Finite {i | a i ≠ 0}} =
      {a | Tendsto (fun i ↦ ‖a i‖) cofinite (𝓝 0)} := by
  classical
  ext a
  constructor
  · intro ha
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.1 ha ε hε
    have hz : ∀ᶠ i in cofinite, b i = 0 :=
      eventually_cofinite.2 hb
    filter_upwards [hz] with i hi
    have hdist : ‖a i‖ ≤ dist a b := by
      simpa only [dist_eq_norm, lp.coeFn_sub, Pi.sub_apply, hi, sub_zero] using
        lp.norm_apply_le_norm ENNReal.top_ne_zero (a - b) i
    simpa only [Real.dist_eq, sub_zero, abs_norm] using hdist.trans_lt hab
  · intro ha
    have hsum : HasSum (fun i ↦ lp.single ∞ i (a i)) a :=
      lp.hasSum_single_of_tendsto_cofinite ha
    refine mem_closure_of_tendsto hsum (Eventually.of_forall fun s ↦ ?_)
    refine s.finite_toSet.subset ?_
    have hs := lp.support_sum_single_subset (p := ∞) (s := s) (g := id) (v := fun i ↦ a i)
    rw [Set.image_id] at hs
    simpa only [id_eq] using hs

end TauCeti
