/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sets.FellTopology
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Order.Compact

/-!
# Examples of convergence in the Fell topology

Sequences of closed subsets of `ℝ` and their limits in the Fell topology
`TauCeti.fellTopology`:

* the singletons `{n}` and the half-lines `[n, ∞)` converge to `∅`: every compact set is missed
  for large `n`, although every `[n, ∞)` is unbounded;
* the pairs `{0, n}` converge to `{0}`, although their Hausdorff distance to `{0}` is `n`: the
  Fell topology is not the topology of the Hausdorff distance that Mathlib puts on `Closeds ℝ`;
* the constant sequence `∅` does not converge to `{0}`, since `{0}` hits the open set `ℝ`;
* the singletons `{(-1) ^ n}` have no Fell limit: along the even and the odd indices they are
  constant, with the different Kuratowski limits `{1}` and `{-1}`.

The miss conditions in the first three examples all come from
`TauCeti.FellTopologyExample.eventually_forall_mem_lt_natCast`: a set bounded above lies below `n`
for every large natural number `n`.
-/

open Filter Set Topology TopologicalSpace

namespace TauCeti.FellTopologyExample

/-- A subset of `ℝ` bounded above lies below `n` for every large natural number `n`. -/
public theorem eventually_forall_mem_lt_natCast {C : Set ℝ} (hC : BddAbove C) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ C, x < n := by
  obtain ⟨b, hb⟩ := hC
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop b] with n hn x hx
  exact (hb hx).trans_lt hn

/-- In `ℝ`, the singletons `{n}` converge to `∅` in the Fell topology. -/
example : Tendsto (fun n : ℕ ↦ ({(n : ℝ)} : Closeds ℝ)) atTop (@nhds _ (fellTopology ℝ) ⊥) := by
  refine tendsto_nhds_fell_bot_iff.2 fun C hC ↦ ?_
  filter_upwards [eventually_forall_mem_lt_natCast hC.bddAbove] with n hn
  simpa using fun h ↦ (hn _ h).false

/-- In `ℝ`, the unbounded half-lines `[n, ∞)` converge to `∅` in the Fell topology. -/
example : Tendsto (fun n : ℕ ↦ (⟨Ici (n : ℝ), isClosed_Ici⟩ : Closeds ℝ)) atTop
    (@nhds _ (fellTopology ℝ) ⊥) := by
  refine tendsto_nhds_fell_bot_iff.2 fun C hC ↦ ?_
  filter_upwards [eventually_forall_mem_lt_natCast hC.bddAbove] with n hn
  exact disjoint_left.2 fun x (hx : (n : ℝ) ≤ x) hxC ↦ (hx.trans_lt (hn x hxC)).false

/-- In `ℝ`, the pairs `{0, n}` converge to `{0}` in the Fell topology. -/
example : Tendsto (fun n : ℕ ↦ (⟨{0, (n : ℝ)}, (toFinite _).isClosed⟩ : Closeds ℝ)) atTop
    (@nhds _ (fellTopology ℝ) {0}) := by
  refine tendsto_nhds_fell_iff.2 ⟨fun C hC hC0 ↦ ?_, fun U _ hU ↦ .of_forall fun n ↦ ?_⟩
  · filter_upwards [eventually_forall_mem_lt_natCast hC.bddAbove] with n hn
    simp only [Closeds.coe_mk, disjoint_insert_left, disjoint_singleton_left]
    exact ⟨by simpa using hC0, fun h ↦ (hn _ h).false⟩
  · exact ⟨0, by simp, by simpa using hU⟩

/-- The constant sequence `∅` does not converge to `{0}` in the Fell topology. -/
example : ¬Tendsto (fun _ : ℕ ↦ (⊥ : Closeds ℝ)) atTop (@nhds _ (fellTopology ℝ) {0}) := fun h ↦ by
  obtain ⟨_, hn⟩ := ((tendsto_nhds_fell_iff.1 h).2 univ isOpen_univ (by simp)).exists
  simp at hn

/-- In `ℝ`, the singletons `{(-1) ^ n}` have no limit in the Fell topology. -/
example : ¬∃ F₀ : Closeds ℝ,
    Tendsto (fun n : ℕ ↦ ({(-1) ^ n} : Closeds ℝ)) atTop (@nhds _ (fellTopology ℝ) F₀) := by
  rintro ⟨F₀, h⟩
  have h := tendsto_fell_iff.1 h
  -- Along the even and the odd indices the sets are the constants `{1}` and `{-1}`.
  have h₁ : IsKuratowskiLimit atTop (fun _ : ℕ ↦ ({1} : Set ℝ)) F₀ := by
    convert h.comp (strictMono_mul_left_of_pos two_pos).tendsto_atTop using 1
    ext n : 1
    simp [pow_mul]
  have h₂ : IsKuratowskiLimit atTop (fun _ : ℕ ↦ ({-1} : Set ℝ)) F₀ := by
    convert h.comp ((strictMono_mul_left_of_pos two_pos).add_const 1).tendsto_atTop using 1
    ext n : 1
    simp [pow_succ, pow_mul]
  have := (h₁.unique (isKuratowskiLimit_const _ _)).symm.trans
    (h₂.unique (isKuratowskiLimit_const _ _))
  norm_num [closure_singleton] at this

end TauCeti.FellTopologyExample
