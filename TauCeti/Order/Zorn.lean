/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Zorn

/-!
# Downward induction on a preorder via Zorn's lemma

This file provides a downward induction principle on a preorder
(`Order.forall_gt_of_chain_counterexample`): if every nonempty chain of counterexamples strictly
above `a` has an upper bound that is also a counterexample, and `P` holds at `m` whenever it holds
strictly above `m`, then `P` holds everywhere strictly above `a`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Etale/ProperFunctors.lean` (declaration
  `New.Variety.forall_gt_of_chain_counterexample`); Apache 2.0, Copyright 2026 Anthropic, PBC.
  Generalized from partial orders to preorders.
-/

public section

universe u

namespace Order

/-- Downward induction on a preorder via Zorn's lemma: if every nonempty chain of counterexamples
strictly above `a` has an upper bound that is a counterexample, and `P` holds at `m` whenever it
holds strictly above `m`, then `P` holds everywhere strictly above `a`. -/
theorem forall_gt_of_chain_counterexample {α : Type u} [Preorder α] {a : α}
    {P : ∀ b : α, a < b → Prop}
    (h_chain : ∀ c : Set α, (∀ b ∈ c, ∃ h : a < b, ¬P b h) → IsChain (· ≤ ·) c → c.Nonempty →
      ∃ (m : α) (h : a < m), ¬P m h ∧ ∀ b ∈ c, b ≤ m)
    (h_step : ∀ (m : α) (h : a < m), (∀ (b : α) (hb : m < b), P b (h.trans hb)) → P m h)
    (b : α) (hb : a < b) : P b hb := by
  by_contra h_fail
  obtain ⟨m, -, h_max⟩ :
      ∃ m : α, b ≤ m ∧ Maximal (· ∈ {b : α | ∃ h : a < b, ¬P b h}) m := by
    refine zorn_le_nonempty₀ _ (fun c hc_sub hc_chain z hz ↦ ?_) b ⟨hb, h_fail⟩
    obtain ⟨ub, ha_ub, hub_fail, h_le_ub⟩ := h_chain c hc_sub hc_chain ⟨z, hz⟩
    exact ⟨ub, ⟨ha_ub, hub_fail⟩, h_le_ub⟩
  obtain ⟨ha_m, hm_fail⟩ := h_max.prop
  refine hm_fail (h_step m ha_m fun d hd ↦ ?_)
  by_contra hd_fail
  exact h_max.not_gt ⟨ha_m.trans hd, hd_fail⟩ hd

end Order
