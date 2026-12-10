/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Preorder.Chain

import Mathlib.Order.Zorn

/-!
# Downward induction by Zorn's lemma

If every nonempty chain of counterexamples to `P` has an upper bound that is again a
counterexample, and `P` holds at `m` as soon as it holds at every `b > m`, then `P` holds
everywhere: a maximal counterexample, given by `zorn_le_nonempty₀`, would be impossible.

## Main results

* `TauCeti.forall_of_isChain_counterexample`: downward Zorn induction.
* `TauCeti.forall_gt_of_isChain_counterexample`: the same, above a fixed `a`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`New.Variety.forall_gt_of_chain_counterexample` (stated above `a` there) in
`src/Lib/Cohomology/Etale/ProperFunctors.lean`.

Ports the approach of @weiwensangsang,
[Tau Ceti PR #47828](https://github.com/TauCetiProject/TauCeti/pull/47828).
-/

public section

namespace TauCeti

variable {α : Type*} [Preorder α] {a : α} {P : α → Prop}

/-- Downward induction by Zorn's lemma. If every nonempty chain of counterexamples to `P` has
an upper bound that is a counterexample, and `P` holds at each `m` as soon as it holds at every
`b > m`, then `P` holds everywhere. -/
theorem forall_of_isChain_counterexample
    (h_chain : ∀ c ⊆ {b | ¬P b}, IsChain (· ≤ ·) c → c.Nonempty → ∃ m, ¬P m ∧ ∀ b ∈ c, b ≤ m)
    (h_step : ∀ m, (∀ b, m < b → P b) → P m) (b : α) : P b := by
  by_contra hPb
  obtain ⟨m, -, hPm, hmax⟩ := zorn_le_nonempty₀ {b | ¬P b}
    (fun c hc hch y hy ↦ h_chain c hc hch ⟨y, hy⟩) b hPb
  exact hPm <| h_step m fun d hmd ↦ by_contra fun hPd ↦ hmd.not_ge (hmax hPd hmd.le)

/-- Downward induction by Zorn's lemma above `a`. If every nonempty chain of counterexamples to
`P` strictly above `a` has an upper bound that is a counterexample strictly above `a`, and `P`
holds at each `m > a` as soon as it holds at every `b > m`, then `P` holds at every `b > a`. -/
theorem forall_gt_of_isChain_counterexample
    (h_chain : ∀ c ⊆ {b | a < b ∧ ¬P b}, IsChain (· ≤ ·) c → c.Nonempty →
      ∃ m ∈ {b | a < b ∧ ¬P b}, ∀ b ∈ c, b ≤ m)
    (h_step : ∀ m, a < m → (∀ b, m < b → P b) → P m) {b : α} (hb : a < b) : P b :=
  forall_of_isChain_counterexample (P := fun b ↦ a < b → P b)
    (fun c hc hch hne ↦ by
      obtain ⟨m, ⟨ham, hPm⟩, hm⟩ := h_chain c (fun x hx ↦ by simpa [not_imp] using hc hx) hch hne
      exact ⟨m, fun h ↦ hPm (h ham), hm⟩)
    (fun m h ham ↦ h_step m ham fun b hmb ↦ h b hmb (ham.trans hmb)) b hb

end TauCeti
