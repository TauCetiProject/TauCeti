/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.OrderIsoNat

/-!
# Limits at infinity along monotone sequences

If `atTop` is countably generated on a preorder `ι`, a function on `ι` has a limit at infinity as
soon as it has this limit along every monotone sequence tending to infinity
(`TauCeti.tendsto_atTop_of_forall_monotone_seq`). Mathlib's `Filter.tendsto_of_seq_tendsto` asks
for all sequences tending to infinity. Restricting to monotone sequences lets a statement about
filtrations indexed by `ℕ` be transferred to a filtration indexed by `ι`, since only monotone
sampling times produce a filtration.
-/

public section

open Filter

namespace TauCeti

/-- Every sequence tending to infinity in a preorder has a monotone subsequence. -/
theorem exists_strictMono_monotone_comp_of_tendsto_atTop {ι : Type*} [Preorder ι] {u : ℕ → ι}
    (hu : Tendsto u atTop atTop) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Monotone (u ∘ φ) := by
  obtain ⟨φ, hφ | hφ⟩ := exists_increasing_or_nonincreasing_subseq (· ≤ ·) u
  · refine ⟨φ, φ.strictMono, fun m n hmn ↦ ?_⟩
    obtain rfl | hlt := hmn.eq_or_lt
    · exact le_rfl
    · exact hφ m n hlt
  · -- otherwise no later term of the subsequence would exceed its first term
    obtain ⟨n, hn, hle⟩ := ((eventually_gt_atTop 0).and
      ((hu.comp φ.strictMono.tendsto_atTop).eventually_ge_atTop (u (φ 0)))).exists
    exact absurd hle (hφ 0 n hn)

/-- If `atTop` is countably generated on `ι`, a function tends to `l` at infinity as soon as it
tends to `l` along every monotone sequence tending to infinity. -/
theorem tendsto_atTop_of_forall_monotone_seq {ι α : Type*} [Preorder ι]
    [(atTop : Filter ι).IsCountablyGenerated] {f : ι → α} {l : Filter α}
    (h : ∀ u : ℕ → ι, Monotone u → Tendsto u atTop atTop → Tendsto (f ∘ u) atTop l) :
    Tendsto f atTop l := by
  refine tendsto_of_subseq_tendsto fun u hu ↦ ?_
  obtain ⟨φ, hφ, hmono⟩ := exists_strictMono_monotone_comp_of_tendsto_atTop hu
  exact ⟨φ, h _ hmono (hu.comp hφ.tendsto_atTop)⟩

end TauCeti
