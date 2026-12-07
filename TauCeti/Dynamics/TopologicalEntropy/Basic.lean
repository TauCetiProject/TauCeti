/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy

/-!
# Basic facts on topological entropy

The topological entropy `coverEntropy T F` of a map `T` on a nonempty set `F` is either `⊤` or a
nonnegative real number (`TauCeti.coverEntropy_eq_top_or_exists_eq_coe`). This is the case split
that reduces a bound on the topological entropy to a bound by a real number.

If the minimal dynamical covers of `F` have cardinality bounded independently of the horizon, the
cover entropy at that entourage is at most `0`
(`TauCeti.coverEntropyEntourage_nonpos_of_coverMincard_le`); if this holds at every entourage and
`F` is nonempty, the topological entropy is `0`
(`TauCeti.coverEntropy_eq_zero_of_forall_exists_coverMincard_le`). In particular a single point has
topological entropy `0`, in both the `limsup` and the `liminf` versions
(`TauCeti.coverEntropy_singleton`, `TauCeti.coverEntropyInf_singleton`), whether or not it is a
fixed point.
-/

public section

open Dynamics Set Filter ExpGrowth
open scoped Uniformity ENNReal

namespace TauCeti

variable {X : Type*} {T : X → X} {F : Set X}

/-- If the minimal dynamical covers of `F` at an entourage `U` have bounded cardinality, the cover
entropy of `T` at `U` on `F` is at most `0`. -/
theorem coverEntropyEntourage_nonpos_of_coverMincard_le {U : SetRel X X} {b : ℕ}
    (hb : ∀ n, coverMincard T F U n ≤ b) : coverEntropyEntourage T F U ≤ 0 :=
  calc coverEntropyEntourage T F U ≤ expGrowthSup fun _ ↦ (1 : ℝ≥0∞) :=
        expGrowthSup_le_of_eventually_le (b := b) (ENNReal.natCast_ne_top b)
          (Eventually.of_forall fun n ↦ by simpa using ENat.toENNReal_le.2 (hb n))
    _ = 0 := expGrowthSup_const one_ne_zero ENNReal.one_ne_top

/-- A single point is covered by one dynamical ball at every reflexive entourage. -/
theorem coverMincard_singleton_le_one (U : SetRel X X) [U.IsRefl] (x : X) (n : ℕ) :
    coverMincard T {x} U n ≤ 1 := by
  have hcover : IsDynCoverOf T {x} U n (({x} : Finset X) : Set X) := fun y hy ↦ by
    rw [mem_singleton_iff.1 hy]
    exact ⟨x, Finset.mem_coe.2 (Finset.mem_singleton_self x), (dynEntourage T U n).rfl⟩
  simpa using hcover.coverMincard_le_card

variable [UniformSpace X]

/-- The topological entropy of a map on a nonempty set is `⊤` or a nonnegative real number. -/
theorem coverEntropy_eq_top_or_exists_eq_coe (T : X → X) {F : Set X} (hF : F.Nonempty) :
    coverEntropy T F = ⊤ ∨ ∃ t : ℝ, 0 ≤ t ∧ coverEntropy T F = t := by
  rcases eq_or_ne (coverEntropy T F) ⊤ with htop | htop
  · exact .inl htop
  have h0 := coverEntropy_nonneg T hF
  exact .inr ⟨_, EReal.toReal_nonneg h0,
    (EReal.coe_toReal htop (h0.trans_lt' EReal.bot_lt_zero).ne').symm⟩

/-- If at every entourage the minimal dynamical covers of a nonempty set `F` have bounded
cardinality, the topological entropy of `T` on `F` is `0`. -/
theorem coverEntropy_eq_zero_of_forall_exists_coverMincard_le
    (h : ∀ U ∈ 𝓤 X, ∃ b : ℕ, ∀ n, coverMincard T F U n ≤ b) (hne : F.Nonempty) :
    coverEntropy T F = 0 :=
  (iSup₂_le fun U hU ↦ (h U hU).elim fun _ hb ↦
    coverEntropyEntourage_nonpos_of_coverMincard_le hb).antisymm (coverEntropy_nonneg T hne)

/-- **A single point has topological entropy `0`.** -/
@[simp]
theorem coverEntropy_singleton (T : X → X) (x : X) : coverEntropy T {x} = 0 :=
  coverEntropy_eq_zero_of_forall_exists_coverMincard_le
    (fun U hU ↦ have := isRefl_of_mem_uniformity hU
      ⟨1, fun n ↦ by exact_mod_cast coverMincard_singleton_le_one U x n⟩)
    (singleton_nonempty x)

/-- **A single point has lower topological entropy `0`.** -/
@[simp]
theorem coverEntropyInf_singleton (T : X → X) (x : X) : coverEntropyInf T {x} = 0 :=
  ((coverEntropyInf_le_coverEntropy T {x}).trans (coverEntropy_singleton T x).le).antisymm
    (coverEntropyInf_nonneg T (singleton_nonempty x))

end TauCeti
