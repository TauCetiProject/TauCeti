/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Dimensions in a monotone family of subspaces

The members of a monotone family of subspaces indexed by a linear order are pairwise comparable, so
the finite-dimensional ones are ordered by their dimensions (`Monotone.le_of_finrank_le`). In
particular two finite-dimensional members of the same dimension are equal.

For an increasing sequence of finite-dimensional subspaces exhausting a space `V`, the dimensions
are eventually equal to `r` exactly when `V` is finite-dimensional of dimension `r`
(`Monotone.eventually_finrank_eq_iff`).
-/

public section

open Filter
open Module (finrank)

/-- In a monotone family of subspaces, a finite-dimensional member of dimension at most that of
another member is contained in it. -/
theorem Monotone.le_of_finrank_le {K V ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [LinearOrder ι] {W : ι → Submodule K V} (hW : Monotone W) {i j : ι}
    [FiniteDimensional K (W i)] (h : finrank K (W i) ≤ finrank K (W j)) : W i ≤ W j := by
  obtain hij | hji := le_total i j
  · exact hW hij
  · exact (Submodule.eq_of_le_of_finrank_le (hW hji) h).ge

/-- The dimensions of an increasing sequence of finite-dimensional subspaces exhausting `V` are
eventually equal to `r` exactly when `V` is finite-dimensional of dimension `r`. -/
theorem Monotone.eventually_finrank_eq_iff {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {W : ℕ → Submodule K V} (hW : Monotone W) (hWtop : ⨆ n, W n = ⊤)
    [∀ n, FiniteDimensional K (W n)] {r : ℕ} :
    (∀ᶠ n in atTop, finrank K (W n) = r) ↔ FiniteDimensional K V ∧ finrank K V = r := by
  constructor
  · intro h
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h
    have htop : W n₀ = ⊤ := by
      refine eq_top_iff.2 (hWtop ▸ iSup_le fun n ↦ (hW (le_max_right n₀ n)).trans ?_)
      exact hW.le_of_finrank_le ((hn₀ _ (le_max_left _ _)).trans (hn₀ _ le_rfl).symm).le
    have : FiniteDimensional K (⊤ : Submodule K V) := htop ▸ inferInstance
    exact ⟨Module.finite_def.2 (Module.Finite.iff_fg.1 this), by
      rw [← hn₀ _ le_rfl, htop, finrank_top]⟩
  · rintro ⟨_, rfl⟩
    obtain ⟨n₀, hn₀⟩ := Submodule.FG.stabilizes_of_iSup_eq Module.Finite.fg_top ⟨W, hW⟩ hWtop
    refine eventually_atTop.2 ⟨n₀, fun n hn ↦ ?_⟩
    rw [eq_top_iff.2 (hn₀.trans_le (hW hn)), finrank_top]
