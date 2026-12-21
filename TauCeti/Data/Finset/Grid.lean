/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort
import TauCeti.Data.Finset.Sort

/-!
# Finite grids adapted to a finset

In a linear order, any two points `a ≤ b` are joined by a finite strictly increasing sequence
`a = τ 0 < ⋯ < τ n = b` such that no point of a given finset `D` lies strictly between two
consecutive terms. This is the grid on which a function that can only change at the points of `D`
is constant on each interval `(τ k, τ (k + 1)]`.
-/

public section

namespace Finset

/-- For `a ≤ b` and a finset `D` of a linear order, there is a strictly increasing finite sequence
from `a` to `b` with no point of `D` strictly between two consecutive terms. -/
theorem exists_strictMonoOn_Iic_forall_notMem_Ioo {α : Type*} [LinearOrder α] (D : Finset α)
    {a b : α} (hab : a ≤ b) :
    ∃ (n : ℕ) (τ : ℕ → α), StrictMonoOn τ (Set.Iic n) ∧ τ 0 = a ∧ τ n = b ∧
      ∀ k < n, ∀ x ∈ D, x ∉ Set.Ioo (τ k) (τ (k + 1)) := by
  -- List the points of `D` in `[a, b]`, together with `a` and `b`.
  let d := (insert a (insert b D)).filter (· ∈ Set.Icc a b)
  have ha : a ∈ d := by simp [d, hab]
  have hb : b ∈ d := by simp [d, hab]
  have hd {x : α} (hx : x ∈ d) : x ∈ Set.Icc a b := (mem_filter.1 hx).2
  obtain ⟨τ, -, hτ, hτd, himage, h0, hlast⟩ := d.exists_strictMonoOn_Iic_surj ⟨a, ha⟩
  have hτ0 : τ 0 = a := h0.trans ((min'_le _ _ ha).antisymm (hd (min'_mem _ _)).1)
  have hτn : τ (d.card - 1) = b :=
    hlast.trans ((hd (max'_mem _ _)).2.antisymm (le_max' _ _ hb))
  refine ⟨d.card - 1, τ, hτ, hτ0, hτn, fun k hk x hx hxk ↦ ?_⟩
  have hxd : x ∈ d := mem_filter.2 ⟨mem_insert_of_mem (mem_insert_of_mem hx),
    (hd (hτd k)).1.trans hxk.1.le, hxk.2.le.trans (hd (hτd (k + 1))).2⟩
  obtain ⟨j, hj, rfl⟩ : x ∈ τ '' Set.Iic (d.card - 1) := himage ▸ hxd
  have h₁ : k < j := (hτ.lt_iff_lt hk.le hj).1 hxk.1
  have h₂ : j < k + 1 := (hτ.lt_iff_lt hj hk).1 hxk.2
  omega

end Finset
