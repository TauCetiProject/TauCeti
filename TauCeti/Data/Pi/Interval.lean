/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Filter.AtTopBot.Finset

import Mathlib.Algebra.Order.Pi
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Data.Int.Interval
import TauCeti.Order.Interval.Set.Pi

/-!
# Symmetric boxes in a pi type

A function `x` lies in the finite symmetric box `Finset.Icc (-a) a` of a product of linearly
ordered additive groups exactly when `|x i| ≤ a i` for every `i`
(`Finset.mem_Icc_neg_iff_forall_abs_le`, the finite form of `Set.mem_Icc_neg_iff_forall_abs_le`).

For dimensions `N : ι → ℕ`, the box of integer vectors `n : ι → ℤ` with `|nᵢ| ≤ Nᵢ` for every `i`
has `∏ i, (2 Nᵢ + 1)` elements (`Pi.card_Icc_neg_natCast`). This is the number of coefficient
vectors of a symmetric generalized arithmetic progression. The boxes `[-R, R]^ι` of integer vectors
increase to `ι → ℤ` as `R → ∞` (`Pi.tendsto_Icc_neg_natCast_atTop`).
-/

public section

open Filter Finset

namespace Finset

variable {ι : Type*} {π : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, AddCommGroup (π i)]
  [∀ i, LinearOrder (π i)] [∀ i, IsOrderedAddMonoid (π i)] [∀ i, LocallyFiniteOrder (π i)]
  {a x : ∀ i, π i}

/-- A function lies in the finite symmetric box `Icc (-a) a` exactly when each coordinate
satisfies `|x i| ≤ a i`. -/
theorem mem_Icc_neg_iff_forall_abs_le : x ∈ Icc (-a) a ↔ ∀ i, |x i| ≤ a i := by
  rw [← mem_coe, coe_Icc, Set.mem_Icc_neg_iff_forall_abs_le]

end Finset

namespace Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The box of integer vectors `n` with `|nᵢ| ≤ Nᵢ` for every `i` has `∏ i, (2 Nᵢ + 1)`
elements. -/
theorem card_Icc_neg_natCast (N : ι → ℕ) :
    #(Icc (fun i ↦ -(N i : ℤ)) fun i ↦ (N i : ℤ)) = ∏ i, (2 * N i + 1) := by
  rw [Pi.card_Icc]
  exact prod_congr rfl fun i _ ↦ Int.card_Icc_neg_natCast_natCast (N i)

/-- The boxes `[-R, R]^ι` of integer vectors increase to `ι → ℤ` as `R → ∞`. -/
theorem tendsto_Icc_neg_natCast_atTop :
    Tendsto (fun R : ℕ ↦ Icc (-(R : ι → ℤ)) R) atTop atTop := by
  refine tendsto_Icc_neg_atTop_atTop.comp (tendsto_atTop.2 fun b ↦ ?_)
  have h : ∀ᶠ R : ℕ in atTop, ∀ j, b j ≤ R :=
    eventually_all.2 fun j ↦ tendsto_natCast_atTop_atTop.eventually_ge_atTop (b j)
  exact h.mono fun R hR j ↦ by simpa using hR j

end Pi
