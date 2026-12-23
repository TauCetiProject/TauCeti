/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval

import TauCeti.Data.Int.Interval
import TauCeti.Order.Interval.Set.Pi

/-!
# Symmetric boxes in a pi type

A function `x` lies in the finite symmetric box `Finset.Icc (-a) a` of a product of linearly
ordered additive groups exactly when `|x i| ≤ a i` for every `i`
(`Finset.mem_Icc_neg_iff_forall_abs_le`, the finite form of `Set.mem_Icc_neg_iff_forall_abs_le`).
The symmetric boxes with half-widths `a` and `b` meet in the symmetric box with half-widths `a ⊓ b`
(`Finset.Icc_neg_inter_Icc_neg`).

For dimensions `N : ι → ℕ`, the box of integer vectors `n : ι → ℤ` with `|nᵢ| ≤ Nᵢ` for every `i`
has `∏ i, (2 Nᵢ + 1)` elements (`Pi.card_Icc_neg_natCast`). This is the number of coefficient
vectors of a symmetric generalized arithmetic progression.
-/

public section

open Finset

namespace Finset

variable {ι : Type*} {π : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, AddCommGroup (π i)]
  [∀ i, LinearOrder (π i)] [∀ i, IsOrderedAddMonoid (π i)] [∀ i, LocallyFiniteOrder (π i)]
  {a b x : ∀ i, π i}

/-- A function lies in the finite symmetric box `Icc (-a) a` exactly when each coordinate
satisfies `|x i| ≤ a i`. -/
theorem mem_Icc_neg_iff_forall_abs_le : x ∈ Icc (-a) a ↔ ∀ i, |x i| ≤ a i := by
  rw [← mem_coe, coe_Icc, Set.mem_Icc_neg_iff_forall_abs_le]

/-- The intersection of the symmetric boxes `Icc (-a) a` and `Icc (-b) b` is the symmetric box
`Icc (-(a ⊓ b)) (a ⊓ b)`. -/
theorem Icc_neg_inter_Icc_neg : Icc (-a) a ∩ Icc (-b) b = Icc (-(a ⊓ b)) (a ⊓ b) := by
  ext x
  simp only [mem_inter, mem_Icc_neg_iff_forall_abs_le, Pi.inf_apply, le_inf_iff, forall_and]

end Finset

namespace Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The box of integer vectors `n` with `|nᵢ| ≤ Nᵢ` for every `i` has `∏ i, (2 Nᵢ + 1)`
elements. -/
theorem card_Icc_neg_natCast (N : ι → ℕ) :
    #(Icc (fun i ↦ -(N i : ℤ)) fun i ↦ (N i : ℤ)) = ∏ i, (2 * N i + 1) := by
  rw [Pi.card_Icc]
  exact prod_congr rfl fun i _ ↦ Int.card_Icc_neg_natCast_natCast (N i)

end Pi
