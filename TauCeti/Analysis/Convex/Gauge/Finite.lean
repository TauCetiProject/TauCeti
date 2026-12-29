/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Gauge
import Mathlib.Tactic.TypeStar

/-!
# Gauges of finite intersections of sublevel sets

For a finite family of positively homogeneous real-valued functions,
the gauge of their common sublevel set at one is the pointwise maximum of zero and
the values of those functions. This applies to finite intersections of normalized linear
half-spaces.

## Main results

* `TauCeti.gauge_setOf_forall_le_one_of_pos_smul` gives the formula, including for an empty family.
* `TauCeti.gauge_setOf_forall_le_one` is the simp rule for maps that commute with real scalar
  multiplication.
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- For a finite family of positively homogeneous real-valued functions, the gauge of their
common sublevel set at one is the pointwise maximum of zero and the values of those functions.
The `none` index accounts for zero, including when the family is empty. -/
theorem gauge_setOf_forall_le_one_of_pos_smul {ι : Type*} [Fintype ι] (L : ι → E → ℝ)
    (hL : ∀ i (r : ℝ), 0 < r → ∀ x, L i (r • x) = r * L i x) (x : E) :
    gauge {y | ∀ i, L i y ≤ 1} x =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Option ι => i.elim 0 (fun j => L j x)) := by
  set f : Option ι → ℝ := fun i => i.elim 0 (fun j => L j x)
  set m := Finset.univ.sup' Finset.univ_nonempty f
  have hm : 0 ≤ m := by
    simpa only [f, Option.elim_none] using Finset.le_sup' f (Finset.mem_univ none)
  have hmem (r : ℝ) (hr : 0 < r) : r⁻¹ • x ∈ {y | ∀ i, L i y ≤ 1} ↔ m ≤ r := by
    simp only [Set.mem_ofPred_eq, hL _ _ (inv_pos.mpr hr), inv_mul_le_one₀ hr, m,
      Finset.sup'_le_iff, Finset.mem_univ, true_implies, Option.forall, f,
      Option.elim_none, Option.elim_some, hr.le, true_and]
  have hradii : {r ∈ Ioi (0 : ℝ) | r⁻¹ • x ∈ {y | ∀ i, L i y ≤ 1}} = Ioi 0 ∩ Ici m := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_inter_iff, Set.mem_Ici]
    exact and_congr_right (hmem r)
  rw [gauge_def', hradii]
  obtain hm0 | hmpos := hm.eq_or_lt
  · rw [← hm0, inter_eq_left.2 Ioi_subset_Ici_self, csInf_Ioi]
  · rw [inter_eq_right.2 (Ici_subset_Ioi.2 hmpos), csInf_Ici]

/-- The finite-family gauge formula for maps that commute with real scalar multiplication. -/
@[simp]
theorem gauge_setOf_forall_le_one {ι F : Type*} [Fintype ι] [FunLike F E ℝ]
    [MulActionHomClass F ℝ E ℝ] (L : ι → F) (x : E) :
    gauge {y | ∀ i, L i y ≤ 1} x =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Option ι => i.elim 0 (fun j => L j x)) :=
  gauge_setOf_forall_le_one_of_pos_smul (fun i y => L i y)
    (fun i r _ y => by rw [map_smul, smul_eq_mul]) x

end TauCeti
