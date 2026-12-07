/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.Core
public import TauCeti.GameTheory.Cooperative.MarginalVector
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Marginal vectors as extreme core payoffs

Any marginal vector belonging to the core is an extreme point of the core. This needs no
convexity assumption on the game: all the prefix coalition constraints are tight at a marginal
vector, and together they determine that vector uniquely. In an open segment of core payoffs,
tightness forces both endpoints to satisfy the same prefix equalities.

This supplies the extremality argument in Shapley's description of the vertices of the core
of a convex game. Membership in the core alone suffices here, and even normalization of the
empty worth follows from that membership.

## References

* L. S. Shapley, *Notes on n-person games VII: cores of convex games*,
  RAND RM-4571-PR (1965), Theorem 2.
-/

public section

namespace TauCeti

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A marginal vector is an extreme point of the core exactly when it belongs to the core.
No convexity or normalization of the worth function is assumed. -/
@[simp]
theorem marginalVector_mem_extremePoints_core_iff (v : Finset ι → ℝ)
    (σ : ι ≃ Fin (Fintype.card ι)) :
    marginalVector v σ ∈ (core v).extremePoints ℝ ↔ marginalVector v σ ∈ core v := by
  constructor
  · exact fun h ↦ h.1
  · intro hm
    have hzero : v ∅ = 0 := by
      have h := sum_eq_of_mem_core hm
      rw [sum_marginalVector] at h
      linarith
    refine ⟨hm, ?_⟩
    rintro x hx y hy ⟨a, b, ha, hb, hab, heq⟩
    apply (eq_marginalVector_iff_sum_orderPrefix_eq v σ x).mpr
    intro k
    have hxk := le_sum_of_mem_core hx (orderPrefix σ k)
    have hyk := le_sum_of_mem_core hy (orderPrefix σ k)
    have hsum := congrArg (fun z : ι → ℝ ↦ ∑ i ∈ orderPrefix σ k, z i) heq
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
      ← mul_sum, sum_orderPrefix_marginalVector, hzero, sub_zero] at hsum
    rw [hzero, sub_zero]
    have habv := congrArg (fun c : ℝ ↦ c * v (orderPrefix σ k)) hab
    have hle : a * ((∑ i ∈ orderPrefix σ k, x i) - v (orderPrefix σ k)) ≤ 0 := by
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hyk)]
    exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right hle ha)) hxk

/-! Additive payoffs may be negative. Empty player sets are allowed as well. -/

example (a : ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι)) :
    marginalVector (fun S ↦ ∑ i ∈ S, a i) σ ∈
      (core (fun S ↦ ∑ i ∈ S, a i)).extremePoints ℝ := by
  simp

example : marginalVector (0 : Finset (Fin 0) → ℝ) (finCongr (Fintype.card_fin 0).symm) ∈
    (core 0).extremePoints ℝ := by
  rw [marginalVector_mem_extremePoints_core_iff, marginalVector_zero]
  exact mem_core.mpr ⟨by simp, fun S ↦ by simp only [Pi.zero_apply, sum_const_zero, le_refl]⟩

/-! In the nonconvex glove game, putting the unique left glove last gives an extreme
core payoff. Thus the theorem does not rely on convexity of the game. -/

example :
    let v : Finset (Fin 3) → ℝ :=
      fun S ↦ if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0
    marginalVector v ((Equiv.swap 0 2).trans (finCongr (Fintype.card_fin 3).symm)) ∈
      (core v).extremePoints ℝ := by
  dsimp only
  rw [marginalVector_mem_extremePoints_core_iff]
  have hm : marginalVector
      (fun S : Finset (Fin 3) ↦ if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then (1 : ℝ) else 0)
      ((Equiv.swap 0 2).trans (finCongr (Fintype.card_fin 3).symm)) = Pi.single 0 1 := by
    ext i
    fin_cases i <;>
      norm_num [marginalVector_apply, mem_predecessors, Pi.single_apply,
        Equiv.swap_apply_def]
  rw [hm]
  refine mem_core.mpr ⟨by norm_num [Fin.sum_univ_succ, Pi.single_apply], fun S ↦ ?_⟩
  by_cases h : 0 ∈ S
  · simp [Pi.single_apply, h]
    split_ifs <;> norm_num
  · simp [Pi.single_apply, h]

end TauCeti
