/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Topology.Algebra.Module.LocallyConvex
public import TauCeti.Analysis.Normed.Order.StateSpace
import TauCeti.Analysis.Normed.Order.PositiveLinearMap
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Extreme states of order-unit spaces

Positive functionals dominated by an extreme state are multiples of that state.
Every nonnegative vector attains its norm at an extreme state. These are the extreme-state
steps of Theorem 2.14.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Theorem 2.14.
* P. van den Bosch, the corresponding Apache-2.0 Lean formalization.
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Lattice/Kakutani.lean>
-/

public section

open Set WeakDual

namespace TauCeti.IsOrderUnitNorm

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
  [IsOrderedAddMonoid E] {e : E}

/-- Every positive functional dominated by an extreme state is a multiple of that state. -/
theorem apply_eq_mul_of_mem_extremePoints_stateSpace (he : IsOrderUnitNorm e)
    {φ : WeakDual ℝ E} (hφ : φ ∈ extremePoints ℝ (OrderUnit.stateSpace e))
    {g : StrongDual ℝ E} (hg : Monotone g) (hgf : ∀ x, 0 ≤ x → g x ≤ φ x) (x : E) :
    g x = g e * φ x := by
  let k := toStrongDual φ - g
  have hk : Monotone k := (monotone_iff_map_nonneg k).2 fun y hy ↦ by
    simpa only [k, sub_apply, toStrongDual_apply, sub_nonneg] using hgf y hy
  have hφe : φ e = 1 := OrderUnit.apply_eq_one_of_mem_stateSpace hφ.1
  have hke : k e = 1 - g e := by
    simp only [k, sub_apply, toStrongDual_apply, hφe]
  have hge₀ : 0 ≤ g e := by simpa using hg he.nonneg
  have hke₀ : 0 ≤ k e := by simpa using hk he.nonneg
  rcases hge₀.eq_or_lt with hge | hge
  · rw [← hge, zero_mul]
    exact PositiveLinearMap.apply_eq_zero_of_apply_eq_zero g hg he.le_norm_smul hge.symm x
  rcases hke₀.eq_or_lt with hk₀ | hk₀
  · have hx := PositiveLinearMap.apply_eq_zero_of_apply_eq_zero k hk he.le_norm_smul hk₀.symm x
    have hg₁ : g e = 1 := by linarith
    simp only [k, sub_apply, toStrongDual_apply, sub_eq_zero] at hx
    simpa only [hg₁, one_mul] using hx.symm
  let s := StrongDual.toWeakDual ((g e)⁻¹ • g)
  let t := StrongDual.toWeakDual ((k e)⁻¹ • k)
  have hs : s ∈ OrderUnit.stateSpace e := OrderUnit.toWeakDual_inv_smul_mem_stateSpace hg hge
  have ht : t ∈ OrderUnit.stateSpace e := OrderUnit.toWeakDual_inv_smul_mem_stateSpace hk hk₀
  have hseg : φ ∈ openSegment ℝ s t := by
    refine ⟨g e, k e, hge, hk₀, by linarith, DFunLike.ext _ _ fun y ↦ ?_⟩
    change g e * ((g e)⁻¹ * g y) + k e * ((k e)⁻¹ * k y) = φ y
    rw [← mul_assoc, mul_inv_cancel₀ hge.ne', one_mul,
      ← mul_assoc, mul_inv_cancel₀ hk₀.ne', one_mul]
    simp only [k, sub_apply, toStrongDual_apply]
    ring
  have hsφ := ((mem_extremePoints.1 hφ).2 s hs t ht hseg).1
  have hx : (g e)⁻¹ * g x = φ x := DFunLike.congr_fun hsφ x
  simpa only [← mul_assoc, mul_inv_cancel₀ hge.ne', one_mul] using
    congrArg (g e * ·) hx

/-- The norm of a nonnegative vector is attained by an extreme state. -/
theorem exists_mem_extremePoints_stateSpace_apply_eq_norm (he : IsOrderUnitNorm e)
    {x : E} (hx : 0 ≤ x) :
    ∃ φ ∈ extremePoints ℝ (OrderUnit.stateSpace e), φ x = ‖x‖ := by
  obtain ⟨ψ, hψ, _, _, hmax, _⟩ := he.exists_isMaxOn_isMinOn_apply x
  have hn : ψ x = ‖x‖ := by
    refine le_antisymm ((le_abs_self _).trans (he.abs_apply_le_of_mem_stateSpace hψ x)) ?_
    have hpos := OrderUnit.map_nonneg_of_mem_stateSpace hψ hx
    refine (he.norm_le_iff_forall_mem_stateSpace hpos).2 fun φ hφ ↦ ?_
    rw [abs_of_nonneg (OrderUnit.map_nonneg_of_mem_stateSpace hφ hx)]
    exact hmax hφ
  let F : Set (WeakDual ℝ E) := {φ ∈ OrderUnit.stateSpace e | φ x = ‖x‖}
  have hF : IsCompact F := he.isCompact_stateSpace.inter_right
    (isClosed_eq (WeakDual.continuous_eval continuous_id x) continuous_const)
  let : LocallyConvexSpace ℝ (WeakDual ℝ E) :=
    inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ E)))
  have hext : IsExtreme ℝ (OrderUnit.stateSpace e) F := by
    refine ⟨fun _ h ↦ h.1, ?_⟩
    rintro a ha b hb c hc ⟨u, v, hu, hv, huv, hcomb⟩
    have hc' : c x = ‖x‖ := hc.2
    have hab₁ : a x ≤ ‖x‖ := (le_abs_self _).trans (he.abs_apply_le_of_mem_stateSpace ha x)
    have hab₂ : b x ≤ ‖x‖ := (le_abs_self _).trans (he.abs_apply_le_of_mem_stateSpace hb x)
    have hval : u * a x + v * b x = ‖x‖ := by
      simpa only [add_apply, smul_apply, smul_eq_mul, hc'] using DFunLike.congr_fun hcomb x
    refine ⟨ha, le_antisymm hab₁ (le_of_not_gt fun hlt ↦ ?_)⟩
    have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt hu)
      (mul_le_mul_of_nonneg_left hab₂ hv.le)
    rw [hval, ← add_mul, huv, one_mul] at h
    exact (lt_irrefl _) h
  obtain ⟨φ, hφ⟩ := hF.extremePoints_nonempty ⟨ψ, hψ, hn⟩
  exact ⟨φ, hext.extremePoints_subset_extremePoints hφ, hφ.1.2⟩

end TauCeti.IsOrderUnitNorm
