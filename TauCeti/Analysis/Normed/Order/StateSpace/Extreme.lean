/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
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
    -- Evaluate the convex combination using the pointwise operations on the weak dual.
    change g e * ((g e)⁻¹ * g y) + k e * ((k e)⁻¹ * k y) = φ y
    rw [← mul_assoc, mul_inv_cancel₀ hge.ne', one_mul,
      ← mul_assoc, mul_inv_cancel₀ hk₀.ne', one_mul]
    simp only [k, sub_apply, toStrongDual_apply]
    ring
  have hsφ := ((mem_extremePoints.1 hφ).2 s hs t ht hseg).1
  have hx : (g e)⁻¹ * g x = φ x := DFunLike.congr_fun hsφ x
  simpa only [← mul_assoc, mul_inv_cancel₀ hge.ne', one_mul] using
    congrArg (g e * ·) hx

/-- Evaluation at any vector attains its maximum over the state space at an extreme state. -/
theorem exists_mem_extremePoints_stateSpace_isMaxOn (he : IsOrderUnitNorm e) (x : E) :
    ∃ φ ∈ extremePoints ℝ (OrderUnit.stateSpace e),
      IsMaxOn (fun ψ : WeakDual ℝ E => ψ x) (OrderUnit.stateSpace e) φ := by
  let L : WeakDual ℝ E →L[ℝ] ℝ :=
    { toFun := fun ψ => ψ x
      map_add' := fun _ _ => add_apply _ _ _
      map_smul' := fun _ _ => smul_apply _ _ _
      cont := WeakDual.continuous_eval continuous_id x }
  let F := L.toExposed (OrderUnit.stateSpace e)
  have hext : IsExposed ℝ (OrderUnit.stateSpace e) F :=
    ContinuousLinearMap.toExposed.isExposed (l := L)
  have hF : IsCompact F := hext.isCompact he.isCompact_stateSpace
  obtain ⟨ψ, hψ, _, _, hmax, _⟩ := he.exists_isMaxOn_isMinOn_apply x
  have hψF : ψ ∈ F := ⟨hψ, fun _ hy => hmax hy⟩
  obtain ⟨φ, hφ⟩ := hF.extremePoints_nonempty ⟨ψ, hψF⟩
  exact ⟨φ, hext.isExtreme.extremePoints_subset_extremePoints hφ, fun _ hy => hφ.1.2 _ hy⟩

/-- The norm of a nonnegative vector is attained by an extreme state. -/
theorem exists_mem_extremePoints_stateSpace_apply_eq_norm (he : IsOrderUnitNorm e)
    {x : E} (hx : 0 ≤ x) :
    ∃ φ ∈ extremePoints ℝ (OrderUnit.stateSpace e), φ x = ‖x‖ := by
  obtain ⟨φ, hφ, hmax⟩ := he.exists_mem_extremePoints_stateSpace_isMaxOn x
  refine ⟨φ, hφ, le_antisymm (he.apply_le_of_mem_stateSpace hφ.1 x) ?_⟩
  have hpos := OrderUnit.map_nonneg_of_mem_stateSpace hφ.1 hx
  refine (he.norm_le_iff_forall_mem_stateSpace hpos).2 fun ψ hψ => ?_
  rw [abs_of_nonneg (OrderUnit.map_nonneg_of_mem_stateSpace hψ hx)]
  exact hmax hψ

end TauCeti.IsOrderUnitNorm
