/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.EigenExpansion
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.Lp.StrongOperatorConvergence

/-!
# Integrated convergence of eigenfunction expansions

A cofinal sequence of eigenfunction sums converges in the integrated squared norm for any
square-integrable function with values in the energy space.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace IsCoercive

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H} {ι : Type*} {e : HilbertBasis ι ℝ H}
  {z : ι → V} {κ : ι → ℝ}

/-- The squared norm of the error of the finite eigenfunction sums of a square-integrable
energy-space-valued function has integral tending to zero. -/
theorem tendsto_integral_norm_sq_sum_inner_smul_sub (hB : IsCoercive B)
    (hsymm : ∀ v w, B v w = B w v) (hJ : Function.Injective J)
    (hval : ∀ i, J (z i) = e i)
    (heig : ∀ i v, B (z i) v = κ i * ⟪J (z i), J v⟫_ℝ)
    {α : Type*} [MeasurableSpace α] {ν : Measure α} {u : α → V} (hu : MemLp u 2 ν)
    {K : ℕ → Finset ι} (hK : Tendsto K atTop atTop) :
    Tendsto (fun n ↦ ∫ t, ‖(∑ i ∈ K n, ⟪e i, J (u t)⟫_ℝ • z i) - u t‖ ^ 2 ∂ν)
      atTop (𝓝 0) := by
  let T (n : ℕ) := (∑ i ∈ K n, InnerProductSpace.rankOne ℝ (z i) (e i)) ∘L J
  have hT (n : ℕ) (v : V) : T n v = ∑ i ∈ K n, ⟪e i, J v⟫_ℝ • z i := by
    simp only [T, ContinuousLinearMap.comp_apply, sum_apply, InnerProductSpace.rankOne_apply]
  have hlim (v : V) : Tendsto (fun n ↦ T n v) atTop (𝓝 (v)) := by
    have hcomp : (fun n ↦ T n v) =
        (fun S : Finset ι ↦ ∑ i ∈ S, ⟪e i, J v⟫_ℝ • z i) ∘ K :=
      funext fun n ↦ hT n v
    rw [hcomp]
    exact (hB.hasSum_inner_smul hsymm hJ hval heig v).comp hK
  simpa only [ContinuousLinearMap.id_apply, hT, norm_sub_rev] using
    hu.tendsto_integral_norm_sub_sq_of_tendsto_pointwise
      (T₀ := ContinuousLinearMap.id ℝ V) hlim

end IsCoercive
