/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Topology.UniformSpace.Equicontinuity.Cauchy

/-!
# Pointwise limits of completely positive maps

A pointwise norm limit of completely positive maps between C⋆-algebras is completely positive,
because the positive cone of `M_n(B)` is closed. A sequence of completely positive contractions
that is pointwise Cauchy on a dense subset converges pointwise everywhere, to a completely positive
contraction.

## Main statements

* `CompletelyPositiveMap.exists_coe_eq_of_tendsto`: pointwise limits are completely positive.
* `CompletelyPositiveMap.exists_tendsto_of_cauchySeq`: convergence of a sequence of
  completely positive contractions from the Cauchy property on a dense subset.
-/

public section

open Filter Topology
open scoped CStarAlgebra

namespace CompletelyPositiveMap

open TauCeti

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- A pointwise limit of completely positive maps is completely positive. -/
theorem exists_coe_eq_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {ψ : ι → A →CP B}
    {f : A → B} (h : ∀ a, Tendsto (fun i => ψ i a) l (𝓝 (f a))) : ∃ φ : A →CP B, ⇑φ = f := by
  let g : A →ₗ[ℂ] B :=
    linearMapOfTendsto f (fun i => (ψ i).toLinearMap) (tendsto_pi_nhds.mpr h)
  refine ⟨ofIsNPositive g fun n => isNPositive_iff.mpr fun M hM => ?_, by simp [g]⟩
  refine CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr fun w => ?_
  refine ge_of_tendsto' (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    ((h (M i j)).const_mul (star (w i))).mul_const (w j)) fun k => ?_
  exact CStarMatrix.nonneg_iff_forall_sum_nonneg.mp ((ψ k).map_cstarMatrix_nonneg M hM) w

/-- A sequence of completely positive contractions that is pointwise Cauchy on a dense subset
converges pointwise to a completely positive contraction. -/
theorem exists_tendsto_of_cauchySeq {S : Set A} (hS : Dense S) {ψ : ℕ → A →CP B}
    (hψ : ∀ n a, ‖ψ n a‖ ≤ ‖a‖) (h : ∀ a ∈ S, CauchySeq fun n => ψ n a) :
    ∃ φ : A →CP B, (∀ a, ‖φ a‖ ≤ ‖a‖) ∧ ∀ a, Tendsto (fun n => ψ n a) atTop (𝓝 (φ a)) := by
  have hlip (n : ℕ) : LipschitzWith 1 (ψ n) := LipschitzWith.mk_one fun a b => by
    simpa only [dist_eq_norm, ← map_sub] using hψ n (a - b)
  have hcauchy (a : A) : CauchySeq fun n => ψ n a :=
    (LipschitzWith.uniformEquicontinuous _ 1 hlip).equicontinuous a
      |>.cauchy_map_of_mem_closure h (hS a)
  choose g hg using fun a => cauchySeq_tendsto_of_complete (hcauchy a)
  obtain ⟨φ, rfl⟩ := exists_coe_eq_of_tendsto hg
  exact ⟨φ, fun a => le_of_tendsto' (hg a).norm fun n => hψ n a, hg⟩

end CompletelyPositiveMap
