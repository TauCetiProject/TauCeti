/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import TauCeti.Probability.Percolation.LastPassage.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.Probability.Distributions.Gaussian.ContinuousMap
import TauCeti.Probability.Percolation.LastPassage.Continuity

/-!
# Moments of Gaussian last passage

Restricting each line to the passage interval gives a Gaussian vector in a space of
continuous functions. Its supremum norm has all finite moments, so the stability estimate
against the zero ensemble controls the moments of the optimized passage value.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.LastPassage

/-- Last passage through finitely many continuous Gaussian processes belongs to every
finite Lᵖ space. The lines need neither independence nor joint Gaussianity. -/
theorem memLp_value_of_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Ω → Fin (n + 1) → C(ℝ, ℝ)}
    (hX : ∀ i, IsGaussianProcess (fun t ω ↦ X ω i t) P)
    (x y : ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ value (fun i ↦ X ω i) x y) p P := by
  rcases le_or_gt x y with hxy | hyx
  · let Y (i : Fin (n + 1)) (ω : Ω) : C(Icc x y, ℝ) := (X ω i).restrict (Icc x y)
    have hY (i) : MemLp (fun ω ↦ ‖Y i ω‖) p P := by
      have hg : IsGaussianProcess (fun t ω ↦ Y i ω t) P := (hX i).restrict _
      exact (hg.hasGaussianLaw_continuousMap.memLp hp).norm
    have hm : AEMeasurable X P := aemeasurable_pi_iff.mpr fun i ↦
      ContinuousMap.aemeasurable_iff_eval.mpr fun t ↦ ((hX i).hasGaussianLaw_eval t).aemeasurable
    have hc : Continuous fun f : Fin (n + 1) → C(ℝ, ℝ) ↦ value (fun i ↦ f i) x y :=
      continuous_value (A := Fin (n + 1) → C(ℝ, ℝ)) (f := fun f i ↦ f i)
        (fun i ↦ Continuous.continuousOn (by fun_prop))
        continuous_const continuous_const
    refine ((memLp_finsetSum Finset.univ fun i _ ↦ hY i).const_mul (2 : ℝ)).mono'
      (hc.measurable.comp_aemeasurable hm).aestronglyMeasurable ?_
    filter_upwards with ω
    have hz : value (n := n) (fun _ _ ↦ 0) x y = 0 :=
      value_eq_of_forall_pathWeight_eq hxy fun _ _ ↦ by simp [pathWeight_def]
    rw [Real.norm_eq_abs]
    simpa only [hz, sub_zero] using
      (abs_value_sub_value_le (f := fun i ↦ X ω i) (g := fun _ _ ↦ 0)
        (c := fun i ↦ ‖Y i ω‖) hxy fun i t ht ↦ by
          rw [sub_zero, ← Real.norm_eq_abs]
          exact (Y i ω).norm_coe_le_norm ⟨t, ht⟩)
  · simp only [value_of_lt _ hyx]
    exact MemLp.zero

end TauCeti.LastPassage
