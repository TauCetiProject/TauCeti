/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.Process.SkorokhodSpace.Tight
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.Process.SkorokhodSpace.Map.Tight

/-!
# Checks: tightness through test functions

These examples check `TauCeti.Cadlag.isTightMeasureSet_iff_map`.

* Under compact containment, a set of laws is tight as soon as its images are tight under the
  elements of a set of bounded continuous functions that is dense for uniform convergence on compact
  sets, as in Ethier and Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Theorem 9.1, p. 142.
* It is not enough that the test functions separate points. The coordinates of the paths
  `(1_{[1, ∞)}, 1_{[1 + 1 / (n + 1), ∞)})` in `ℝ × ℝ` have tight laws, and all their values lie in
  `[0, 1] × [0, 1]`, but the laws of the paths are not tight.

That compact containment cannot be omitted is checked on the constant real paths `n` in
`TauCeti.Examples.Probability.Process.SkorokhodSpace.Map.Law`.
-/

open Filter MeasureTheory Set TauCeti TauCeti.Cadlag
open TauCeti.Examples.SkorokhodFiniteDimensional TauCeti.Examples.SkorokhodTight
open scoped BoundedContinuousFunction ENNReal NNReal Topology

public noncomputable section

namespace TauCeti.Examples.SkorokhodMap

-- Under compact containment, tightness is tightness of the images under a dense set of bounded
-- continuous functions.
example {E : Type*} [PseudoEMetricSpace E] {S : Set (ProbabilityMeasure (Cadlag E))}
    (hcc : ∀ T : ℝ≥0, ∀ η : ℝ≥0∞, 0 < η → ∃ K : Set E, IsCompact K ∧
      ∀ P ∈ S, (P : Measure (Cadlag E)) {x | ∃ t ≤ T, x t ∉ K} ≤ η)
    {H : Set (E →ᵇ ℝ)}
    (hH : ∀ (f : E →ᵇ ℝ) (K : Set E), IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ h ∈ H, ∀ x ∈ K, |f x - h x| < ε) :
    IsTightMeasureSet (ProbabilityMeasure.toMeasure '' S) ↔
      ∀ h ∈ H, IsTightMeasureSet
        ((fun P : ProbabilityMeasure (Cadlag E) ↦ (P : Measure (Cadlag E)).map (Cadlag.map h)) ''
          S) := by
  have h := isTightMeasureSet_iff_map (S := ProbabilityMeasure.toMeasure '' S) (H := (⇑) '' H)
    (forall_mem_image.2 fun h _ ↦ h.continuous)
    (fun f ↦ mem_closureOnCompacts_iff.2 fun K hK ε hε ↦ by
      simpa only [exists_mem_image, Real.dist_eq] using hH f K hK ε hε)
  simpa only [forall_mem_image, image_image] using
    h.trans (and_iff_right (by simpa only [forall_mem_image] using hcc))

/-- The path `(1_{[1, ∞)}, 1_{[1 + 1 / (n + 1), ∞)})` in `ℝ × ℝ`. -/
def twoSteps (n : ℕ) : Cadlag (ℝ × ℝ) :=
  ⟨fun t ↦ (unitStep 1 t, unitStep (1 + 1 / ((n : ℝ≥0) + 1)) t),
    (unitStep 1).isCadlag.continuous_comp₂ (unitStep _).isCadlag continuous_id⟩

/-- The values of the path `(1_{[1, ∞)}, 1_{[1 + 1 / (n + 1), ∞)})`. -/
theorem twoSteps_apply (n : ℕ) (t : ℝ≥0) :
    twoSteps n t = (unitStep 1 t, unitStep (1 + 1 / ((n : ℝ≥0) + 1)) t) := by rfl

-- The laws of the first coordinates are tight.
example : IsTightMeasureSet
    (range fun n ↦ (Measure.dirac (twoSteps n)).map (Cadlag.map Prod.fst)) := by
  have h (n : ℕ) : Cadlag.map Prod.fst (twoSteps n) = unitStep 1 :=
    Cadlag.ext fun t ↦ by rw [map_apply _ continuous_fst, twoSteps_apply]
  simp only [Measure.map_dirac' (continuous_fst (X := ℝ) (Y := ℝ)).cadlagMap.measurable, h]
  exact tendsto_const_nhds.isTightMeasureSet_range_dirac

-- The laws of the second coordinates are tight.
example : IsTightMeasureSet
    (range fun n ↦ (Measure.dirac (twoSteps n)).map (Cadlag.map Prod.snd)) := by
  have h (n : ℕ) : Cadlag.map Prod.snd (twoSteps n) = unitStep (1 + 1 / ((n : ℝ≥0) + 1)) :=
    Cadlag.ext fun t ↦ by rw [map_apply _ continuous_snd, twoSteps_apply]
  simp only [Measure.map_dirac' (continuous_snd (X := ℝ) (Y := ℝ)).cadlagMap.measurable, h]
  exact (tendsto_unitStep one_pos).isTightMeasureSet_range_dirac

-- The paths satisfy compact containment.
example (n : ℕ) (t : ℝ≥0) : twoSteps n t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  simp only [twoSteps_apply, unitStep_apply, mem_prod]
  constructor <;> split_ifs <;> simp

-- But their laws are not tight: the difference of the two coordinates is a spike.
example : ¬IsTightMeasureSet (range fun n ↦ Measure.dirac (twoSteps n)) := fun h ↦ by
  have hsub : Continuous fun p : ℝ × ℝ ↦ p.1 - p.2 := by fun_prop
  have hspike (n : ℕ) : Cadlag.map (fun p : ℝ × ℝ ↦ p.1 - p.2) (twoSteps n) = spike n := by
    ext t
    rw [map_apply _ hsub, twoSteps_apply, spike_apply]
    rcases lt_or_ge t (1 + 1 / ((n : ℝ≥0) + 1)) with ht | ht
    · simp only [unitStep_apply, ite_eq_right ht.not_ge, ite_eq_left ht, sub_zero]
    · simp only [unitStep_apply, ite_eq_left (le_self_add.trans ht), ite_eq_left ht,
        ite_eq_right ht.not_gt, sub_self]
  refine not_isTightMeasureSet_range_dirac_spike ?_
  simpa only [← range_comp, Function.comp_def, Measure.map_dirac' hsub.cadlagMap.measurable,
    hspike] using h.map hsub.cadlagMap

end TauCeti.Examples.SkorokhodMap
