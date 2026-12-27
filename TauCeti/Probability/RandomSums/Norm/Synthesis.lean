/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
public import TauCeti.Probability.RandomSums.Norm.Symmetric
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.LpSeminorm.Const
import TauCeti.Probability.RandomSums.FiniteSpace

/-!
# Randomizing the coordinate generators of a coefficient space

The coordinate functions `z ↦ z i • x i` in `Lᵖ` of a symmetric product law form a tuple whose
random norm under unimodular coefficients equals, at every positive moment, the original tuple's
`p`-moment: rotating the coordinates by unit scalars preserves the inner norm. This identity
allows coefficient estimates at a larger random moment to retain the original moment after
passage to a Bochner space.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure TauCeti
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι] {ν u : Measure 𝕜} [IsProbabilityMeasure ν]
  [IsProbabilityMeasure u] {p s : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Let `ν` be a field-symmetric law with finite `p`-moment and let `u` be a law of scalars of
norm one. The `u`-randomization of the coordinate generators `z ↦ z i • x i` in `Lᵖ` of the
product of copies of `ν` has constant norm: its random norm at any positive moment is the
`p`-moment of the `ν`-random sum of `x`. -/
theorem lawNorm_synthesisLp_single (hν : SymmetricLaw 𝕜 id ν) (hm : MemLp id p ν)
    (hu : ∀ᵐ c ∂u, ‖c‖ = 1) (hs : s ≠ 0) (x : ι → E) :
    lawNorm u s (fun i ↦ synthesisLp (fun i ↦ hm.comp_measurePreserving
      (measurePreserving_eval (fun _ : ι ↦ ν) i)) (Pi.single i (x i))) = lawNorm ν p x := by
  let S := synthesisLp (fun i ↦ hm.comp_measurePreserving
    (measurePreserving_eval (fun _ : ι ↦ ν) i)) (X := E)
  have hsum (z : ι → 𝕜) : ∑ i, z i • S (Pi.single i (x i)) = S (z • x) := by
    simp only [← map_smul, ← _root_.map_sum, ← Pi.single_smul]
    exact congrArg S (LinearMap.sum_single_apply _ (z • x))
  have hunit : ∀ᵐ z ∂Measure.pi (fun _ : ι ↦ u), ∀ i, ‖z i‖ = 1 := Measure.ae_pi_of_ae fun _ ↦ hu
  have heq : (fun z : ι → 𝕜 ↦ ‖∑ i, z i • S (Pi.single i (x i))‖ₑ) =ᵐ[
      Measure.pi (fun _ : ι ↦ u)] fun _ ↦ lawNorm ν p x := by
    filter_upwards [hunit] with z hz
    rw [hsum]
    exact (eNorm_synthesisLp_coordinates hm _).trans (lawNorm_smul_of_forall_norm_eq_one hν hz x)
  rw [lawNorm_def, ← eLpNorm_eNorm _ (by
    exact (by fun_prop : Continuous _).aestronglyMeasurable), eLpNorm_congr_ae heq,
    eLpNorm_const_of_isProbabilityMeasure _ hs, eNorm_eq_self]

end MeasureTheory.Measure
