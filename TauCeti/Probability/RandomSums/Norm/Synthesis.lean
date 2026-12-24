/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
public import TauCeti.Probability.RandomSums.Norm.Symmetric

/-!
# Randomizing the coordinate generators of a coefficient space

The coordinate functions `z ↦ z i • x i` in `Lᵖ` of a unit product law form a tuple whose
random norm at every positive moment equals the original tuple's `p`-moment. Independent
unit rotations preserve the inner norm. This identity allows coefficient estimates at a
larger random moment to retain the original moment after passage to a Bochner space.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure TauCeti
open scoped ENNReal

namespace MeasureTheory.Measure.IsUnitLaw

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι] {u : Measure 𝕜} [IsProbabilityMeasure u]
  {p s : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Fresh unit randomization of the coordinate generators in `Lᵖ` has constant norm:
its random norm at any positive moment is the original tuple's `p`-moment. -/
theorem lawNorm_synthesisLp_single (hu : IsUnitLaw u) (hs : s ≠ 0) (x : ι → E) :
    lawNorm u s (fun i ↦ synthesisLp (fun i ↦ (hu.memLp_id p).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι ↦ u) i)) (Pi.single i (x i))) = lawNorm u p x := by
  let S := synthesisLp (fun i ↦ (hu.memLp_id p).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι ↦ u) i)) (X := E)
  have hsum (z : ι → 𝕜) :
      ∑ i, z i • S (Pi.single i (x i)) = S (z • x) := by
    calc
      _ = ∑ i, S (z i • Pi.single i (x i)) :=
        Finset.sum_congr rfl fun i _ ↦ (S.map_smul _ _).symm
      _ = S (z • x) := by
        rw [← _root_.map_sum]
        congr 1
        ext j
        simp [Pi.single_apply]
  have hunit : ∀ᵐ z ∂Measure.pi (fun _ : ι ↦ u), ∀ i, ‖z i‖ = 1 :=
    ae_all_iff.2 fun i ↦ (measurePreserving_eval (fun _ : ι ↦ u) i).quasiMeasurePreserving.ae
      hu.ae_norm_eq_one
  rw [lawNorm_def, ← eLpNorm_eNorm _ (by
    exact (by fun_prop : Continuous _).aestronglyMeasurable)]
  have heq : (fun z : ι → 𝕜 ↦ ‖∑ i, z i • S (Pi.single i (x i))‖ₑ) =ᵐ[
      Measure.pi (fun _ : ι ↦ u)] fun _ ↦ lawNorm u p x := by
    filter_upwards [hunit] with z hz
    rw [hsum, enorm_synthesisLp]
    simpa only [jointSumNorm_def, lawNorm_def, Function.comp_apply, id_eq] using
      lawNorm_smul_of_forall_norm_eq_one (s := p) hu.symmetricLaw hz x
  rw [eLpNorm_congr_ae heq]
  simpa using eLpNorm_const (lawNorm u p x) hs
    (IsProbabilityMeasure.ne_zero (Measure.pi fun _ : ι ↦ u))

end MeasureTheory.Measure.IsUnitLaw
