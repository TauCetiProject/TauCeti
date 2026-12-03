/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.WeakPerturbation.RealBoundary
public import TauCeti.Analysis.Sobolev.Local.Reflection.ZeroFlatTrace
import TauCeti.Analysis.Complex.Basic

/-!
# A first-order estimate with zero imaginary flat trace

The half-disc estimate for complex-valued maps also holds when the imaginary component has zero
native Sobolev trace on the flat segment. The conjugate reflection of such a map is weakly
differentiable on smaller discs
(`TauCeti.hasWeakFDerivOn_twistedReflection_conjCLE_of_hasZeroRealAxisTrace_im`), so the reflected
estimate `TauCeti.exists_eLpNorm_upperHalf_le_of_hasWeakFDerivOn_twistedReflection` applies.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.4, Lemma B.4.6.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti

/-- First-order perturbation estimate on a smaller half-disc for complex-valued maps with
zero imaginary flat trace. The weak equation and the trace have their native Sobolev meanings,
including for exponents at or below two. The instance `Fact (1 ≤ p)` is needed to state the trace
hypothesis. -/
theorem exists_eLpNorm_upperHalfDisc_le_of_hasWeakFDerivOn_of_hasZeroRealAxisTrace_im {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (x : ℂ), x.im = 0 → ∀ {s r : ℝ}, s < r → 0 < r →
      ∃ C : ℝ≥0, ∀ (u f : ℂ → ℂ) (D A : ℂ → ℂ →L[ℝ] ℂ),
        HasWeakFDerivOn volume (upperHalfDisc x r) u D →
        MemLp u p (volume.restrict (upperHalfDisc x r)) →
        MemLp D p (volume.restrict (upperHalfDisc x r)) →
        AEStronglyMeasurable A (volume.restrict (upperHalfDisc x r)) →
        (∀ z ∈ upperHalfDisc x r, ∀ w, ‖A z w - I • w‖ ≤ δ * ‖w‖) →
        (∀ᵐ z ∂volume.restrict (upperHalfDisc x r), D z 1 + A z (D z I) = f z) →
        HasZeroRealAxisTrace hp_top (closedBall x r ∩ {z | 0 ≤ z.im}) (fun z ↦ (u z).im) →
        eLpNorm D p (volume.restrict (closedBall x s ∩ {z : ℂ | 0 < z.im})) ≤
          C * (eLpNorm f p (volume.restrict (upperHalfDisc x r)) +
            eLpNorm u p (volume.restrict (upperHalfDisc x r))) := by
  obtain ⟨δ, hδ, hEstimate⟩ :=
    exists_eLpNorm_upperHalf_le_of_hasWeakFDerivOn_twistedReflection (F := ℂ) hp hp_top
  refine ⟨δ, hδ, fun x hx s r hsr hr ↦ ?_⟩
  obtain ⟨ρ, hsρ, hρr⟩ := exists_between hsr
  let U : Opens ℂ := ⟨ball x ρ, isOpen_ball⟩
  have hU : ∀ z ∈ U, conj z ∈ U := fun _ ↦ conj_mem_ball_of_im_eq_zero hx
  obtain ⟨C, hC⟩ := hEstimate hU (isCompact_closedBall x s) (closedBall_subset_ball hsρ)
  refine ⟨C, fun u f D A hD hu hDp hA hAδ heq ht ↦ ?_⟩
  have hsub : U.upperHalf ≤ upperHalfDisc x r := Opens.upperHalf_mono (ball_subset_ball hρr.le)
  have hμ := Measure.restrict_mono_set (volume : Measure ℂ) (SetLike.coe_subset_coe.mpr hsub)
  have hRI (w : ℂ) : conjLIE (I • w) = -(I • conjLIE w) := by
    simp [conjLIE_apply, map_mul]
  have hR := hasWeakFDerivOn_twistedReflection_conjCLE_of_hasZeroRealAxisTrace_im hp_top hx hρr hr
    hD hu hDp ht
  refine (hC conjLIE (fun _ ↦ star_star _) hRI u f D A (by rw [conjLIE_toCLE]; exact hR)
    (hu.mono_measure hμ) (hDp.mono_measure hμ) (hA.mono_measure hμ)
    (fun z hz ↦ hAδ z (hsub hz)) (heq.filter_mono (ae_mono hμ))).trans ?_
  gcongr

end TauCeti
