/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Compactness.Uniform
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Convergence of the derivatives of pseudoholomorphic maps in the plane

Let `F` be a `C¹` field of complex structures on a ball in a finite-dimensional real normed space
`V`, and let `f n : Ω → V` be `C¹` solutions of `∂ₛf + F(f) ∂ₜf = 0` on an open set `Ω ⊆ ℂ` with
values in a smaller closed ball. If the `f n` converge locally uniformly on `Ω` and their
derivatives are bounded in `Lᵖ(Ω)` for some `2 < p < ∞`, then the derivatives converge locally
uniformly on `Ω` to the derivative of the limit
(`TauCeti.tendstoLocallyUniformlyOn_fderiv_of_eLpNorm_fderiv_le`). This is the case of a fixed
structure independent of the point of the domain, and of first derivatives of classical solutions,
of `TauCeti.forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_contDiffOn`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52 (2012), Theorem B.4.2.
-/

public section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Uniformly convergent pseudoholomorphic maps with derivatives bounded in `Lᵖ` converge in
`C¹`.** Let `2 < p < ∞`, let `F` be a `C¹` field of endomorphisms with `F² = -1` on the ball of
radius `ε` about `a`, and let the `f n` be `C¹` on `Ω` with values in the closed ball of radius
`r < ε` about `a`, solutions of `∂ₛf + F(f) ∂ₜf = 0`, with derivatives bounded in `Lᵖ(Ω)` uniformly
in `n`. If the `f n` converge locally uniformly on `Ω` to `v`, then `v` is `C¹` on `Ω` and the
derivatives of the `f n` converge locally uniformly on `Ω` to that of `v`. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_eLpNorm_fderiv_le {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) {F : V → V →L[ℝ] V} {a : V} {r ε : ℝ} (hr : 0 < r) (hrε : r < ε)
    (hF : ContDiffOn ℝ 1 F (ball a ε)) (hF2 : ∀ w ∈ ball a ε, F w * F w = -1)
    {Ω : Opens ℂ} {f : ℕ → ℂ → V} {v : ℂ → V} (hf : ∀ n, ContDiffOn ℝ 1 (f n) Ω)
    (hmaps : ∀ n, MapsTo (f n) Ω (closedBall a r))
    (heq : ∀ n, ∀ z ∈ Ω, fderiv ℝ (f n) z 1 + F (f n z) (fderiv ℝ (f n) z I) = 0)
    {B : ℝ≥0} (hB : ∀ n, eLpNorm (fderiv ℝ (f n)) p (volume.restrict Ω) ≤ B)
    (hconv : TendstoLocallyUniformlyOn f v atTop Ω) :
    ContDiffOn ℝ 1 v Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (f n)) (fderiv ℝ v) atTop Ω := by
  have hsub : closedBall a r ⊆ ball a ε := closedBall_subset_ball hrε
  have hF' : ContDiffOn ℝ (1 : ℕ) (fun z : ℂ × V ↦ F z.2) (univ ×ˢ ball a ε) :=
    hF.comp contDiff_snd.contDiffOn fun _ hz ↦ hz.2
  obtain ⟨d, hd, hdT, hdId, -⟩ := exists_contDiff_cutoff_self a hr hrε
  obtain ⟨-, hv, -, ht⟩ :=
    forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_contDiffOn hp hp_top le_rfl
      isOpen_univ isOpen_ball (F := fun _ _ ↦ F) (G := fun _ _ _ ↦ 0) (F₀ := fun _ ↦ F)
      (G₀ := fun _ _ ↦ 0) (fun _ ↦ hF') (fun _ ↦ contDiffOn_const) hF' contDiffOn_const
      (fun _ _ ↦ (tendstoLocallyUniformly_const _).tendstoLocallyUniformlyOn)
      (fun _ _ ↦ (tendstoLocallyUniformly_const _).tendstoLocallyUniformlyOn)
      (isCompact_closedBall a r)
      (fun n ↦ (ae_restrict_mem Ω.isOpen.measurableSet).mono fun z hz ↦ hF2 _ (hsub (hmaps n hz)))
      hmaps
      (fun n ↦ (isWeakCauchyRiemannOn_iff_of_contDiffOn (hf n)
        (hF.continuousOn.comp (hf n).continuousOn fun _ hz ↦ hsub (hmaps n hz))
        continuousOn_const).2 (heq n))
      (fun W _ hW ↦ ⟨B, fun n ↦ ⟨fderiv ℝ (f n),
        (hf n).hasWeakFDerivOn_fderiv.mono (subset_closure.trans hW),
        (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (subset_closure.trans hW))).trans
          (hB n)⟩⟩)
      hconv contDiff_id (mapsTo_univ _ _) (fun _ _ ↦ rfl) (hd.of_le (by simp))
      (fun y _ ↦ hdT y) hdId
  refine ⟨by exact_mod_cast hv, ?_⟩
  -- The first derivative is the first iterated derivative, read as a linear map.
  simpa only [Function.comp_def, continuousMultilinearCurryFin1_iteratedFDeriv_one] using
    (continuousMultilinearCurryFin1 ℝ ℂ V).isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn
      (ht 1 le_rfl)

end TauCeti
