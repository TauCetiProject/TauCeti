/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Annulus
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Truncation
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Capped

/-!
# Signed sums of truncated capped actions on the pair of pants

Let `H_q` be Hamiltonians on the three ends of `S = ℂ ∖ {0, 1}`, and let `u` be a `C¹` map of `S`
into a manifold `M` with a smooth two-form `ω`. Write `ℓ_{q,R}(t) = u(φ_q(±R + i t))` for the loop
of `u` along the circle at height `R` of the end `q`.

Given `C¹` caps `D₀`, `D₁` bounding the height-`0` input loops with shared seam, following each by
`u` along the end annulus between the heights `0` and `R` (`TauCeti.Floer.endAnnulusChart`) gives
discs `D₀^R`, `D₁^R` of the input loops at height `R`, and following the glued disc
`TauCeti.Floer.pairOfPantsGluedDisc D₀ D₁ u` along the output annulus gives the glued output cap
`D_∞^R`. Over the truncation `S_R` at height `R ≥ 0`, the signed sum of truncated capped actions
`A_{H_0}(ℓ_{0,R}, D₀^R) + A_{H_1}(ℓ_{1,R}, D₁^R) - A_{H_∞}(ℓ_{∞,R}, D_∞^R)` equals the symplectic
area of `u` over `S_R` plus the signed sum of boundary Hamiltonian integrals
(`SmoothTwoForm.signedSum_cappedLoopAction_endChart_eq`).

Consequently, without requiring nondegeneracy of `ω` or finite Floer energy, if `u^*ω` is
integrable over `S` and `∫₀¹ H_q(t, u(φ_q(±R, t))) dt → h q` as `R → ∞` on each end `q`, then the
signed sum of truncated capped actions converges as `R → ∞` to `∫_S u^*ω + ∑ q, ±h q`
(`SmoothTwoForm.tendsto_signedSum_cappedLoopAction_endChart_of_tendsto`).
-/

public section

open Set Real Function MeasureTheory Manifold Filter TauCeti.ThricePuncturedSphere
open scoped Topology

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] (ω : SmoothTwoForm I M) (H : Puncture → ℝ → M → ℝ)

/-- **Signed sum of truncated capped actions in terms of area and boundary Hamiltonians.** For
`R ≥ 0`, `C¹` caps `D₀`, `D₁` matching the height-`0` input loops with shared seam, and `C¹` `u`
on `S`, the signed sum of the truncated capped actions
`A_{H_0}(ℓ_{0,R}, D₀^R) + A_{H_1}(ℓ_{1,R}, D₁^R) - A_{H_∞}(ℓ_{∞,R}, D_∞^R)` equals the symplectic
area of `u` over `S_R` plus the signed sum of `∫₀¹ H_q(t, u(φ_q(±R, t))) dt`. -/
theorem signedSum_cappedLoopAction_endChart_eq {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    {D₀ D₁ : ℝ × ℝ → M} (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀)
    (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁) (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0))
    (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0)) (h₀ : ∀ t, D₀ (1, t) = u (endChart Puncture.zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart Puncture.one (0, t))) {R : ℝ} (hR : 0 ≤ R) :
    cappedLoopAction ω.val (H Puncture.zero) (fun t ↦ u (endChart Puncture.zero (R, t)))
          (rectangleTrans D₀ (u ∘ endAnnulusChart Puncture.zero 0 R)) +
        cappedLoopAction ω.val (H Puncture.one) (fun t ↦ u (endChart Puncture.one (R, t)))
          (rectangleTrans D₁ (u ∘ endAnnulusChart Puncture.one 0 R)) -
        cappedLoopAction ω.val (H Puncture.inf) (fun t ↦ u (endChart Puncture.inf (-R, t)))
          (rectangleTrans (pairOfPantsGluedDisc D₀ D₁ u)
            (u ∘ endAnnulusChart Puncture.inf 0 R)) =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R,
          (SmoothBundleForm.eval₂ ω (u z)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ∑ q : Puncture,
          q.endSign * ∫ t in (0 : ℝ)..1, H q t (u (endChart q (q.endSign * R, t))) := by
  have harea := rectangleIntegral_rectangleTrans_pairOfPantsGluedDisc_comp_endAnnulusChart
    (ω.isSmoothForm.of_le (by simp)) hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁ hR
  simp only [cappedLoopAction_def, Puncture.sum_univ, Puncture.endSign_zero, Puncture.endSign_one,
    Puncture.endSign_inf, one_mul, neg_one_mul, SmoothBundleForm.eval₂_apply, stdComplexLineReal,
    stdComplexLineImag] at harea ⊢
  rw [harea]
  ring

/-- **Convergence of the signed sum of truncated capped actions from area integrability and
Hamiltonian limits.** Let `u` be `C¹` on `S` with integrable symplectic area density `u^*ω` over
`S`, and let `D₀`, `D₁` be `C¹` caps of the height-`0` input loops with shared seam. If
`∫₀¹ H_q(t, u(φ_q(±R, t))) dt → h q` as `R → ∞` on each end `q`, then the signed sum of
truncated capped actions
`A_{H_0}(ℓ_{0,R}, D₀^R) + A_{H_1}(ℓ_{1,R}, D₁^R) - A_{H_∞}(ℓ_{∞,R}, D_∞^R)` converges as
`R → ∞` to `∫_S u^*ω + ∑ q, ±h q`. -/
theorem tendsto_signedSum_cappedLoopAction_endChart_of_tendsto
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    {D₀ D₁ : ℝ × ℝ → M} (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀)
    (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁) (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0))
    (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0)) (h₀ : ∀ t, D₀ (1, t) = u (endChart Puncture.zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart Puncture.one (0, t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {h : Puncture → ℝ}
    (hh : ∀ q, Tendsto
      (fun σ : ℝ ↦ ∫ t in (0 : ℝ)..1, H q t (u (endChart q (q.endSign * σ, t))))
      atTop (𝓝 (h q))) :
    Tendsto (fun R : ℝ ↦
        cappedLoopAction ω.val (H Puncture.zero) (fun t ↦ u (endChart Puncture.zero (R, t)))
            (rectangleTrans D₀ (u ∘ endAnnulusChart Puncture.zero 0 R)) +
          cappedLoopAction ω.val (H Puncture.one) (fun t ↦ u (endChart Puncture.one (R, t)))
            (rectangleTrans D₁ (u ∘ endAnnulusChart Puncture.one 0 R)) -
          cappedLoopAction ω.val (H Puncture.inf) (fun t ↦ u (endChart Puncture.inf (-R, t)))
            (rectangleTrans (pairOfPantsGluedDisc D₀ D₁ u)
              (u ∘ endAnnulusChart Puncture.inf 0 R))) atTop
      (𝓝 ((∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u z)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * h q)) := by
  have hsum : Tendsto (fun σ : ℝ ↦ ∑ q : Puncture,
      q.endSign * ∫ t in (0 : ℝ)..1, H q t (u (endChart q (q.endSign * σ, t))))
      atTop (𝓝 (∑ q : Puncture, q.endSign * h q)) :=
    tendsto_finsetSum Finset.univ fun q _ ↦ (hh q).const_mul q.endSign
  refine ((tendsto_setIntegral_truncation hA).add hsum).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  exact (ω.signedSum_cappedLoopAction_endChart_eq H hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁ hR).symm

end TauCeti.SmoothTwoForm
