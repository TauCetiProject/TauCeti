/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Interpolation
public import TauCeti.Geometry.RicciFlow.Surgery.Conformal.Profile
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Basic

/-!
# A metric interpolating from a surgery neck to a cap

On a cap domain with a smooth height, pull back the old metric by a local immersion
on the retained neck. Interpolate with the cap metric and apply the conformal profile.
For `0 < q`, the metric agrees with the pullback on the retained region. It agrees with the
cap metric past the transition. On the intermediate neck, the exponent is the flat exponential
profile used in the conformal curvature estimate.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §13.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Function Set
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  (cap : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (old : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _))
  (f : M → N) (s : M → ℝ) (hs : ContMDiff I 𝓘(ℝ) ∞ s)
  (hf : ContMDiffOn I J ∞ f {x | s x < 2})
  (hinj : ∀ x, s x ≤ 5 / 4 → Injective (mfderiv I J f x)) (C q ε : ℝ)

private theorem tsupport_neckCutoff_comp_subset (hs : Continuous s) :
    tsupport (fun x ↦ neckCutoff (-2) (s x - 5 / 4)) ⊆ {x | s x < 2} := by
  have hsub : support (fun x ↦ neckCutoff (-2) (s x - 5 / 4)) ⊆ {x | s x ≤ 7 / 4} :=
    fun x hx ↦ le_of_not_ge fun (h : 7 / 4 ≤ s x) ↦
      hx (neckCutoff_eq_zero (by linarith))
  exact (closure_minimal hsub (isClosed_le hs continuous_const)).trans fun _ hx ↦
    lt_of_le_of_lt hx (by norm_num : (7 : ℝ) / 4 < 2)

/-- The metric on the cap domain blending the imported neck metric with the cap metric,
then scaling by the exponential of minus twice the cutoff conformal exponent. -/
def surgeryNeckMetric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _) :=
  (cap.interpolatePullback old f (fun x ↦ neckCutoff (-2) (s x - 5 / 4))
    ((contDiff_neckCutoff (-2)).contMDiff.comp (hs.sub contMDiff_const))
    (fun _ ↦ neckCutoff_nonneg _ _) (fun _ ↦ neckCutoff_le_one _ _)
    (isOpen_lt hs.continuous continuous_const) (tsupport_neckCutoff_comp_subset s hs.continuous)
    (by simpa using hf) (fun x hx ↦ hinj x (by
      rw [neckCutoff_def, Real.smoothTransition.eq_one_iff_one_le] at hx
      linarith))).rescale
    (fun x ↦ Real.exp (-2 * neckMetricExponent C q ε (s x)))
    (Real.contDiff_exp.contMDiff.comp
      (contMDiff_const.mul ((contDiff_neckMetricExponent C q ε).contMDiff.comp hs)))
    (fun _ ↦ Real.exp_pos _)

variable {cap old f s hs hf hinj C q ε}

/-- The inner product of the surgery metric is the conformally scaled combination of the
cap inner product and the pullback of the old metric. -/
@[simp]
theorem surgeryNeckMetric_inner (x : M) (v w : TangentSpace I x) :
    (surgeryNeckMetric cap old f s hs hf hinj C q ε).inner x v w =
      Real.exp (-2 * neckMetricExponent C q ε (s x)) *
        ((1 - neckCutoff (-2) (s x - 5 / 4)) * cap.inner x v w +
          neckCutoff (-2) (s x - 5 / 4) *
            old.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w)) := by
  simp [surgeryNeckMetric]

/-- For `0 < q`, where the height is nonpositive, the surgery metric is exactly the old metric
in neck coordinates. -/
theorem surgeryNeckMetric_inner_of_nonpos (hq : 0 < q) {x : M} (hx : s x ≤ 0)
    (v w : TangentSpace I x) :
    (surgeryNeckMetric cap old f s hs hf hinj C q ε).inner x v w =
      old.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  rw [surgeryNeckMetric_inner, neckMetricExponent_eq_zero_of_nonpos hq hx,
    neckCutoff_eq_one (by linarith : 0 ≤ -2 * (s x - 5 / 4))]
  simp

/-- At height at least three the surgery metric is exactly the cap metric. -/
theorem surgeryNeckMetric_inner_of_three_le {x : M} (hx : 3 ≤ s x) (v w : TangentSpace I x) :
    (surgeryNeckMetric cap old f s hs hf hinj C q ε).inner x v w = cap.inner x v w := by
  rw [surgeryNeckMetric_inner, neckMetricExponent_eq_zero_of_three_le hx,
    neckCutoff_eq_zero (by linarith : 1 + -2 * (s x - 5 / 4) ≤ 0)]
  simp

/-- For nonnegative amplitude, assume each squared length lies between `L` and `U`
where its weight is nonzero. The new squared length lies between the conformally
contracted lower bound and `U`. -/
theorem surgeryNeckMetric_inner_self_bounds {x : M} (v : TangentSpace I x) {L U : ℝ}
    (hCε : 0 ≤ C * ε)
    (hcap : neckCutoff (-2) (s x - 5 / 4) ≠ 1 → L ≤ cap.inner x v v ∧ cap.inner x v v ≤ U)
    (hold : neckCutoff (-2) (s x - 5 / 4) ≠ 0 →
      L ≤ old.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ∧
      old.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ U) :
    Real.exp (-2 * (C * ε)) * L ≤ (surgeryNeckMetric cap old f s hs hf hinj C q ε).inner x v v ∧
      (surgeryNeckMetric cap old f s hs hf hinj C q ε).inner x v v ≤ U := by
  rw [surgeryNeckMetric_inner]
  set a := neckCutoff (-2) (s x - 5 / 4)
  set b := Real.exp (-2 * neckMetricExponent C q ε (s x))
  have ha₀ : 0 ≤ a := neckCutoff_nonneg _ _
  have ha₁ : 0 ≤ 1 - a := sub_nonneg.mpr (neckCutoff_le_one _ _)
  obtain ⟨hb, hb₁⟩ := exp_neg_two_mul_neckMetricExponent_bounds hCε (s x)
  have hnn : 0 ≤ (1 - a) * cap.inner x v v +
      a * old.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) :=
    add_nonneg (mul_nonneg ha₁ (cap.toRiemannianMetric.inner_self_nonneg x v))
      (mul_nonneg ha₀ (old.toRiemannianMetric.inner_self_nonneg (f x) _))
  have hi : (1 - a) * cap.inner x v v +
      a * old.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ∈ Icc L U := by
    by_cases hzero : a = 0
    · simpa [hzero] using mem_Icc.mpr (hcap (by simp [hzero]))
    by_cases hone : a = 1
    · simpa [hone] using mem_Icc.mpr (hold (by simp [hone]))
    simpa only [smul_eq_mul] using convex_Icc (𝕜 := ℝ) L U (mem_Icc.mpr (hcap hone))
      (mem_Icc.mpr (hold hzero)) ha₁ ha₀ (sub_add_cancel 1 a)
  exact ⟨mul_le_mul_of_nonneg hb hi.1 (Real.exp_pos _).le hnn,
    (mul_le_of_le_one_left hnn hb₁).trans hi.2⟩

end Bundle.ContMDiffRiemannianMetric
