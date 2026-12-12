/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Interpolation
public import TauCeti.Geometry.RicciFlow.Surgery.Conformal.Profile
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A metric interpolating from a surgery neck to a cap

On a cap domain with a smooth height, pull back the old metric by a local immersion
on the retained neck. Interpolate with the cap metric and apply the conformal profile.
The metric agrees with the pullback on the retained region and with the cap metric
past the transition. On the intermediate neck, the exponent is the flat exponential
profile used in the conformal curvature estimate.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §13.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Function Set
open scoped ContDiff Manifold

namespace TauCeti

/-- Weight of the old neck metric, decreasing from one at height `5/4` to zero at height `7/4`. -/
def neckMetricWeight (s : ℝ) : ℝ := Real.smoothTransition (2 * (7 / 4 - s))

/-- The weight varies smoothly through both ends of the interpolation interval. -/
theorem contDiff_neckMetricWeight : ContDiff ℝ ∞ neckMetricWeight :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))

/-- The weight of the old metric is nonnegative. -/
theorem neckMetricWeight_nonneg (s : ℝ) : 0 ≤ neckMetricWeight s :=
  Real.smoothTransition.nonneg _

/-- The weight of the old metric is at most one. -/
theorem neckMetricWeight_le_one (s : ℝ) : neckMetricWeight s ≤ 1 :=
  Real.smoothTransition.le_one _

/-- Before the interpolation interval, the old metric has full weight. -/
theorem neckMetricWeight_eq_one {s : ℝ} (hs : s ≤ 5 / 4) : neckMetricWeight s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Past the interpolation interval, the old metric has zero weight. -/
theorem neckMetricWeight_eq_zero {s : ℝ} (hs : 7 / 4 ≤ s) : neckMetricWeight s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The conformal exponent agrees with the neck profile through height two and is cut
off from height three onwards. -/
def neckMetricExponent (C q ε s : ℝ) : ℝ :=
  Real.smoothTransition (3 - s) * neckConformalProfile C q ε s

/-- The conformal exponent is smooth on the whole height axis. -/
theorem contDiff_neckMetricExponent (C q ε : ℝ) : ContDiff ℝ ∞ (neckMetricExponent C q ε) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (contDiff_neckConformalProfile C q ε)

/-- Through height two, the multiplier of the conformal profile is one. -/
theorem neckMetricExponent_eq_profile {C q ε s : ℝ} (hs : s ≤ 2) :
    neckMetricExponent C q ε s = neckConformalProfile C q ε s := by
  simp [neckMetricExponent, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 - s)]

/-- The retained neck has zero conformal exponent. -/
theorem neckMetricExponent_eq_zero_of_nonpos {C q ε s : ℝ} (hq : 0 < q) (hs : s ≤ 0) :
    neckMetricExponent C q ε s = 0 := by
  rw [neckMetricExponent_eq_profile (hs.trans (by norm_num)), neckConformalProfile_eq_zero hq hs]

/-- Past the conformal cutoff the cap metric is unscaled. -/
theorem neckMetricExponent_eq_zero_of_three_le {C q ε s : ℝ} (hs : 3 ≤ s) :
    neckMetricExponent C q ε s = 0 := by
  simp [neckMetricExponent, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)]

/-- The cutoff exponent stays between zero and the profile amplitude. -/
theorem neckMetricExponent_bounds {C q ε : ℝ} (hCε : 0 ≤ C * ε) (s : ℝ) :
    0 ≤ neckMetricExponent C q ε s ∧ neckMetricExponent C q ε s ≤ C * ε :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (neckConformalProfile_nonneg hCε s),
    (mul_le_of_le_one_left (neckConformalProfile_nonneg hCε s)
      (Real.smoothTransition.le_one _)).trans (neckConformalProfile_le_amplitude hCε)⟩

/-- For nonnegative amplitude the squared-length scaling lies between its minimum permitted
by the amplitude and one. -/
theorem exp_neg_two_mul_neckMetricExponent_bounds {C q ε : ℝ} (hCε : 0 ≤ C * ε) (s : ℝ) :
    Real.exp (-2 * (C * ε)) ≤ Real.exp (-2 * neckMetricExponent C q ε s) ∧
      Real.exp (-2 * neckMetricExponent C q ε s) ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := neckMetricExponent_bounds hCε s
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_one_iff.mpr (by linarith)⟩

section Metric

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
  (hinj : ∀ x, s x < 2 → Injective (mfderiv I J f x)) (C q ε : ℝ)

private theorem tsupport_neckMetricWeight_comp (hs : Continuous s) :
    tsupport (neckMetricWeight ∘ s) ⊆ {x | s x < 2} := by
  have hsub : support (neckMetricWeight ∘ s) ⊆ {x | s x ≤ 7 / 4} := fun x hx ↦
    le_of_not_ge fun h ↦ hx (neckMetricWeight_eq_zero h)
  exact (closure_minimal hsub (isClosed_le hs continuous_const)).trans fun _ hx ↦
    lt_of_le_of_lt hx (by norm_num : (7 : ℝ) / 4 < 2)

/-- The metric on the cap domain blending the imported neck metric with the cap metric,
then scaling by the exponential of minus twice the cutoff conformal exponent. -/
def surgeryNeckMetric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _) :=
  (cap.interpolatePullback old f (neckMetricWeight ∘ s)
    (contDiff_neckMetricWeight.contMDiff.comp hs)
    (fun x ↦ neckMetricWeight_nonneg (s x)) (fun x ↦ neckMetricWeight_le_one (s x))
    (isOpen_lt hs.continuous continuous_const) (tsupport_neckMetricWeight_comp s hs.continuous)
    (by simpa using hf) hinj).rescale
    (fun x ↦ Real.exp (-2 * neckMetricExponent C q ε (s x)))
    (Real.contDiff_exp.contMDiff.comp
      (contMDiff_const.mul ((contDiff_neckMetricExponent C q ε).contMDiff.comp hs)))
    (fun _ ↦ Real.exp_pos _)

/-- The inner product of the surgery metric is the conformally scaled combination of the
cap inner product and the pullback of the old metric. -/
theorem surgeryNeckMetric_inner (x : M) (v w : TangentSpace I x) :
    (surgeryNeckMetric cap old f s hs hf hinj C q ε).inner x v w =
      Real.exp (-2 * neckMetricExponent C q ε (s x)) *
        ((1 - neckMetricWeight (s x)) * cap.inner x v w +
          neckMetricWeight (s x) * old.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w)) := by
  simp [surgeryNeckMetric, ContMDiffRiemannianMetric.interpolatePullback_inner]

/-- Where the height is nonpositive, the surgery metric is exactly the old metric in neck
coordinates. -/
theorem surgeryNeckMetric_inner_of_nonpos (hq : 0 < q) {x : M} (hx : s x ≤ 0)
    (v w : TangentSpace I x) :
    (surgeryNeckMetric cap old f s hs hf hinj C q ε).inner x v w =
      old.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  rw [surgeryNeckMetric_inner, neckMetricExponent_eq_zero_of_nonpos hq hx,
    neckMetricWeight_eq_one (hx.trans (by norm_num))]
  simp

/-- At height at least three the surgery metric is exactly the cap metric. -/
theorem surgeryNeckMetric_inner_of_three_le {x : M} (hx : 3 ≤ s x) (v w : TangentSpace I x) :
    (surgeryNeckMetric cap old f s hs hf hinj C q ε).inner x v w = cap.inner x v w := by
  rw [surgeryNeckMetric_inner, neckMetricExponent_eq_zero_of_three_le hx,
    neckMetricWeight_eq_zero ((by norm_num : (7 : ℝ) / 4 ≤ 3).trans hx)]
  simp

/-- If the cap and the pulled-back neck squared lengths lie between `L` and `U`, the new
squared length lies between the conformally contracted lower bound and `U`. -/
theorem surgeryNeckMetric_inner_self_bounds {x : M} (v : TangentSpace I x) {L U : ℝ}
    (hCε : 0 ≤ C * ε)
    (hcap : L ≤ cap.inner x v v ∧ cap.inner x v v ≤ U)
    (hold : L ≤ old.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ∧
      old.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ U) :
    Real.exp (-2 * (C * ε)) * L ≤ (surgeryNeckMetric cap old f s hs hf hinj C q ε).inner x v v ∧
      (surgeryNeckMetric cap old f s hs hf hinj C q ε).inner x v v ≤ U := by
  let a := neckMetricWeight (s x)
  let b := Real.exp (-2 * neckMetricExponent C q ε (s x))
  have ha₀ : 0 ≤ a := neckMetricWeight_nonneg _
  have ha₁ : 0 ≤ 1 - a := sub_nonneg.mpr (neckMetricWeight_le_one _)
  have hb₀ : 0 ≤ b := (Real.exp_pos _).le
  obtain ⟨hb, hb₁⟩ := exp_neg_two_mul_neckMetricExponent_bounds hCε (s x)
  rw [surgeryNeckMetric_inner]
  -- The local names record the scalar weights common to the lower and upper estimates.
  change Real.exp (-2 * (C * ε)) * L ≤ b * ((1 - a) * cap.inner x v v +
    a * old.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v)) ∧
    b * ((1 - a) * cap.inner x v v +
      a * old.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v)) ≤ U
  constructor
  · by_cases hL : 0 ≤ L
    · apply (mul_le_mul_of_nonneg_right hb hL).trans
      apply mul_le_mul_of_nonneg_left _ hb₀
      calc
        L = (1 - a) * L + a * L := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hcap.1 ha₁)
          (mul_le_mul_of_nonneg_left hold.1 ha₀)
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (le_of_not_ge hL)).trans
        (mul_nonneg hb₀ (add_nonneg
          (mul_nonneg ha₁ (cap.toRiemannianMetric.inner_self_nonneg x v))
          (mul_nonneg ha₀ (old.toRiemannianMetric.inner_self_nonneg (f x) _))))
  · apply le_trans (mul_le_mul_of_nonneg_left ?_ hb₀)
      (mul_le_of_le_one_left ((cap.toRiemannianMetric.inner_self_nonneg x v).trans hcap.2) hb₁)
    calc
      _ ≤ (1 - a) * U + a * U := add_le_add (mul_le_mul_of_nonneg_left hcap.2 ha₁)
        (mul_le_mul_of_nonneg_left hold.2 ha₀)
      _ = U := by ring

end Metric

end TauCeti
