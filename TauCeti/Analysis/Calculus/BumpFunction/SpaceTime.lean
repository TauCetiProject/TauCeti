/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Oscillation
import TauCeti.Topology.Algebra.Support.Prod

/-!
# Space-time mollification

Let `E` be a finite-dimensional inner product space. A bump `θ` on `ℝ` and a bump `η` on `E`
give the space-time mollifier `κ(s, y) = θ(s) η(y)` (`TauCeti.spaceTimeMollifier`), normalized
for `volume`. Convolving a continuous time-dependent field `v : ℝ → E → E` with `κ` on `ℝ × E`
gives its space-time mollification `w = κ ⋆ v` (`TauCeti.spaceTimeMollify`).

The mollification is smooth and globally Lipschitz. It keeps a uniform bound on `v`, stays within
`B` of `v` at `(t, x)` when `v` oscillates by at most `B` on the support of `κ` around `(t, x)`,
and its time slices are Lipschitz with any constant common to the spatial mollifications
`η ⋆ v s`.

## Main declarations

* `TauCeti.spaceTimeMollifier`: the product mollifier `θ(s) η(y)`.
* `TauCeti.spaceTimeMollify`: mollification in time and space.
* `TauCeti.norm_spaceTimeMollify_sub_le`: the mollified field stays close to the field.
* `TauCeti.lipschitzWith_spaceTimeMollify_apply`: the time slices are Lipschitz.
-/

public section

noncomputable section

open ContinuousLinearMap Function MeasureTheory Metric Set
open scoped Convolution NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The measure `volume` on `ℝ × E` is an additive Haar measure. Instance search does not unfold
`volume` to the product measure, so the instance is recorded once here. -/
private instance : (volume : Measure (ℝ × E)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The space-time mollifier `κ(s, y) = θ(s) η(y)`. -/
def spaceTimeMollifier (θ : ContDiffBump (0 : ℝ)) (η : ContDiffBump (0 : E)) : ℝ × E → ℝ :=
  fun p ↦ θ.normed volume p.1 * η.normed volume p.2

variable (θ : ContDiffBump (0 : ℝ)) (η : ContDiffBump (0 : E))

@[simp]
theorem spaceTimeMollifier_apply (p : ℝ × E) :
    spaceTimeMollifier θ η p = θ.normed volume p.1 * η.normed volume p.2 := by
  rw [spaceTimeMollifier]

lemma contDiff_spaceTimeMollifier {n : ℕ∞} : ContDiff ℝ n (spaceTimeMollifier θ η) :=
  (θ.contDiff_normed.comp contDiff_fst).mul (η.contDiff_normed.comp contDiff_snd)

lemma hasCompactSupport_spaceTimeMollifier : HasCompactSupport (spaceTimeMollifier θ η) :=
  hasCompactSupport_fst_mul_snd θ.hasCompactSupport_normed η.hasCompactSupport_normed

lemma spaceTimeMollifier_nonneg (p : ℝ × E) : 0 ≤ spaceTimeMollifier θ η p :=
  mul_nonneg (θ.nonneg_normed _) (η.nonneg_normed _)

lemma integral_spaceTimeMollifier : ∫ p, spaceTimeMollifier θ η p = 1 := by
  simp only [spaceTimeMollifier_apply]
  rw [Measure.volume_eq_prod, integral_prod_mul (f := θ.normed volume) (g := η.normed volume),
    θ.integral_normed, η.integral_normed, one_mul]

lemma integrable_spaceTimeMollifier : Integrable (spaceTimeMollifier θ η) :=
  (contDiff_spaceTimeMollifier θ η (n := 0)).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_spaceTimeMollifier θ η)

/-- Outside `(-θ.rOut, θ.rOut) × ball 0 η.rOut` the space-time mollifier vanishes. -/
lemma spaceTimeMollifier_eq_zero {p : ℝ × E} (hp : θ.rOut ≤ |p.1| ∨ η.rOut ≤ ‖p.2‖) :
    spaceTimeMollifier θ η p = 0 := by
  simp only [spaceTimeMollifier_apply, mul_eq_zero]
  rcases hp with hp | hp
  · refine .inl (Function.notMem_support.1 ?_)
    rw [θ.support_normed_eq, mem_ball_zero_iff, Real.norm_eq_abs]
    exact not_lt.2 hp
  · refine .inr (Function.notMem_support.1 ?_)
    rw [η.support_normed_eq, mem_ball_zero_iff]
    exact not_lt.2 hp

variable {v : ℝ → E → E}

/-- The space-time mollification `w = κ ⋆ v` of a time-dependent field, as a function of
`(t, x)`. -/
def spaceTimeMollify (v : ℝ → E → E) : ℝ × E → E :=
  spaceTimeMollifier θ η ⋆[lsmul ℝ ℝ, volume] fun p : ℝ × E ↦ v p.1 p.2

/-- The definition of `TauCeti.spaceTimeMollify`, as a rewriting rule. -/
theorem spaceTimeMollify_def (v : ℝ → E → E) :
    spaceTimeMollify θ η v =
      spaceTimeMollifier θ η ⋆[lsmul ℝ ℝ, volume] fun p : ℝ × E ↦ v p.1 p.2 := by
  rw [spaceTimeMollify]

lemma contDiff_spaceTimeMollify (hv : Continuous fun p : ℝ × E ↦ v p.1 p.2) :
    ContDiff ℝ (⊤ : ℕ∞) (spaceTimeMollify θ η v) := by
  rw [spaceTimeMollify_def]
  exact (hasCompactSupport_spaceTimeMollifier θ η).contDiff_convolution_left (lsmul ℝ ℝ)
    (contDiff_spaceTimeMollifier θ η) hv.locallyIntegrable

lemma exists_lipschitzWith_spaceTimeMollify (hv : Continuous fun p : ℝ × E ↦ v p.1 p.2) {V : ℝ}
    (hV : ∀ t x, ‖v t x‖ ≤ V) : ∃ K, LipschitzWith K (spaceTimeMollify θ η v) := by
  rw [spaceTimeMollify_def]
  exact ⟨_, (hasCompactSupport_spaceTimeMollifier θ η).lipschitzWith_convolution_left
    (contDiff_spaceTimeMollifier θ η) hv.locallyIntegrable fun p ↦ hV p.1 p.2⟩

lemma integrable_spaceTimeMollifier_smul (hv : Continuous fun p : ℝ × E ↦ v p.1 p.2)
    (z : ℝ × E) :
    Integrable fun q ↦ spaceTimeMollifier θ η q • v (z - q).1 (z - q).2 := by
  simpa [convolution_def] using ((hasCompactSupport_spaceTimeMollifier θ η).convolutionExists_left
    (lsmul ℝ ℝ) (contDiff_spaceTimeMollifier θ η (n := 0)).continuous hv.locallyIntegrable
      (μ := volume) z).integrable

/-- The mollification of a field bounded by `V` is bounded by `V`. -/
lemma norm_spaceTimeMollify_le {V : ℝ} (hV : ∀ t x, ‖v t x‖ ≤ V) (p : ℝ × E) :
    ‖spaceTimeMollify θ η v p‖ ≤ V := by
  rw [spaceTimeMollify_def, convolution_def]
  calc ‖∫ q, lsmul ℝ ℝ (spaceTimeMollifier θ η q) (v (p - q).1 (p - q).2)‖
      ≤ ∫ q, spaceTimeMollifier θ η q * V :=
        norm_integral_le_of_norm_le ((integrable_spaceTimeMollifier θ η).mul_const _)
          (ae_of_all _ fun q ↦ by
            rw [lsmul_apply, norm_smul, Real.norm_of_nonneg (spaceTimeMollifier_nonneg θ η q)]
            exact mul_le_mul_of_nonneg_left (hV _ _) (spaceTimeMollifier_nonneg θ η q))
    _ = V := by rw [integral_mul_const, integral_spaceTimeMollifier, one_mul]

/-- **The mollified field stays close to the field.** If `‖v (t - s) (x - y) - v t x‖ ≤ B` on the
support of the mollifier, then `‖w (t, x) - v t x‖ ≤ B`. -/
lemma norm_spaceTimeMollify_sub_le (hv : Continuous fun p : ℝ × E ↦ v p.1 p.2) {t : ℝ} {x : E}
    {B : ℝ} (hB : ∀ s y, |s| < θ.rOut → ‖y‖ < η.rOut → ‖v (t - s) (x - y) - v t x‖ ≤ B) :
    ‖spaceTimeMollify θ η v (t, x) - v t x‖ ≤ B := by
  have h1 : spaceTimeMollify θ η v (t, x) - v t x =
      ∫ q, spaceTimeMollifier θ η q • (v ((t, x) - q).1 ((t, x) - q).2 - v t x) := by
    have h := (hasCompactSupport_spaceTimeMollifier θ η).convolution_sub_eq_integral
      (contDiff_spaceTimeMollifier θ η (n := 0)).continuous (lsmul ℝ ℝ) hv.locallyIntegrable
      (μ := volume) (t, x)
    rw [integral_spaceTimeMollifier, lsmul_apply, one_smul] at h
    rw [spaceTimeMollify_def, h]
    simp only [lsmul_apply]
  rw [h1]
  calc ‖∫ q, spaceTimeMollifier θ η q • (v ((t, x) - q).1 ((t, x) - q).2 - v t x)‖
      ≤ ∫ q, spaceTimeMollifier θ η q * B := by
        refine norm_integral_le_of_norm_le ((integrable_spaceTimeMollifier θ η).mul_const _)
          (ae_of_all _ fun q ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (spaceTimeMollifier_nonneg θ η q)]
        by_cases hq : |q.1| < θ.rOut ∧ ‖q.2‖ < η.rOut
        · exact mul_le_mul_of_nonneg_left (hB q.1 q.2 hq.1 hq.2)
            (spaceTimeMollifier_nonneg θ η q)
        · rw [spaceTimeMollifier_eq_zero θ η (by
            rcases not_and_or.1 hq with h | h
            · exact .inl (not_lt.1 h)
            · exact .inr (not_lt.1 h))]
          simp
    _ = B := by rw [integral_mul_const, integral_spaceTimeMollifier, one_mul]

/-- **The mollified field is Lipschitz in space** with the Lipschitz constant of the spatial
mollifications `η ⋆ v s`. -/
lemma lipschitzWith_spaceTimeMollify_apply (hv : Continuous fun p : ℝ × E ↦ v p.1 p.2)
    {L : ℝ≥0} (hL : ∀ s, LipschitzWith L (η.normed volume ⋆[lsmul ℝ ℝ, volume] v s)) (t : ℝ) :
    LipschitzWith L fun x ↦ spaceTimeMollify θ η v (t, x) := by
  refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
  set θ' := θ.normed volume
  set η' := η.normed volume
  have hηi (s : ℝ) (z : E) : Integrable fun y ↦ η' y • v s (z - y) := by
    simpa [convolution_def] using (η.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      η.continuous_normed (hv.comp (Continuous.prodMk_right s)).locallyIntegrable
        (μ := volume) z).integrable
  -- The difference, by Fubini, is the time average of the differences of `η ⋆ v s`.
  have hdiff : spaceTimeMollify θ η v (t, x) - spaceTimeMollify θ η v (t, x') =
      ∫ s, θ' s • ((η' ⋆[lsmul ℝ ℝ, volume] v (t - s)) x -
        (η' ⋆[lsmul ℝ ℝ, volume] v (t - s)) x') := by
    rw [spaceTimeMollify_def, convolution_def, convolution_def]
    simp only [lsmul_apply]
    rw [← integral_sub (integrable_spaceTimeMollifier_smul θ η hv _)
        (integrable_spaceTimeMollifier_smul θ η hv _),
      Measure.volume_eq_prod, integral_prod _ (by
        rw [← Measure.volume_eq_prod]
        exact (integrable_spaceTimeMollifier_smul θ η hv _).sub
          (integrable_spaceTimeMollifier_smul θ η hv _))]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp only [spaceTimeMollifier, Prod.mk_sub_mk, lsmul_apply, convolution_def, mul_smul,
      ← smul_sub]
    rw [integral_smul, ← integral_sub (hηi _ _) (hηi _ _)]
    simp only [smul_sub, θ', η']
  rw [dist_eq_norm, hdiff]
  calc ‖∫ s, θ' s • ((η' ⋆[lsmul ℝ ℝ, volume] v (t - s)) x -
        (η' ⋆[lsmul ℝ ℝ, volume] v (t - s)) x')‖
      ≤ ∫ s, θ' s * (L * dist x x') := by
        refine norm_integral_le_of_norm_le (θ.integrable_normed.mul_const _)
          (ae_of_all _ fun s ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (θ.nonneg_normed s), ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left ((hL _).dist_le_mul _ _) (θ.nonneg_normed s)
    _ = L * dist x x' := by rw [integral_mul_const, θ.integral_normed, one_mul]

end TauCeti
