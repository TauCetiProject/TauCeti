/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Convex.Semiconcave.Basic
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Convolution.Oscillation
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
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

For a single normalized bump `φ` on `ℝ × E` of outer radius `ε` (with `E` any finite-dimensional
real normed space), convolving `uncurry u` (for `u : ℝ → E → ℝ`) with `φ.normed μ` transfers
spatial second-difference bounds, semiconcavity, and the resulting spatial Hessian bound from the
slices `u s` (`|s - t| < ε`) to the slice `curry (φ.normed μ ⋆ uncurry u) t` whenever `uncurry u`
is locally integrable, and transfers a common Lipschitz constant of the slices `u s`
(`|s - t| < ε`) to `curry (φ.normed μ ⋆ uncurry u) t` (and, when `E` is an inner product space,
bounds its gradient) whenever `uncurry u` is continuous. When `uncurry u` is Lipschitz and the bumps
shrink with bounded eccentricity, the spatial gradients of the slices of the mollifications
converge almost everywhere to those of `u`.

## Main declarations

* `TauCeti.spaceTimeMollifier`: the product mollifier `θ(s) η(y)`.
* `TauCeti.spaceTimeMollify`: mollification in time and space.
* `TauCeti.norm_spaceTimeMollify_sub_le`: the mollified field stays close to the field.
* `TauCeti.lipschitzWith_spaceTimeMollify_apply`: the time slices are Lipschitz.
* `ContDiffBump.curry_normed_convolution_sub_two_mul_add_le`: second differences of the slices of
  `u` near `(t, x)` bound those of the slice at time `t` of the convolution with `φ.normed μ`.
* `ContDiffBump.strongConcaveOn_curry_normed_convolution`: a common semiconcavity constant of the
  slices of `u` near time `t` is one of the slice at time `t`.
* `ContDiffBump.fderiv_fderiv_curry_normed_convolution_le`: a common semiconcavity constant of the
  slices of `u` near time `t` bounds the spatial second derivative of the slice at time `t`.
* `ContDiffBump.lipschitzWith_curry_normed_convolution` and
  `ContDiffBump.norm_gradient_curry_normed_convolution_le`: a common Lipschitz constant of the
  slices of `u` near time `t` bounds that of the slice at time `t` and its gradient.
* `LipschitzWith.ae_tendsto_gradient_curry_normed_convolution`: almost everywhere convergence of
  the spatial gradients of the mollifications.

## Provenance

The `ContDiffBump` spacetime slice lemmas are adapted from
`HamiltonJacobi.Weak.second_difference_convolution_spatial_le`,
`hessian_convolution_spatial_le`, `lipschitzWith_convolution_spatial`, and
`norm_gradient_convolution_spatial_le` (`PDE/Hyperbolic/HamiltonJacobi/Weak/Mollification.lean`)
of PDEAtlas (https://github.com/lean-dojo/PDEAtlas), commit `3109340`, Apache-2.0. The general
second-difference lemma adapted from `PDE.Analysis.second_difference_convolution_le`
(`PDE/Analysis/Convolution/SecondDifference.lean`) is
`ContDiffBump.normed_convolution_sub_two_mul_add_le` in
`TauCeti.Analysis.Calculus.BumpFunction.Convolution`. Here the functions are families
`u : ℝ → E → ℝ` with time first, semiconcavity is `StrongConcaveOn univ (-c)`, the
second-difference, semiconcavity, and Hessian lemmas assume only `LocallyIntegrable (uncurry u) μ`,
and the slicewise hypotheses are required only on the times the kernel samples.
The almost everywhere convergence of spatial gradients is adapted from
`HamiltonJacobi.Weak.ae_tendsto_gradient_convolution_spatial`
(`PDE/Hyperbolic/HamiltonJacobi/Weak/GradientConvergence.lean`); it reuses
`LipschitzWith.ae_tendsto_fderiv_normed_convolution_apply` instead of reproving it.
-/

public section

noncomputable section

open ContinuousLinearMap Function MeasureTheory Metric Set
open scoped Convolution NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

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

namespace ContDiffBump

section SpaceTimeNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure (ℝ × E)} {u : ℝ → E → ℝ} {t : ℝ}

/-- **Second differences of a spacetime mollification.** If `uncurry u` is locally integrable
and every slice `u s` with `|s - t| < ε` satisfies `u s (y + z) - 2 u s y + u s (y - z) ≤ B`
for `y ∈ ball x ε`, where `ε` is the outer radius of the bump `φ`, then the slice at time `t`
of the convolution of `(s, x) ↦ u s x` with the normalized bump satisfies the same second-
difference bound at `x` in direction `z`. -/
theorem curry_normed_convolution_sub_two_mul_add_le [μ.IsAddHaarMeasure]
    (φ : ContDiffBump (0 : ℝ × E)) (hu : LocallyIntegrable (uncurry u) μ) {x z : E} {B : ℝ}
    (h : ∀ s ∈ Ioo (t - φ.rOut) (t + φ.rOut), ∀ y ∈ ball x φ.rOut,
      u s (y + z) - 2 * u s y + u s (y - z) ≤ B) :
    curry (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) t (x + z) -
        2 * curry (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) t x +
        curry (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) t (x - z) ≤ B := by
  have hconv := φ.normed_convolution_sub_two_mul_add_le hu (x := (t, x)) (w := (0, z)) (B := B)
    fun ⟨s, w⟩ hq ↦ ?_
  · simpa only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, curry_apply] using hconv
  · rw [mem_ball, dist_zero_right] at hq
    have hs : t - s ∈ Ioo (t - φ.rOut) (t + φ.rOut) := by
      have := abs_lt.1 ((norm_fst_le (s, w)).trans_lt hq)
      constructor <;> linarith [this.1, this.2]
    have hy : x - w ∈ ball x φ.rOut := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact (norm_snd_le (s, w)).trans_lt hq
    simpa only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, uncurry_apply_pair,
      show x + z - w = x - w + z by abel, show x - z - w = x - w - z by abel] using
      h (t - s) hs (x - w) hy

/-- **Semiconcavity of a spacetime mollification.** If every slice `u s` with `|s - t| < ε` is
semiconcave with constant `c`, where `ε` is the outer radius of the bump `φ`, then so is the slice
at time `t` of the convolution of `(s, x) ↦ u s x` with the normalized bump. -/
theorem strongConcaveOn_curry_normed_convolution [μ.IsAddHaarMeasure]
    (φ : ContDiffBump (0 : ℝ × E)) (hu : LocallyIntegrable (uncurry u) μ) {c : ℝ}
    (h : ∀ s ∈ Ioo (t - φ.rOut) (t + φ.rOut), StrongConcaveOn univ (-c) (u s)) :
    StrongConcaveOn univ (-c) (curry (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) t) := by
  have hcont : Continuous (curry (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) t) :=
    ((φ.contDiff_normed_convolution hu (n := 0)).comp
      (contDiff_const.prodMk contDiff_id)).continuous
  rw [TauCeti.strongConcaveOn_neg_iff_forall_sub_two_mul_add_le convex_univ
    (hcont.lowerSemicontinuous.lowerSemicontinuousOn univ)]
  exact fun x z _ _ ↦ φ.curry_normed_convolution_sub_two_mul_add_le hu
    fun s hs y _ ↦ (h s hs).sub_two_mul_add_le (mem_univ _) (mem_univ _)

/-- **Spatial Hessian bound after spacetime mollification.** If `uncurry u` is locally integrable
and every slice `u s` with `|s - t| < ε` is semiconcave with constant `c`, where `ε` is the
outer radius of the bump `φ`, then the second derivative of the slice at time `t` of the
mollification of `u` satisfies `D²uᵋ (t, x) (v, v) ≤ c ‖v‖²`. -/
theorem fderiv_fderiv_curry_normed_convolution_le [μ.IsAddHaarMeasure]
    (φ : ContDiffBump (0 : ℝ × E)) (hu : LocallyIntegrable (uncurry u) μ) {c : ℝ}
    (h : ∀ s ∈ Ioo (t - φ.rOut) (t + φ.rOut), StrongConcaveOn univ (-c) (u s)) (x v : E) :
    fderiv ℝ (fderiv ℝ (curry (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) t)) x v v ≤
      c * ‖v‖ ^ 2 := by
  have hs : ContDiff ℝ 2 (curry (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) t) :=
    (φ.contDiff_normed_convolution hu).comp (contDiff_const.prodMk contDiff_id)
  simpa using (φ.strongConcaveOn_curry_normed_convolution hu h).fderiv_fderiv_self_le
    Filter.univ_mem (Filter.Eventually.of_forall fun y ↦ (hs.differentiable (by norm_num)) y)
    ((hs.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x) v

/-- **Lipschitz bound after spacetime mollification.** If every slice `u s` with `|s - t| < ε` is
`K`-Lipschitz, where `ε` is the outer radius of the bump `φ`, then the slice at time `t` of the
convolution of `(s, x) ↦ u s x` with the normalized bump is `K`-Lipschitz. -/
theorem lipschitzWith_curry_normed_convolution (φ : ContDiffBump (0 : ℝ × E))
    (hu : Continuous (uncurry u)) {K : ℝ≥0}
    (hK : ∀ s ∈ Ioo (t - φ.rOut) (t + φ.rOut), LipschitzWith K (u s)) :
    LipschitzWith K (curry (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [curry_apply]
  refine φ.dist_normed_convolution_le_of_dist_sub_le hu fun ⟨s, w⟩ hq ↦ ?_
  rw [mem_ball, dist_zero_right] at hq
  have hs : t - s ∈ Ioo (t - φ.rOut) (t + φ.rOut) := by
    have := abs_lt.1 ((norm_fst_le (s, w)).trans_lt hq)
    constructor <;> linarith [this.1, this.2]
  simpa only [Prod.mk_sub_mk, uncurry_apply_pair, dist_sub_right] using
    (hK (t - s) hs).dist_le_mul (x - w) (y - w)

end SpaceTimeNormed

section SpaceTimeInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure (ℝ × E)} {u : ℝ → E → ℝ} {t : ℝ}

/-- **Gradient bound after spacetime mollification.** If every slice `u s` with `|s - t| < ε` is
`K`-Lipschitz, where `ε` is the outer radius of the bump `φ`, then the gradient of the slice at
time `t` of the convolution of `(s, x) ↦ u s x` with the normalized bump has norm at most `K`. -/
theorem norm_gradient_curry_normed_convolution_le (φ : ContDiffBump (0 : ℝ × E))
    (hu : Continuous (uncurry u)) {K : ℝ≥0}
    (hK : ∀ s ∈ Ioo (t - φ.rOut) (t + φ.rOut), LipschitzWith K (u s)) (x : E) :
    ‖gradient (curry (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) t) x‖ ≤ K := by
  simpa only [gradient, LinearIsometryEquiv.norm_map] using
    norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (φ.lipschitzWith_curry_normed_convolution hu hK)

end SpaceTimeInnerProduct

section SpaceTimeConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The gradient of a slice `x ↦ F (t, x)` of a function differentiable at `(t, x)`, expanded in
an orthonormal basis of `E` through the derivative of `F` in the spatial directions. -/
private theorem gradient_curry_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {F : ℝ × E → ℝ} {p : ℝ × E} (hF : DifferentiableAt ℝ F p) :
    gradient (curry F p.1) p.2 = ∑ j, fderiv ℝ F p (0, b j) • b j := by
  rw [← b.sum_repr' (gradient (curry F p.1) p.2)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (b j) • b j) hF.hasFDerivAt_slice_snd.fderiv

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure (ℝ × E)} [μ.IsAddHaarMeasure]
  {u : ℝ → E → ℝ}

/-- **Spatial gradients of spacetime mollifications converge almost everywhere.** If `uncurry u`
is Lipschitz and the bumps `φ i` on `ℝ × E` shrink with bounded eccentricity, then for almost
every `(t, x)` the gradients at `x` of the slices at time `t` of the mollifications of `u` tend to
the gradient of `u t` at `x`. -/
theorem _root_.LipschitzWith.ae_tendsto_gradient_curry_normed_convolution {K : ℝ≥0}
    (hu : LipschitzWith K (uncurry u)) {ι : Type*} {l : Filter ι} {φ : ι → ContDiffBump (0 : ℝ × E)}
    {A : ℝ} (hφ : Filter.Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0))
    (hφA : ∀ᶠ i in l, (φ i).rOut ≤ A * (φ i).rIn) :
    ∀ᵐ p ∂μ, Filter.Tendsto
      (fun i ↦ gradient (curry ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) p.1) p.2) l
      (𝓝 (gradient (u p.1) p.2)) := by
  let b := stdOrthonormalBasis ℝ E
  filter_upwards [ae_all_iff.2 fun j ↦
      hu.ae_tendsto_fderiv_normed_convolution_apply (μ := μ) hφ hφA ((0 : ℝ), b j),
    hu.ae_differentiableAt (μ := μ)] with p hp hd
  have hconv (i : ι) : DifferentiableAt ℝ ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) p :=
    ((φ i).contDiff_normed_convolution (n := 1) hu.continuous.locallyIntegrable).differentiable
      one_ne_zero p
  simp only [gradient_curry_eq_sum b (hconv _)]
  rw [show u p.1 = curry (uncurry u) p.1 from rfl, gradient_curry_eq_sum b hd]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  rw [← hd.lineDeriv_eq_fderiv]
  exact (hp j).smul_const (b j)

end SpaceTimeConvergence

end ContDiffBump
