/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convex.Semiconcave.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Spacetime mollification of semiconcave functions

Let `u : ℝ → E → ℝ` be continuous on `ℝ × E`, and let `uᵋ = ρ ⋆ u` be its convolution with a
normalized smooth bump `ρ` on `ℝ × E` of radius `ε`. The value `uᵋ (t, x)` averages `u` over the
ball of radius `ε` about `(t, x)`, so the space slices `uᵋ (t, ·)` inherit one-sided bounds on the
second differences and the Lipschitz constant of the slices `u s`, `|s - t| < ε`.

For the weak solutions of the Hamilton–Jacobi equation, `u s` is semiconcave with constant
`C (1 + s⁻¹)`, `C ≥ 0`. For `t > 2 ε` the times sampled by the kernel satisfy `s > t / 2`, so the
slice `uᵋ (t, ·)` is semiconcave with constant `2 C (1 + t⁻¹)`, and its second derivative is at
most `2 C (1 + t⁻¹)`. These are the estimates (41) and (43) in Evans's proof of the uniqueness of
semiconcave weak solutions, which bound the gradient and the spatial Hessian of the mollified
solutions uniformly in `ε`.

## Main statements

* `TauCeti.sub_two_mul_add_le_normed_convolution`: second differences of the slices of `u` near
  time `t` bound those of the slice `uᵋ (t, ·)`.
* `TauCeti.strongConcaveOn_normed_convolution`: a common semiconcavity constant of the slices of
  `u` near time `t` is one of `uᵋ (t, ·)`.
* `TauCeti.strongConcaveOn_normed_convolution_of_mul_one_add_inv`: Evans's constant
  `2 C (1 + t⁻¹)` for `t > 2 ε`.
* `TauCeti.fderiv_fderiv_normed_convolution_le`: the spatial Hessian bound (43).
* `TauCeti.lipschitzWith_normed_convolution` and `TauCeti.norm_gradient_normed_convolution_le`:
  the Lipschitz constant of `u` near time `t` bounds that of `uᵋ (t, ·)` and its gradient (41).

## Provenance

Adapted from `HamiltonJacobi.Weak.semiconcavity_factor_le`,
`second_difference_convolution_spatial_le`, `hessian_convolution_spatial_le`,
`lipschitzWith_convolution_spatial` and `norm_gradient_convolution_spatial_le` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Hyperbolic/HamiltonJacobi/Weak/Mollification.lean`, and
`PDE.Analysis.second_difference_convolution_le` from
`PDE/Analysis/Convolution/SecondDifference.lean`, Apache-2.0. Here the functions are families
`u : ℝ → E → ℝ`, time comes first, semiconcavity is `StrongConcaveOn univ (-C)` and is assumed
only for the times the kernel samples, and the Hessian and Lipschitz bounds use Tau Ceti's lemmas
on strongly concave functions and on normalized-bump convolutions.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §3.3.3(b), proof of Theorem 7, step 3, (41) and (43).
-/

public section

noncomputable section

open Set Function MeasureTheory Metric ContinuousLinearMap
open scoped Convolution NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure (ℝ × E)} [μ.IsAddHaarMeasure]
  {u : ℝ → E → ℝ} {t : ℝ}

/-- A point of the support of a bump on `ℝ × E` has time coordinate of size less than the outer
radius. -/
private theorem abs_fst_lt_of_mem_support_normed (φ : ContDiffBump (0 : ℝ × E)) {q : ℝ × E}
    (hq : q ∈ support (φ.normed μ)) : |q.1| < φ.rOut := by
  rw [φ.support_normed_eq, mem_ball, dist_zero_right] at hq
  exact (norm_fst_le q).trans_lt hq

/-- **Second differences of a spacetime mollification.** If every slice `u s` with
`|s - t| < ε` has second differences `u s (x + z) - 2 u s x + u s (x - z) ≤ c ‖z‖ ^ 2`, where `ε`
is the outer radius of the bump `φ`, then so does the slice at time `t` of the convolution of
`(s, x) ↦ u s x` with the normalized bump. -/
theorem sub_two_mul_add_le_normed_convolution (φ : ContDiffBump (0 : ℝ × E))
    (hu : Continuous (uncurry u)) {c : ℝ}
    (h : ∀ s ∈ Ioo (t - φ.rOut) (t + φ.rOut), ∀ x z,
      u s (x + z) - 2 * u s x + u s (x - z) ≤ c * ‖z‖ ^ 2) (x z : E) :
    (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) (t, x + z) -
        2 * (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) (t, x) +
        (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) (t, x - z) ≤ c * ‖z‖ ^ 2 := by
  set ρ := φ.normed μ
  have hρi : Integrable ρ μ := φ.integrable_normed
  have hint (p : ℝ × E) : Integrable (fun q ↦ ρ q * uncurry u (p - q)) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) hρi.locallyIntegrable hu p
  have hdiff : Integrable (fun q ↦ ρ q * uncurry u ((t, x + z) - q) -
      2 * (ρ q * uncurry u ((t, x) - q))) μ :=
    (hint _).sub ((hint _).const_mul 2)
  simp only [convolution_def, lsmul_apply, smul_eq_mul]
  rw [← integral_const_mul, ← integral_sub (hint _) ((hint _).const_mul 2),
    ← integral_add hdiff (hint _)]
  calc
    _ ≤ ∫ q, ρ q * (c * ‖z‖ ^ 2) ∂μ := by
      refine integral_mono (hdiff.add (hint _)) (hρi.mul_const _) fun ⟨s, y⟩ ↦ ?_
      by_cases hq : ρ (s, y) = 0
      · simp [hq]
      have hs := abs_fst_lt_of_mem_support_normed φ hq
      rw [abs_lt] at hs
      have h' := mul_le_mul_of_nonneg_left
        (h (t - s) ⟨by linarith, by linarith⟩ (x - y) z) (φ.nonneg_normed (μ := μ) (s, y))
      simp only [Prod.mk_sub_mk, uncurry_apply_pair,
        show x + z - y = x - y + z by abel, show x - z - y = x - y - z by abel]
      linarith
    _ = c * ‖z‖ ^ 2 := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- The space slices of a spacetime mollification are smooth. -/
private theorem contDiff_normed_convolution_apply (φ : ContDiffBump (0 : ℝ × E))
    (hu : Continuous (uncurry u)) {n : ℕ∞} :
    ContDiff ℝ n fun y ↦ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) (t, y) :=
  (φ.contDiff_normed_convolution hu.locallyIntegrable).comp (contDiff_const.prodMk contDiff_id)

/-- **Semiconcavity of a spacetime mollification.** If every slice `u s` with `|s - t| < ε` is
semiconcave with constant `c`, where `ε` is the outer radius of the bump `φ`, then so is the slice
at time `t` of the convolution of `(s, x) ↦ u s x` with the normalized bump. -/
theorem strongConcaveOn_normed_convolution (φ : ContDiffBump (0 : ℝ × E))
    (hu : Continuous (uncurry u)) {c : ℝ}
    (h : ∀ s ∈ Ioo (t - φ.rOut) (t + φ.rOut), StrongConcaveOn univ (-c) (u s)) :
    StrongConcaveOn univ (-c) fun y ↦ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) (t, y) := by
  rw [strongConcaveOn_neg_iff_forall_sub_two_mul_add_le convex_univ
    ((contDiff_normed_convolution_apply (μ := μ) φ hu (n := 0)).continuous.lowerSemicontinuous
      |>.lowerSemicontinuousOn univ)]
  exact fun x z _ _ ↦ sub_two_mul_add_le_normed_convolution φ hu
    (fun s hs x z ↦ (h s hs).sub_two_mul_add_le (mem_univ _) (mem_univ _)) x z

/-- For `|s| < ε` and `t > 2 ε`, the constant `C (1 + (t - s)⁻¹)` is at most `2 C (1 + t⁻¹)`. -/
private theorem mul_one_add_inv_sub_le {C s ε : ℝ} (hC : 0 ≤ C) (ht : 2 * ε < t) (hs : |s| < ε) :
    C * (1 + (t - s)⁻¹) ≤ 2 * C * (1 + t⁻¹) := by
  rw [abs_lt] at hs
  have ht₀ : 0 < t := by linarith
  have hinv : (t - s)⁻¹ ≤ 2 * t⁻¹ := by
    rw [inv_le_comm₀ (by linarith) (by positivity), mul_inv, inv_inv]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hinv hC, inv_pos.2 ht₀]

/-- **Evans's semiconcavity constant after mollification.** Let `C ≥ 0` and `t > 2 ε`, where `ε` is
the outer radius of the bump `φ`. If every slice `u s` with `|s - t| < ε` is semiconcave with
constant `C (1 + s⁻¹)`, then the slice at time `t` of the mollification of `u` is semiconcave with
constant `2 C (1 + t⁻¹)`. -/
theorem strongConcaveOn_normed_convolution_of_mul_one_add_inv (φ : ContDiffBump (0 : ℝ × E))
    (hu : Continuous (uncurry u)) {C : ℝ} (hC : 0 ≤ C) (ht : 2 * φ.rOut < t)
    (h : ∀ s ∈ Ioo (t - φ.rOut) (t + φ.rOut), StrongConcaveOn univ (-(C * (1 + s⁻¹))) (u s)) :
    StrongConcaveOn univ (-(2 * C * (1 + t⁻¹)))
      fun y ↦ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) (t, y) := by
  refine strongConcaveOn_normed_convolution φ hu fun s hs ↦ (h s hs).mono (neg_le_neg ?_)
  have hs' : |t - s| < φ.rOut := by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
  simpa using mul_one_add_inv_sub_le hC ht hs'

/-- **The spatial Hessian bound (43) of Evans.** Under the hypotheses of
`TauCeti.strongConcaveOn_normed_convolution_of_mul_one_add_inv`, the second derivative of the
slice at time `t` of the mollification of `u` satisfies `D²uᵋ (t, x) (v, v) ≤ 2 C (1 + t⁻¹) ‖v‖²`.
-/
theorem fderiv_fderiv_normed_convolution_le (φ : ContDiffBump (0 : ℝ × E))
    (hu : Continuous (uncurry u)) {C : ℝ} (hC : 0 ≤ C) (ht : 2 * φ.rOut < t)
    (h : ∀ s ∈ Ioo (t - φ.rOut) (t + φ.rOut), StrongConcaveOn univ (-(C * (1 + s⁻¹))) (u s))
    (x v : E) :
    fderiv ℝ (fderiv ℝ fun y ↦ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) (t, y)) x v v ≤
      2 * C * (1 + t⁻¹) * ‖v‖ ^ 2 := by
  have hs : ContDiff ℝ 2 fun y ↦ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) (t, y) :=
    contDiff_normed_convolution_apply φ hu
  simpa using (strongConcaveOn_normed_convolution_of_mul_one_add_inv φ hu hC ht h)
    |>.fderiv_fderiv_self_le Filter.univ_mem (Filter.Eventually.of_forall fun y ↦
      (hs.differentiable (by norm_num)) y)
      ((hs.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x) v

omit [μ.IsAddHaarMeasure] in
/-- **Lipschitz bound after mollification.** If `(s, x) ↦ u s x` is `K`-Lipschitz on the times
`|s - t| < ε`, where `ε` is the outer radius of the bump `φ`, then the slice at time `t` of its
mollification is `K`-Lipschitz. -/
theorem lipschitzWith_normed_convolution (φ : ContDiffBump (0 : ℝ × E))
    (hu : Continuous (uncurry u)) {K : ℝ≥0}
    (hK : LipschitzOnWith K (uncurry u) (Ioo (t - φ.rOut) (t + φ.rOut) ×ˢ univ)) :
    LipschitzWith K fun y ↦ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) (t, y) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  refine ContDiffBump.dist_normed_convolution_le_of_dist_sub_le hu φ fun q hq ↦ ?_
  rw [mem_ball, dist_zero_right] at hq
  have hs : t - q.1 ∈ Ioo (t - φ.rOut) (t + φ.rOut) := by
    have := abs_lt.1 ((norm_fst_le q).trans_lt hq)
    constructor <;> linarith [this.1, this.2]
  have h := hK.dist_le_mul ((t, x) - q) ⟨hs, mem_univ _⟩ ((t, y) - q) ⟨hs, mem_univ _⟩
  simpa [Prod.dist_eq, dist_sub_right] using h

omit [μ.IsAddHaarMeasure] in
/-- **The gradient bound (41) of Evans.** If `(s, x) ↦ u s x` is `K`-Lipschitz on the times
`|s - t| < ε`, where `ε` is the outer radius of the bump `φ`, then the gradient of the slice at
time `t` of its mollification has norm at most `K`. -/
theorem norm_gradient_normed_convolution_le (φ : ContDiffBump (0 : ℝ × E))
    (hu : Continuous (uncurry u)) {K : ℝ≥0}
    (hK : LipschitzOnWith K (uncurry u) (Ioo (t - φ.rOut) (t + φ.rOut) ×ˢ univ)) (x : E) :
    ‖gradient (fun y ↦ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) (t, y)) x‖ ≤ K := by
  simpa only [gradient, LinearIsometryEquiv.norm_map] using
    norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (lipschitzWith_normed_convolution φ hu hK)

end TauCeti
