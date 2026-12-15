/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.ShellPotential

/-!
# Gauss's law for the Newtonian potential on spheres

Let `Gₙ = TauCeti.newtonianKernel n` be the Newtonian kernel of `ℝⁿ`, `n ≥ 3`, let `σ` be the
surface measure `volume.toSphere` on the unit sphere `S`, and let `u = Gₙ ⋆ ρ` be the Newtonian
potential of a density `ρ`. **Gauss's law** says that the outward flux of the gradient of `u`
through a sphere is minus the mass the sphere encloses: for `ρ` of class `C¹` with compact
support, every centre `c` and every radius `R > 0`,

`R^(n - 1) ∫_S Du(c + R θ) θ dσ(θ) = -∫_{ball c R} ρ`.

The sphere may meet the support of `ρ`. For a unit point mass at the centre in place of `ρ` this
is the flux identity `TauCeti.integral_fderiv_newtonianKernel_sub_sphere_normal`.

## The argument

The spherical mean `m(R) = ∫_S u(c + R θ) dσ(θ)` of the potential is computed by Fubini's theorem
and Newton's shell theorem (`TauCeti.integral_newtonianKernel_sub_smul_sphere`): the shell of
radius `R` about `c` sees the point `y` as `max(‖y - c‖, R)^(2 - n) / (n - 2)`, so

`m(R) = (n - 2)⁻¹ ∫ max(‖y - c‖, R)^(2 - n) ρ(y) dy`

for every integrable `ρ`. The integrand is Lipschitz in `R` away from `0`, and differentiable in
`R` off the sphere `‖y - c‖ = R`, which is Lebesgue-null, with derivative `(2 - n) R^(1 - n) ρ(y)`
inside the ball and `0` outside. Differentiating under the integral sign gives
`m'(R) = -R^(1 - n) ∫_{ball c R} ρ`, for every integrable `ρ`. When `ρ` is `C¹` with compact
support, `u` is `C¹`, and differentiating `m` under the integral over the sphere gives
`m'(R) = ∫_S Du(c + R θ) θ dσ(θ)`.

## Main declarations

* `ContDiff.hasDerivAt_integral_toSphere_add_smul`: the radial derivative of the sphere integrals
  of a `C¹` function.
* `TauCeti.hasDerivAt_integral_max_norm_sub_rpow_smul`: the radial derivative of
  `r ↦ ∫ max(‖y - c‖, r)^p ρ(y) dy` for `p ≤ 0`.
* `TauCeti.integral_toSphere_newtonianKernel_convolution_add_smul`: the spherical mean of the
  Newtonian potential of an integrable density.
* `TauCeti.hasDerivAt_integral_toSphere_newtonianKernel_convolution_add_smul`: Gauss's law in
  integrated form, `m'(R) = -R^(1 - n) ∫_{ball c R} ρ`, for integrable `ρ`.
* `TauCeti.flux_newtonianKernel_convolution_sphere`: Gauss's law on spheres.

## References

* O. D. Kellogg, *Foundations of Potential Theory*, Springer, 1929, Ch. II, Section 7,
  pp. 42-43 (Gauss's theorem).
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped Convolution

section SphereIntegral

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **The radial derivative of sphere integrals.** For `u` of class `C¹`, the integral of `u` over
the sphere of radius `r` about `c`, parametrized by the unit sphere with the surface measure
`μ.toSphere`, has derivative `∫_S Du(c + R θ) θ dθ` in `r` at every `R`. -/
theorem ContDiff.hasDerivAt_integral_toSphere_add_smul {u : E → F} (hu : ContDiff ℝ 1 u)
    (c : E) (R : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∫ θ : sphere (0 : E) 1, u (c + r • (θ : E)) ∂μ.toSphere)
      (∫ θ : sphere (0 : E) 1, fderiv ℝ u (c + R • (θ : E)) θ ∂μ.toSphere) R := by
  have hu' : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_closedBall c (|R| + 1)).exists_bound_of_continuousOn
    hu'.continuousOn
  have hmem : ∀ r ∈ ball R 1, ∀ θ : sphere (0 : E) 1, c + r • (θ : E) ∈ closedBall c (|R| + 1) :=
    fun r hr θ ↦ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere θ,
        mul_one, Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub r R, Real.dist_eq r R ▸ mem_ball.1 hr]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C)
    (F' := fun r (θ : sphere (0 : E) 1) ↦ fderiv ℝ u (c + r • (θ : E)) θ) (ball_mem_nhds R one_pos)
    (Eventually.of_forall fun r ↦ (hu.continuous.comp (by fun_prop)).aestronglyMeasurable)
    ((hu.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hu'.comp (f := fun θ : sphere (0 : E) 1 ↦ c + R • (θ : E)) (by fun_prop)).clm_apply
      (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun θ r hr ↦ ?_) (integrable_const C)
    (ae_of_all _ fun θ r _ ↦ ?_)).2
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_eq_of_mem_sphere θ, mul_one]
    exact hC _ (hmem r hr θ)
  · simpa [Function.comp_def] using
      ((hu.differentiable one_ne_zero (c + r • (θ : E))).hasFDerivAt.comp_hasDerivAt r
        (((hasDerivAt_id r).smul_const (θ : E)).const_add c))

end SphereIntegral

namespace TauCeti

section Truncated

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- For `p ≤ 0` and `0 < a`, the truncated power `r ↦ max s r ^ p` is Lipschitz on `(a, ∞)` with
constant `|p| a^(p - 1)`. -/
private theorem abs_max_rpow_sub_max_rpow_le {p a s r₁ r₂ : ℝ} (hp : p ≤ 0) (ha : 0 < a)
    (hr₁ : a < r₁) (hr₂ : a < r₂) :
    |max s r₁ ^ p - max s r₂ ^ p| ≤ |p| * a ^ (p - 1) * |r₁ - r₂| := by
  have hlip : LipschitzOnWith (Real.nnabs (|p| * a ^ (p - 1))) (fun t : ℝ ↦ t ^ p) (Ici a) := by
    refine (convex_Ici a).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le ht).ne')).hasDerivWithinAt)
      fun t ht ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (ha.trans_le ht).le _),
      abs_of_nonneg (mul_nonneg (abs_nonneg p) (Real.rpow_nonneg ha.le _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha ht (by linarith))
      (abs_nonneg p)
  have hm : ∀ {r}, a < r → max s r ∈ Ici a := fun hr ↦ (hr.le.trans (le_max_right _ _))
  have h := hlip.dist_le_mul _ (hm hr₁) _ (hm hr₂)
  rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs,
    abs_of_nonneg (mul_nonneg (abs_nonneg p) (Real.rpow_nonneg ha.le _))] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg p)
    (Real.rpow_nonneg ha.le _)))
  rw [max_comm s r₁, max_comm s r₂]
  exact abs_max_sub_max_le_abs r₁ r₂ s

/-- **The radial derivative of a truncated potential.** For `p ≤ 0`, `ρ` integrable and `R > 0`,
the map `r ↦ ∫ max(‖y - c‖, r)^p ρ(y) dy` has derivative `p R^(p - 1) ∫_{ball c R} ρ` at `R`.
For `p = 2 - n` this is the radial derivative of the spherical mean of the Newtonian potential,
`TauCeti.integral_toSphere_newtonianKernel_convolution_add_smul`. -/
theorem hasDerivAt_integral_max_norm_sub_rpow_smul {p : ℝ} (hp : p ≤ 0) {ρ : E → F}
    (hρ : Integrable ρ μ) (c : E) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (fun r : ℝ ↦ ∫ y, max ‖y - c‖ r ^ p • ρ y ∂μ)
      ((p * R ^ (p - 1)) • ∫ y in ball c R, ρ y ∂μ) R := by
  have hR2 : 0 < R / 2 := half_pos hR
  have hφ : ∀ r : ℝ, Measurable fun y : E ↦ max ‖y - c‖ r ^ p := fun r ↦
    ((continuous_norm.comp (continuous_id.sub continuous_const)).max
      continuous_const).measurable.pow_const p
  have hmeas : ∀ r : ℝ, AEStronglyMeasurable (fun y ↦ max ‖y - c‖ r ^ p • ρ y) μ := fun r ↦
    (hφ r).aestronglyMeasurable.smul hρ.aestronglyMeasurable
  have hdiff : ∀ y, ‖y - c‖ ≠ R → HasDerivAt (fun r : ℝ ↦ max ‖y - c‖ r ^ p • ρ y)
      ((ball c R).indicator (fun y ↦ (p * R ^ (p - 1)) • ρ y) y) R := fun y hy ↦ by
    rcases hy.lt_or_gt with hlt | hgt
    · rw [indicator_of_mem (mem_ball_iff_norm.2 hlt)]
      refine ((Real.hasDerivAt_rpow_const (Or.inl hR.ne')).smul_const (ρ y)).congr_of_eventuallyEq
        ?_
      filter_upwards [lt_mem_nhds hlt] with r hr
      rw [max_eq_right hr.le]
    · rw [indicator_of_notMem (fun h ↦ (mem_ball_iff_norm.1 h).not_gt hgt)]
      refine (hasDerivAt_const R (‖y - c‖ ^ p • ρ y)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hgt] with r hr
      rw [max_eq_left hr.le]
  have hnull : ∀ᵐ y ∂μ, ‖y - c‖ ≠ R := by
    filter_upwards [compl_mem_ae_iff.2 (Measure.addHaar_sphere_of_ne_zero μ c hR.ne')] with y hy
    exact fun h ↦ hy (mem_sphere_iff_norm.2 h)
  have hint : Integrable (fun y ↦ max ‖y - c‖ R ^ p • ρ y) μ := by
    refine hρ.bdd_smul (R ^ p) (hφ R).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hR.le.trans (le_max_right _ _)) _)]
    exact Real.rpow_le_rpow_of_nonpos hR (le_max_right _ _) hp
  have hK : 0 ≤ |p| * (R / 2) ^ (p - 1) := mul_nonneg (abs_nonneg p) (Real.rpow_nonneg hR2.le _)
  have key := (hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ)
    (F := fun r y ↦ max ‖y - c‖ r ^ p • ρ y)
    (F' := (ball c R).indicator fun y ↦ (p * R ^ (p - 1)) • ρ y)
    (bound := fun y ↦ |p| * (R / 2) ^ (p - 1) * ‖ρ y‖)
    (Ioi_mem_nhds (half_lt_self hR)) (Eventually.of_forall hmeas) hint
    ((hρ.aestronglyMeasurable.const_smul _).indicator measurableSet_ball)
    (ae_of_all _ fun y ↦ LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ ↦ ?_)
    (hρ.norm.const_mul _) (hnull.mono hdiff)).2
  · rwa [integral_indicator measurableSet_ball, integral_smul] at key
  calc dist (max ‖y - c‖ r₁ ^ p • ρ y) (max ‖y - c‖ r₂ ^ p • ρ y)
      = |max ‖y - c‖ r₁ ^ p - max ‖y - c‖ r₂ ^ p| * ‖ρ y‖ := by
        rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ |p| * (R / 2) ^ (p - 1) * |r₁ - r₂| * ‖ρ y‖ :=
        mul_le_mul_of_nonneg_right (abs_max_rpow_sub_max_rpow_le hp hR2 hr₁ hr₂) (norm_nonneg _)
    _ = _ := by
        rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg hK (norm_nonneg _)), Real.dist_eq]
        ring

end Truncated

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The kernel of the shell of radius `R` about `c`, seen from `y`, is the shell kernel of radius
`R` about the origin seen from `y - c`. -/
private theorem newtonianKernel_add_smul_sub (c y θ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    newtonianKernel n (c + R • θ - y) = newtonianKernel n (y - c - R • θ) :=
  newtonianKernel_eq_of_norm_eq n <| by rw [← norm_neg]; congr 1; abel

/-- At the centre, the spherical mean of the Newtonian potential is `σ(S) (Gₙ ⋆ ρ)(c)`, which is
`(n - 2)⁻¹ ∫ ‖y - c‖^(2 - n) ρ(y) dy`. Both sides are Bochner integrals of the same function up to
a constant factor, so no integrability is needed. -/
private theorem integral_toSphere_newtonianKernel_convolution_add_zero_smul [CompleteSpace F]
    (ρ : EuclideanSpace ℝ (Fin n) → F) (c : EuclideanSpace ℝ (Fin n)) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (newtonianKernel n ⋆ ρ) (c + (0 : ℝ) • (θ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere =
      ((n : ℝ) - 2)⁻¹ • ∫ y, max ‖y - c‖ 0 ^ (2 - (n : ℝ)) • ρ y := by
  simp_rw [zero_smul, add_zero, integral_const, convolution_lsmul_swap, ← integral_smul,
    smul_smul, toSphere_real_univ_mul_newtonianKernel, max_eq_left (norm_nonneg _),
    norm_sub_rev c, div_eq_inv_mul]

/-- **The spherical mean of the Newtonian potential.** For `n ≥ 3`, `ρ` integrable and `R ≥ 0`,
the integral of the Newtonian potential `Gₙ ⋆ ρ` over the sphere of radius `R` about `c`,
parametrized by the unit sphere with its surface measure, is
`(n - 2)⁻¹ ∫ max(‖y - c‖, R)^(2 - n) ρ(y) dy`: by Newton's shell theorem, the mass inside the
sphere contributes as if it were at the centre, and the mass outside as if it were spread over
the sphere through it. -/
theorem integral_toSphere_newtonianKernel_convolution_add_smul (hn : 3 ≤ n)
    {ρ : EuclideanSpace ℝ (Fin n) → F} (hρ : Integrable ρ) (c : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 ≤ R) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (newtonianKernel n ⋆ ρ) (c + R • (θ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere =
      ((n : ℝ) - 2)⁻¹ • ∫ y, max ‖y - c‖ R ^ (2 - (n : ℝ)) • ρ y := by
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF]
  rcases hR.eq_or_lt with rfl | hR
  · exact integral_toSphere_newtonianKernel_convolution_add_zero_smul ρ c
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- Newton's shell theorem for the sphere of radius `R` about `c`.
  have hshell : ∀ y, ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      newtonianKernel n (c + R • (θ : EuclideanSpace ℝ (Fin n)) - y) ∂volume.toSphere =
        max ‖y - c‖ R ^ (2 - (n : ℝ)) / ((n : ℝ) - 2) := fun y ↦ by
    simp_rw [newtonianKernel_add_smul_sub]
    exact integral_newtonianKernel_sub_smul_sphere (by omega) (y - c) hR.le
  -- The double integral converges absolutely, the shell bounding the kernel by `R^(2 - n)`.
  have hint : Integrable (Function.uncurry fun (θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) y ↦
      newtonianKernel n (c + R • (θ : EuclideanSpace ℝ (Fin n)) - y) • ρ y)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod volume) := by
    refine (integrable_prod_iff' ?_).2 ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
    · exact ((measurable_newtonianKernel n).comp (by fun_prop)).aestronglyMeasurable.smul
        hρ.aestronglyMeasurable.comp_snd
    · simp_rw [Function.uncurry_apply_pair, newtonianKernel_add_smul_sub]
      exact (integrable_toSphere_newtonianKernel_sub_smul (y - c) hR.le).smul_const (ρ y)
    · have hnorm : ∀ y, ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖newtonianKernel n (c + R • (θ : EuclideanSpace ℝ (Fin n)) - y) • ρ y‖
            ∂volume.toSphere = max ‖y - c‖ R ^ (2 - (n : ℝ)) / ((n : ℝ) - 2) * ‖ρ y‖ :=
        fun y ↦ by
          simp_rw [norm_smul, Real.norm_of_nonneg (newtonianKernel_nonneg n hn _)]
          rw [integral_mul_const, hshell]
      simp_rw [Function.uncurry_apply_pair, hnorm]
      refine hρ.norm.bdd_mul (c := R ^ (2 - (n : ℝ)) / ((n : ℝ) - 2))
        ((((continuous_norm.comp (continuous_id.sub continuous_const)).max
          continuous_const).measurable.pow_const _).div_const _).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      have hmax : 0 < max ‖y - c‖ R := hR.trans_le (le_max_right _ _)
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hmax.le _) hn2.le)]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hR (le_max_right _ _) (by linarith)) hn2.le
  simp_rw [convolution_lsmul_swap]
  rw [integral_integral_swap hint]
  simp_rw [integral_smul_const, hshell, div_eq_inv_mul, mul_smul]
  rw [integral_smul]

/-- **Gauss's law, integrated form.** For `n ≥ 3`, `ρ` integrable and `R > 0`, the spherical mean
`m(r) = ∫_S (Gₙ ⋆ ρ)(c + r θ) dσ(θ)` of the Newtonian potential has derivative
`-R^(1 - n) ∫_{ball c R} ρ` at `R`. -/
theorem hasDerivAt_integral_toSphere_newtonianKernel_convolution_add_smul (hn : 3 ≤ n)
    {ρ : EuclideanSpace ℝ (Fin n) → F} (hρ : Integrable ρ) (c : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 < R) :
    HasDerivAt (fun r : ℝ ↦ ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (newtonianKernel n ⋆ ρ) (c + r • (θ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere)
      (-(R ^ (1 - (n : ℝ)) • ∫ y in ball c R, ρ y)) R := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have h := (hasDerivAt_integral_max_norm_sub_rpow_smul (p := 2 - (n : ℝ)) (by linarith) hρ c
    hR).const_smul ((n : ℝ) - 2)⁻¹
  rw [smul_smul, show 2 - (n : ℝ) - 1 = 1 - n by ring,
    show ((n : ℝ) - 2)⁻¹ * ((2 - n) * R ^ (1 - (n : ℝ))) = -R ^ (1 - (n : ℝ)) by
      field_simp; ring, neg_smul] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hR] with r hr
  exact integral_toSphere_newtonianKernel_convolution_add_smul hn hρ c hr.le

/-- **Gauss's law on spheres.** For `n ≥ 3` and `ρ` of class `C¹` with compact support, the
outward flux of the gradient of the Newtonian potential `u = Gₙ ⋆ ρ` through the sphere of
radius `R > 0` about `c` is minus the mass inside it:
`R^(n - 1) ∫_S Du(c + R θ) θ dσ(θ) = -∫_{ball c R} ρ`, where `σ` is the surface measure of the
unit sphere. The sphere may meet the support of `ρ`. -/
theorem flux_newtonianKernel_convolution_sphere (hn : 3 ≤ n)
    {ρ : EuclideanSpace ℝ (Fin n) → F} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ)
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    R ^ ((n : ℝ) - 1) • ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        fderiv ℝ (newtonianKernel n ⋆ ρ) (c + R • (θ : EuclideanSpace ℝ (Fin n))) θ
          ∂volume.toSphere = -∫ y in ball c R, ρ y := by
  have h := ((contDiff_newtonianKernel_convolution hρ hc).hasDerivAt_integral_toSphere_add_smul
    (μ := volume) c R).unique (hasDerivAt_integral_toSphere_newtonianKernel_convolution_add_smul hn
      (hρ.continuous.integrable_of_hasCompactSupport hc) c hR)
  rw [h, smul_neg, smul_smul, ← Real.rpow_add hR, show (n : ℝ) - 1 + (1 - n) = 0 by ring,
    Real.rpow_zero, one_smul]

end TauCeti
