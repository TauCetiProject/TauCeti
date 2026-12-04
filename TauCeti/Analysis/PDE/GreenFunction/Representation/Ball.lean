/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Ball
public import TauCeti.Analysis.PDE.GreenFunction.Representation.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DirichletBall
public import TauCeti.Analysis.PDE.TorsionFunction.Ball
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.BallPotential
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.TorsionFunction.WeakSolution
import TauCeti.MeasureTheory.Integral.Kernel.Potential
import TauCeti.Topology.Algebra.Support

/-!
# Green's representation formula on the unit ball

Let `B` be the unit ball of `ℝⁿ`, `n = 1` or `n ≥ 3`, and let `G = TauCeti.ballGreenKernel n` be
its Dirichlet Green kernel, `G(x, y) = Φ(y - x) - φ(x, y)`, with `Φ` the Newtonian kernel and `φ`
the reflected corrector `TauCeti.ballGreenCorrector`. This file proves that the Green kernel
inverts the Dirichlet Laplacian on `B`: the weak solution `u ∈ H¹₀(B)` of `-Δu = f` in `B`,
`u = 0` on `∂B`, is

`u(x) = ∫_B G(x, y) f(y) dy`

for almost every `x ∈ B`, for every `f ∈ L²(B)`
(`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_setIntegral_ballGreenKernel_mul`).

## Smooth data

For `f` continuous with `tsupport f ⊆ B`, the corrector term `h(x) = ∫ φ(x, y) f(y) dy` is
harmonic in `B` (`TauCeti.harmonicOnNhd_integral_ballGreenCorrector_mul`) and continuous on the
closed ball, and on the unit sphere it equals the Newtonian potential
`Φ ⋆ f`, because `φ(x, ·) = Φ(· - x)` for `‖x‖ = 1`. So `h` is the harmonic function with
boundary values `Φ ⋆ f`, and on the closed ball

`∫ G(x, y) f(y) dy = (Φ ⋆ f)(x) - h(x)`

(`TauCeti.integral_ballGreenKernel_mul_eq_sub`): the Green potential is the Newtonian potential
corrected by the harmonic extension of its own trace on the sphere. Harmonicity of `h` comes from
differentiating under the integral sign over the compact set `tsupport f`: the corrector is
jointly smooth off `‖x‖ ‖y‖ = 1` and harmonic in `x` for every `y` in the ball
(`TauCeti.harmonicOnNhd_integral_mul_of_contDiffOn`). For `f` of class `C²` the Newtonian
potential solves `-Δ(Φ ⋆ f) = f` and the comparison of classical and weak solutions
(`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_newtonianKernel_convolution_sub`) identifies the
Green potential with the weak solution
(`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_integral_ballGreenKernel_mul`). The same
decomposition shows that the Green potential is itself the classical solution: of class `C^k` in
the ball for data of class `C^k`, continuous on the closed ball, zero on the sphere, and
`-Δ ∫ G(·, y) f(y) dy = f` in the ball (`TauCeti.laplacian_integral_ballGreenKernel_mul`).

## Data in `L²(B)`

For general `f ∈ L²(B)` the argument is by duality
(`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_setIntegral_mul_of_forall_contDiff`). The Green
kernel is symmetric, and off the diagonal of the ball `|G(x, y)| ≤ |Φ(y - x)| + |Φ(z)|` with
`‖z‖ = 2` (`TauCeti.abs_ballGreenKernel_le`). As `Φ` is locally integrable, the Green operator
acts on `L¹(B)` (`TauCeti.integrable_ballGreenKernel_mul`), and the representation for smooth data
extends to `L²(B)`.

As a check, the torsion function of the ball: the weak solution of `-Δu = 1` in `B` is
`(1 - ‖x‖²) / (2n)` (`TauCeti.PDE.ballTorsionFunction`), so `∫_B G(x, y) dy = (1 - ‖x‖²) / (2n)`
for almost every `x ∈ B` (`TauCeti.ae_setIntegral_ballGreenKernel_eq`); for `n = 3` this is
`(1 - ‖x‖²) / 6`. The Newtonian potential of the ball is `1 / (n (n - 2)) + (1 - ‖x‖²) / (2n)` on
the closed ball (`TauCeti.setIntegral_ball_newtonianKernel_sub_of_norm_sub_le`), constant on the
sphere, so the harmonic correction of the torsion function is the constant `1 / (n (n - 2))`
(`TauCeti.ae_setIntegral_ballGreenKernel_eq_setIntegral_newtonianKernel_sub`); in `ℝ³` the
potential is `(3 - ‖x‖²) / 6` and the correction is `1 / 3`.

## Main declarations

* `TauCeti.harmonicOnNhd_integral_ballGreenCorrector_mul`,
  `TauCeti.continuousOn_integral_ballGreenCorrector_mul`,
  `TauCeti.integral_ballGreenCorrector_mul_eq_convolution`: the harmonic correction and its
  boundary values.
* `TauCeti.integral_ballGreenKernel_mul_eq_sub`: the Green potential is the corrected Newtonian
  potential.
* `TauCeti.contDiffOn_integral_ballGreenKernel_mul`,
  `TauCeti.continuousOn_integral_ballGreenKernel_mul`,
  `TauCeti.integral_ballGreenKernel_mul_eq_zero_of_norm_eq_one`,
  `TauCeti.laplacian_integral_ballGreenKernel_mul`: the Green potential of data of class `C²`
  supported in the ball is the classical solution of the Dirichlet problem.
* `TauCeti.integrable_ballGreenKernel_mul`,
  `TauCeti.exists_eLpNorm_setIntegral_ballGreenKernel_mul_le`: the Green operator on `L¹(B)`, and
  its boundedness there.
* `TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_integral_ballGreenKernel_mul`: the
  representation for data of class `C²` supported in the ball.
* `TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_setIntegral_ballGreenKernel_mul`: the
  representation for data in `L²(B)`.
* `TauCeti.ae_setIntegral_ballGreenKernel_eq`: the torsion function of the ball.
* `TauCeti.ae_setIntegral_ballGreenKernel_eq_setIntegral_newtonianKernel_sub`: it is the Newtonian
  potential of the ball minus the constant value of that potential on the sphere.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.2.4 (Green's function, and
  Theorem 12 on the representation formula).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Sections 2.4 and 2.5.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian _root_.MeasureTheory Metric Set Filter Topology
open scoped Convolution ENNReal

/-! ### The Green operator on `L¹` of the ball -/

section Integrals

variable {n : ℕ}

/-- **The Green operator on `L¹` of the unit ball.** For `g` integrable on the unit ball, the
function `(x, y) ↦ G(x, y) g(y)` is integrable on the square of the ball. -/
theorem integrable_ballGreenKernel_mul {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg : IntegrableOn g (ball 0 1)) :
    Integrable (Function.uncurry fun x y => ballGreenKernel (n + 1) x y * g y)
      ((volume.restrict (ball 0 1)).prod (volume.restrict (ball 0 1))) := by
  obtain ⟨z, hz⟩ : ∃ z : EuclideanSpace ℝ (Fin (n + 1)), ‖z‖ = 2 :=
    ⟨EuclideanSpace.single 0 2, by simp⟩
  refine (locallyIntegrable_newtonianKernel (n + 1)).integrable_uncurry_mul_of_abs_le
    measurableSet_ball isBounded_ball (C := |newtonianKernel (n + 1) z|)
    (measurable_ballGreenKernel _).aestronglyMeasurable (fun x hx y hy hxy => ?_) hg
  rw [newtonianKernel_sub_comm _ x y]
  exact abs_ballGreenKernel_le (mem_ball_zero_iff.1 hx) (mem_ball_zero_iff.1 hy) hxy.symm hz

/-- **Columns of the Green kernel are uniformly integrable over the ball.** For `y ∈ B` and
`‖z‖ = 2`, the `L¹(B)` norm of `G(·, y)` is at most `‖Φ‖_{L¹(ball 0 2)} + |Φ(z)| |B|`. -/
theorem setLIntegral_enorm_ballGreenKernel_le {y z : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ ball 0 1) (hz : ‖z‖ = 2) :
    ∫⁻ x in ball 0 1, ‖ballGreenKernel (n + 1) x y‖ₑ ≤
      (∫⁻ t, ‖(ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2).indicator
        (newtonianKernel (n + 1)) t‖ₑ) +
        ‖newtonianKernel (n + 1) z‖ₑ * volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have hle : ∀ᵐ x ∂volume.restrict (ball 0 1), ‖ballGreenKernel (n + 1) x y‖ₑ ≤
      ‖(ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2).indicator (newtonianKernel (n + 1))
        (y - x)‖ₑ + ‖newtonianKernel (n + 1) z‖ₑ := by
    have hy' : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), x ≠ y :=
      ae_restrict_of_ae (ae_iff.2 (by simp))
    filter_upwards [hy', ae_restrict_mem measurableSet_ball] with x hxy hx
    have hyx : y - x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 := by
      rw [mem_ball_zero_iff] at hx hy ⊢
      exact (norm_sub_le y x).trans_lt (by linarith)
    rw [indicator_of_mem hyx, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_ballGreenKernel_le (mem_ball_zero_iff.1 hx)
      (mem_ball_zero_iff.1 hy) hxy.symm hz)
  calc ∫⁻ x in ball 0 1, ‖ballGreenKernel (n + 1) x y‖ₑ
      ≤ ∫⁻ x in ball 0 1, ‖(ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2).indicator
          (newtonianKernel (n + 1)) (y - x)‖ₑ + ‖newtonianKernel (n + 1) z‖ₑ :=
        lintegral_mono_ae hle
    _ ≤ (∫⁻ x, ‖(ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2).indicator
          (newtonianKernel (n + 1)) (y - x)‖ₑ) +
          ‖newtonianKernel (n + 1) z‖ₑ * volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
        exact add_le_add (setLIntegral_le_lintegral _ _) le_rfl
    _ = _ := by
        rw [lintegral_sub_left_eq_self
          (fun t ↦ ‖(ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2).indicator
            (newtonianKernel (n + 1)) t‖ₑ)]

/-- **The Green operator of the unit ball is bounded on `L¹`.** There is a finite `C` with
`‖x ↦ ∫_B G(x, y) g(y) dy‖_{L¹(B)} ≤ C ‖g‖_{L¹(B)}` for every `g`. -/
theorem exists_eLpNorm_setIntegral_ballGreenKernel_mul_le :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      AEStronglyMeasurable g (volume.restrict (ball 0 1)) →
      eLpNorm (fun x ↦ ∫ y in ball 0 1, ballGreenKernel (n + 1) x y * g y) 1
          (volume.restrict (ball 0 1)) ≤
        C * eLpNorm g 1 (volume.restrict (ball 0 1)) := by
  set B := ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  obtain ⟨z, hz⟩ : ∃ z : EuclideanSpace ℝ (Fin (n + 1)), ‖z‖ = 2 :=
    ⟨EuclideanSpace.single 0 2, by simp⟩
  refine ⟨(∫⁻ t, ‖(ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2).indicator
      (newtonianKernel (n + 1)) t‖ₑ) + ‖newtonianKernel (n + 1) z‖ₑ * volume B, ?_,
    fun g hg ↦ ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.mul_ne_top eNorm_ne_top measure_ball_lt_top.ne⟩
    exact ((locallyIntegrable_newtonianKernel (n + 1)).integrableOn_isCompact
      (isCompact_closedBall 0 2) |>.mono_set ball_subset_closedBall
      |>.integrable_indicator measurableSet_ball).hasFiniteIntegral.ne
  have hGm : AEMeasurable (fun p : EuclideanSpace ℝ (Fin (n + 1)) × _ ↦
      ‖ballGreenKernel (n + 1) p.1 p.2‖ₑ * ‖g p.2‖ₑ)
      ((volume.restrict B).prod (volume.restrict B)) :=
    (measurable_ballGreenKernel (n + 1)).eNorm.aemeasurable.mul
      (hg.aemeasurable.eNorm.comp_snd)
  have hGg : AEStronglyMeasurable (fun x ↦ ∫ y in B, ballGreenKernel (n + 1) x y * g y)
      (volume.restrict B) :=
    ((measurable_ballGreenKernel (n + 1)).aestronglyMeasurable.mul
      hg.comp_snd).integral_prod_right'
  rw [eLpNorm_one_eq_lintegral_eNorm hGg, eLpNorm_one_eq_lintegral_eNorm hg]
  calc ∫⁻ x in B, ‖∫ y in B, ballGreenKernel (n + 1) x y * g y‖ₑ
      ≤ ∫⁻ x in B, ∫⁻ y in B, ‖ballGreenKernel (n + 1) x y‖ₑ * ‖g y‖ₑ :=
        lintegral_mono fun x ↦ (eNorm_integral_le_lintegral_eNorm _).trans_eq
          (lintegral_congr fun y ↦ eNorm_mul _ _)
    _ = ∫⁻ y in B, (∫⁻ x in B, ‖ballGreenKernel (n + 1) x y‖ₑ) * ‖g y‖ₑ := by
        rw [lintegral_lintegral_swap hGm]
        refine lintegral_congr fun y ↦ ?_
        have hmeas : Measurable fun x ↦ ballGreenKernel (n + 1) x y :=
          (measurable_ballGreenKernel (n + 1)).comp (measurable_id.prodMk measurable_const)
        exact lintegral_mul_const'' _ hmeas.eNorm.aemeasurable
    _ ≤ _ := by
        rw [← lintegral_const_mul'' _ hg.aemeasurable.eNorm]
        refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
        gcongr
        exact setLIntegral_enorm_ballGreenKernel_le hy hz

end Integrals

/-! ### The harmonic correction for data supported in the ball -/

section Smooth

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The integrand `φ(x, y) f(y)` of the harmonic correction is continuous on
`closedBall 0 1 × ℝⁿ`. -/
private theorem continuousOn_ballGreenCorrector_mul (hf : Continuous f)
    (hsupp : tsupport f ⊆ ball 0 1) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ballGreenCorrector n p.1 p.2 * f p.2) (closedBall 0 1 ×ˢ univ) := by
  simpa only [smul_eq_mul] using hf.continuousOn_smul_comp_snd_of_continuousAt fun x hx y hy =>
    continuousAt_ballGreenCorrector ((mul_le_of_le_one_left (norm_nonneg y)
      (mem_closedBall_zero_iff.1 hx)).trans_lt (mem_ball_zero_iff.1 (hsupp hy))).ne

/-- The integrand of the harmonic correction vanishes outside the support of `f`. -/
private theorem ballGreenCorrector_mul_eq_zero {x y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∉ tsupport f) : ballGreenCorrector n x y * f y = 0 := by
  rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

/-- **The harmonic correction is continuous up to the boundary.** For `f` continuous with
`tsupport f` inside the unit ball, `x ↦ ∫ φ(x, y) f(y) dy` is continuous on the closed ball. -/
theorem continuousOn_integral_ballGreenCorrector_mul (hf : Continuous f)
    (hsupp : tsupport f ⊆ ball 0 1) :
    ContinuousOn (fun x => ∫ y, ballGreenCorrector n x y * f y) (closedBall 0 1) :=
  continuousOn_integral_of_compact_support (HasCompactSupport.of_tsupport_subset_ball hsupp)
    (continuousOn_ballGreenCorrector_mul hf hsupp) fun _ _ _ hy =>
      ballGreenCorrector_mul_eq_zero hy

/-- **The harmonic correction is harmonic.** For `f` continuous with `tsupport f` inside the unit
ball, `x ↦ ∫ φ(x, y) f(y) dy` is harmonic in the open unit ball. -/
theorem harmonicOnNhd_integral_ballGreenCorrector_mul (hf : Continuous f)
    (hsupp : tsupport f ⊆ ball 0 1) :
    HarmonicOnNhd (fun x => ∫ y, ballGreenCorrector n x y * f y) (ball 0 1) :=
  harmonicOnNhd_integral_mul_of_contDiffOn (F := fun p => ballGreenCorrector n p.1 p.2) hf
    (HasCompactSupport.of_tsupport_subset_ball hsupp) (isOpen_ne_fun (by fun_prop)
      continuous_const) contDiffOn_ballGreenCorrector isOpen_ball
    (fun x hx y hy => ((mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.1 hx).le).trans_lt
      (mem_ball_zero_iff.1 (hsupp hy))).ne)
    fun y hy => by
      simp_rw [ballGreenCorrector_comm _ y]
      exact harmonicOnNhd_ballGreenCorrector (mem_ball_zero_iff.1 (hsupp hy)).le

/-- **Boundary values of the harmonic correction.** On the unit sphere the corrector is the
Newtonian kernel, so the harmonic correction equals the Newtonian potential `Φ ⋆ f` there. -/
theorem integral_ballGreenCorrector_mul_eq_convolution {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) :
    ∫ y, ballGreenCorrector n x y * f y = (newtonianKernel n ⋆ f) x := by
  rw [convolution_eq_swap]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ballGreenCorrector_eq_newtonianKernel_sub_of_norm_eq_one_left hx,
    newtonianKernel_sub_comm _ x y, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

/-- **The Green potential is the corrected Newtonian potential.** For `f` continuous with
`tsupport f` inside the unit ball and `x` in the closed ball,
`∫ G(x, y) f(y) dy = (Φ ⋆ f)(x) - ∫ φ(x, y) f(y) dy`. The subtracted term is harmonic in the
ball, continuous on its closure and equal to `Φ ⋆ f` on the sphere. -/
theorem integral_ballGreenKernel_mul_eq_sub (hf : Continuous f) (hsupp : tsupport f ⊆ ball 0 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    ∫ y, ballGreenKernel n x y * f y =
      (newtonianKernel n ⋆ f) x - ∫ y, ballGreenCorrector n x y * f y := by
  have hc : HasCompactSupport f := HasCompactSupport.of_tsupport_subset_ball hsupp
  have h1 : Integrable fun y => newtonianKernel n (x - y) * f y := by
    simpa using (hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (locallyIntegrable_newtonianKernel n) hf x).integrable_swap
  have h2 : Integrable fun y => ballGreenCorrector n x y * f y := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hc.mul_left
    exact (continuousOn_ballGreenCorrector_mul hf hsupp).comp_continuous
      (continuous_const.prodMk continuous_id) fun _ => ⟨mem_closedBall_zero_iff.2 hx, mem_univ _⟩
  rw [convolution_eq_swap]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ballGreenKernel_def, newtonianKernel_sub_comm _ x y, sub_mul]

/-- **The Green potential is smooth in the ball.** For `f` of class `C^k` with `tsupport f` inside
the unit ball, `x ↦ ∫ G(x, y) f(y) dy` is of class `C^k` in the ball: it is the Newtonian
potential `Φ ⋆ f`, of class `C^k`, minus a harmonic, hence analytic, correction. -/
theorem contDiffOn_integral_ballGreenKernel_mul {k : ℕ∞} (hf : ContDiff ℝ k f)
    (hsupp : tsupport f ⊆ ball 0 1) :
    ContDiffOn ℝ k (fun x => ∫ y, ballGreenKernel n x y * f y) (ball 0 1) :=
  ((contDiff_newtonianKernel_convolution hf
    (HasCompactSupport.of_tsupport_subset_ball hsupp)).contDiffOn.sub
    ((harmonicOnNhd_integral_ballGreenCorrector_mul hf.continuous
      hsupp).analyticOnNhd.contDiffOn isOpen_ball.uniqueDiffOn)).congr fun _ hx =>
    integral_ballGreenKernel_mul_eq_sub hf.continuous hsupp (mem_ball_zero_iff.1 hx).le

/-- **The Green potential is continuous up to the boundary.** For `f` continuous with
`tsupport f` inside the unit ball, `x ↦ ∫ G(x, y) f(y) dy` is continuous on the closed ball. It
vanishes on the unit sphere, by `TauCeti.integral_ballGreenKernel_mul_eq_zero_of_norm_eq_one`. -/
theorem continuousOn_integral_ballGreenKernel_mul (hf : Continuous f)
    (hsupp : tsupport f ⊆ ball 0 1) :
    ContinuousOn (fun x => ∫ y, ballGreenKernel n x y * f y) (closedBall 0 1) :=
  (((HasCompactSupport.of_tsupport_subset_ball hsupp).continuous_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ) (locallyIntegrable_newtonianKernel n) hf).continuousOn.sub
    (continuousOn_integral_ballGreenCorrector_mul hf hsupp)).congr fun _ hx =>
    integral_ballGreenKernel_mul_eq_sub hf hsupp (mem_closedBall_zero_iff.1 hx)

/-- **The Green potential vanishes on the boundary.** For every `f`, the Green potential
`x ↦ ∫ G(x, y) f(y) dy` is zero on the unit sphere, since `G(x, ·) = 0` there. -/
theorem integral_ballGreenKernel_mul_eq_zero_of_norm_eq_one {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) : ∫ y, ballGreenKernel n x y * f y = 0 := by
  simp [ballGreenKernel_eq_zero_of_norm_eq_one_left hx]

/-- **The Green potential solves Poisson's equation.** For `n = 1` or `n ≥ 3` and `f` of class
`C²` with `tsupport f` inside the unit ball of `ℝⁿ`, the Green potential
`v(x) = ∫ G(x, y) f(y) dy` satisfies `-Δv = f` in the ball. With
`TauCeti.contDiffOn_integral_ballGreenKernel_mul`,
`TauCeti.continuousOn_integral_ballGreenKernel_mul` and
`TauCeti.integral_ballGreenKernel_mul_eq_zero_of_norm_eq_one`, `v` is the classical solution of the
Dirichlet problem `-Δv = f` in the ball, `v = 0` on the sphere. -/
theorem laplacian_integral_ballGreenKernel_mul (hn : n ≠ 2) (hn0 : n ≠ 0) (hf : ContDiff ℝ 2 f)
    (hsupp : tsupport f ⊆ ball 0 1) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    Δ (fun x => ∫ y, ballGreenKernel n x y * f y) x = -f x := by
  have hc := HasCompactSupport.of_tsupport_subset_ball hsupp
  have hh := harmonicOnNhd_integral_ballGreenCorrector_mul hf.continuous hsupp x hx
  have heq : (fun x => ∫ y, ballGreenKernel n x y * f y) =ᶠ[𝓝 x]
      newtonianKernel n ⋆ f - fun x => ∫ y, ballGreenCorrector n x y * f y := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact integral_ballGreenKernel_mul_eq_sub hf.continuous hsupp (mem_ball_zero_iff.1 hz).le
  rw [(laplacian_congr_nhds heq).self_of_nhds,
    (contDiff_newtonianKernel_convolution hf hc).contDiffAt.laplacian_sub hh.1,
    laplacian_newtonianKernel_convolution hn hn0 hf hc, hh.2.eq_of_nhds, Pi.zero_apply, sub_zero,
    Pi.neg_apply]

end Smooth

/-! ### Weak solutions of the Dirichlet problem -/

namespace PDE

open TopologicalSpace

section Weak

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- **Green's representation formula for smooth data.** Let `n ≠ 1`, so that the dimension
`n + 1` is `1` or at least `3`, and let `f` be of class `C²` with `tsupport f` inside the unit
ball `B`. The weak solution `u ∈ H¹₀(B)` of `-Δu = f` in `B`, `u = 0` on `∂B`, is the Green
potential of `f`: `u(x) = ∫ G(x, y) f(y) dy` for almost every `x ∈ B`. -/
theorem IsWeakSolutionDirichlet.value_ae_eq_integral_ballGreenKernel_mul (hn : n ≠ 1)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : tsupport f ⊆ ball 0 1)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1)
    {g : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hg : g =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f)
    {u : W1p0 volume Omega 2} (hu : IsWeakSolutionDirichlet (fun _ => 1) 0 0 g u) :
    W1p.value (u : W1p volume Omega 2)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        fun x => ∫ y, ballGreenKernel (n + 1) x y * f y := by
  refine (hu.value_ae_eq_newtonianKernel_convolution_sub hn hf
    (HasCompactSupport.of_tsupport_subset_ball hsupp)
    (harmonicOnNhd_integral_ballGreenCorrector_mul hf.continuous hsupp)
    (continuousOn_integral_ballGreenCorrector_mul hf.continuous hsupp)
    (fun x hx => integral_ballGreenCorrector_mul_eq_convolution (mem_sphere_zero_iff_norm.1 hx))
    hΩ hg).trans ?_
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
  rw [hΩ, mem_ball_zero_iff] at hx
  exact (integral_ballGreenKernel_mul_eq_sub hf.continuous hsupp hx.le).symm

/-- **Green's representation formula.** Let `n ≠ 1`, so that the dimension `n + 1` is `1` or at
least `3`, and let `B` be the unit ball. For every `f ∈ L²(B)`, the weak solution `u ∈ H¹₀(B)`
of `-Δu = f` in `B`, `u = 0` on `∂B`, is the Green potential of `f`:

`u(x) = ∫_B G(x, y) f(y) dy` for almost every `x ∈ B`. -/
theorem IsWeakSolutionDirichlet.value_ae_eq_setIntegral_ballGreenKernel_mul (hn : n ≠ 1)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1)
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {u : W1p0 volume Omega 2} (hu : IsWeakSolutionDirichlet (fun _ => 1) 0 0 f u) :
    W1p.value (u : W1p volume Omega 2)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        fun x => ∫ y in ball 0 1, ballGreenKernel (n + 1) x y * f y := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 (hΩ ▸ measure_ball_lt_top.ne)
  have hf : IntegrableOn f (ball 0 1) := by
    rw [← hΩ]
    exact (Lp.memLp f).integrable one_le_two
  have hGf := integrable_ballGreenKernel_mul hf
  rw [← hΩ] at hGf ⊢
  exact hu.value_ae_eq_setIntegral_mul_of_forall_contDiff hΩ.le ballGreenKernel_comm
    (fun ψ hψ _ hψsupp g hg w hw => hw.value_ae_eq_integral_ballGreenKernel_mul hn
      (hψ.of_le (by simp)) (hΩ ▸ hψsupp) hΩ hg) hGf

end Weak

end PDE

/-- **The torsion function of the ball.** Let `n ≠ 1`, so that the dimension `n + 1` is `1` or at
least `3`. The Green potential of the constant `1` on the unit ball `B` of `ℝⁿ⁺¹` is
`∫_B G(x, y) dy = (1 - ‖x‖²) / (2(n + 1))` (`TauCeti.PDE.ballTorsionFunction`) for almost every
`x ∈ B`: it is the solution of `-Δu = 1` in `B`, `u = 0` on the sphere. In `ℝ³` (`n = 2`) this is
`(1 - ‖x‖²) / 6`. -/
theorem ae_setIntegral_ballGreenKernel_eq (hn : n ≠ 1) :
    ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)),
      ∫ y in ball 0 1, ballGreenKernel (n + 1) x y = PDE.ballTorsionFunction (Fin (n + 1)) x := by
  let Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball 0 1, isOpen_ball⟩
  have hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1 := rfl
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have h1 : MemLp (fun _ : EuclideanSpace ℝ (Fin (n + 1)) => (1 : ℝ)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) := memLp_const 1
  obtain ⟨u, hu, -⟩ := PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball
    (z := 0) (R := 1) hΩ.le (h1.toLp _)
  have hwu :=
    (PDE.isWeakSolutionDirichlet_iff_value_ae_eq_ballTorsionFunction hΩ h1.coeFn_toLp u).1 hu
  filter_upwards [hwu.symm.trans (hu.value_ae_eq_setIntegral_ballGreenKernel_mul hn hΩ)]
    with x hx
  rw [hx]
  refine integral_congr_ae ?_
  filter_upwards [h1.coeFn_toLp] with y hy
  rw [hy, mul_one]

/-- **The harmonic correction of the torsion function is a constant.** Let `n ≠ 1`, so that the
dimension `N = n + 1` is `1` or at least `3`. The Newtonian potential `v(x) = ∫_B Gₙ(x - y) dy` of
the unit ball `B` of `ℝᴺ` takes the constant value `1 / (N (N - 2))` on the unit sphere
(`TauCeti.setIntegral_ball_newtonianKernel_sub_of_norm_sub_le`), so the harmonic function with
the boundary values of `v` is this constant, and the Green potential of the constant `1`, the
solution of `-Δu = 1` in `B`, `u = 0` on the sphere, is `v` corrected by it:
`∫_B G(x, y) dy = v(x) - 1 / (N (N - 2))` for almost every `x ∈ B`. In `ℝ³` (`n = 2`) this reads
`(1 - ‖x‖²) / 6 = (3 - ‖x‖²) / 6 - 1 / 3`. -/
theorem ae_setIntegral_ballGreenKernel_eq_setIntegral_newtonianKernel_sub (hn : n ≠ 1) :
    ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)),
      ∫ y in ball 0 1, ballGreenKernel (n + 1) x y =
        (∫ y in ball 0 1, newtonianKernel (n + 1) (x - y)) -
          (((n : ℝ) + 1) * ((n : ℝ) + 1 - 2))⁻¹ := by
  have hn' : (n : ℝ) + 1 - 2 ≠ 0 := by
    have : (n : ℝ) ≠ 1 := by exact_mod_cast hn
    contrapose this
    linarith
  filter_upwards [ae_setIntegral_ballGreenKernel_eq hn, ae_restrict_mem measurableSet_ball]
    with x hx hxB
  rw [hx, PDE.ballTorsionFunction_apply, Fintype.card_fin,
    setIntegral_ball_newtonianKernel_sub_of_norm_sub_le (by omega)
    (by simpa using (mem_ball_zero_iff.1 hxB).le), sub_zero]
  push_cast
  field_simp
  ring

end TauCeti
