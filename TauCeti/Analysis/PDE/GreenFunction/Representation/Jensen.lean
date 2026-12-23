/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.PDE.GreenFunction.Disk
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.GreenFunction.DistributionalLaplacian
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Kernel.Potential

/-!
# Green's representation on a disc and Jensen's formula

Let `D = ball c ρ ⊆ ℂ` be a disc of positive radius and `G(w, a) = planarGreenKernelDisk c ρ w a`
its Dirichlet Green kernel with pole `w`, evaluated at `a`. Let `v` be of class `C²` on a
neighbourhood of the closed disc, and let `h` be harmonic on `D`, continuous on the closed disc and
equal to `v` on the circle `∂D` (such an `h` exists by
`TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere`). Then, for every `a` in
the closed disc,

`v(a) = h(a) - ∫_D G(w, a) Δv(w) dw`
(`TauCeti.eq_sub_setIntegral_planarGreenKernelDisk_mul_laplacian`).
As `h` is the Poisson integral of its values on the circle, which are those of `v`, at every `a`
in the open disc

`v(a) = P_{c,ρ}[v](a) - ∫_D G(w, a) Δv(w) dw`
(`TauCeti.eq_planarPoissonIntegral_sub_setIntegral_planarGreenKernelDisk_mul_laplacian`).

At the centre the kernel is `G(w, c) = (2π)⁻¹ log (ρ / ‖w - c‖)` and `h(c)` is the circle average
of `v` by the mean-value property, which gives **Jensen's formula** for `C²` functions,

`v(c) = circleAverage v c ρ - (2π)⁻¹ ∫_D log (ρ / ‖w - c‖) Δv(w) dw`
(`TauCeti.eq_circleAverage_sub_setIntegral_log_mul_laplacian`).

These are the representation formulas behind the exponential integrability of subharmonic
functions of one complex variable: the Laplacian of a subharmonic `v` is a nonnegative density,
Jensen's formula bounds its mass on a smaller disc `ball c R'` by
`log (ρ / R') ∫_{ball c R'} Δv ≤ 2π (circleAverage v c ρ - v(c))`
(`TauCeti.log_div_mul_setIntegral_laplacian_le`), and the representation writes
`v` as a harmonic function minus the Green potential of this density.

## The argument

For a bounded measurable `g` on `D`, the Green potential `q(a) = ∫_D G(w, a) g(w) dw`

* is continuous on the closed disc (`TauCeti.continuousOn_setIntegral_planarGreenKernelDisk_mul`),
  since `0 ≤ G(w, a) ≤ |Φ(a - w)| + C` (`TauCeti.abs_planarGreenKernelDisk_le`) with the locally
  integrable Newtonian kernel `Φ = TauCeti.planarNewtonianKernel`, and `G(w, ·)` is continuous off
  its pole (`MeasureTheory.LocallyIntegrable.continuousOn_setIntegral_mul_of_abs_le`);
* vanishes on the circle, where the kernel vanishes
  (`TauCeti.setIntegral_planarGreenKernelDisk_mul_eq_zero`);
* has distributional Laplacian `-g` in `D`
  (`TauCeti.integral_laplacian_mul_setIntegral_planarGreenKernelDisk_mul`). Indeed
  `∫ G(w, a) Δφ(a) da = -φ(w)` for every test function `φ` on `D`
  (`TauCeti.integral_planarGreenKernelDisk_mul_laplacian`), because `G(w, ·)` is
  `Φ(· - w) + (2π)⁻¹ log ρ` plus a function harmonic in `D`
  (`TauCeti.harmonicAt_planarGreenKernelDisk_sub_newtonianKernel`), and Fubini's theorem for the
  symmetric kernel `G` (`MeasureTheory.Integrable.setIntegral_mul_integral_mul_comm`) moves the
  Laplacian onto the kernel.

So `v + q - h` is continuous on `D` and weakly harmonic there, hence harmonic by Weyl's lemma
(`TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn`). It is continuous on the closed disc and zero on the
circle, so it vanishes by the comparison principle (`TauCeti.SubharmonicOn.le_of_le_sphere`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, 2012, Chapter I, §4.B,
  Proposition 4.22, for the Green representation of subharmonic functions on balls.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.2.4.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology TopologicalSpace
open Real (circleAverage circleAverage_congr_sphere)
open scoped Distributions

variable {c : ℂ} {ρ : ℝ}

/-! ### The kernel against bounded densities -/

section Potential

variable {g : ℂ → ℝ} {B : ℝ}

/-- The disk kernel with pole `w`, as a function of `w` at a fixed point `a`, is strongly
measurable. -/
private theorem aestronglyMeasurable_planarGreenKernelDisk_left (a : ℂ) {μ : Measure ℂ} :
    AEStronglyMeasurable (fun w ↦ planarGreenKernelDisk c ρ w a) μ :=
  ((measurable_planarGreenKernelDisk c ρ).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable

/-- Almost every point of the disc lies in the disc and differs from a given point `a`, the pole
of the kernel `G(·, a)`. -/
private theorem ae_mem_ball_and_ne (a : ℂ) :
    ∀ᵐ w ∂volume.restrict (ball c ρ), w ∈ ball c ρ ∧ w ≠ a :=
  (ae_restrict_mem measurableSet_ball).and (ae_restrict_of_ae (volume.ae_ne a))

/-- The majorant `w ↦ |Φ(a - w)| + C` of the disk kernel is integrable on every disc. -/
private theorem integrableOn_abs_planarNewtonianKernel_sub_add (a : ℂ) (C : ℝ) :
    IntegrableOn (fun w ↦ |planarNewtonianKernel (a - w)| + C) (ball c ρ) := by
  have hN : IntegrableOn (fun w ↦ planarNewtonianKernel (a - w)) (closedBall c ρ) :=
    (locallyIntegrable_planarNewtonianKernel.comp_sub_left a).integrableOn_isCompact
      (isCompact_closedBall c ρ)
  exact (hN.mono_set ball_subset_closedBall).abs.add (integrableOn_const measure_ball_lt_top.ne)

/-- **The disk kernel against a bounded density is integrable.** For `a` in the closed disc and `g`
bounded and measurable on the disc, `w ↦ G(w, a) g(w)` is integrable on the disc. -/
theorem integrableOn_planarGreenKernelDisk_mul
    (hgm : AEStronglyMeasurable g (volume.restrict (ball c ρ)))
    (hgB : ∀ w ∈ ball c ρ, ‖g w‖ ≤ B) {a : ℂ} (ha : a ∈ closedBall c ρ) :
    IntegrableOn (fun w ↦ planarGreenKernelDisk c ρ w a * g w) (ball c ρ) := by
  refine ((integrableOn_abs_planarNewtonianKernel_sub_add a
    |(2 * Real.pi)⁻¹ * Real.log (2 * ρ)|).mul_const B).mono'
    ((aestronglyMeasurable_planarGreenKernelDisk_left a).mul hgm) ?_
  filter_upwards [ae_mem_ball_and_ne a] with w ⟨hw, hwa⟩
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (abs_planarGreenKernelDisk_le (mem_ball_iff_norm.1 hw).le
    (mem_closedBall_iff_norm.1 ha) fun h ↦ hwa h.symm) (hgB w hw) (norm_nonneg _)
    (add_nonneg (abs_nonneg _) (abs_nonneg _))

/-- **The disk kernel is integrable in its second argument.** For a pole `y` in the closed disc,
`G(y, ·)` is integrable on the disc. -/
theorem integrableOn_planarGreenKernelDisk {y : ℂ} (hy : y ∈ closedBall c ρ) :
    IntegrableOn (planarGreenKernelDisk c ρ y) (ball c ρ) := by
  have h := integrableOn_planarGreenKernelDisk_mul (g := fun _ ↦ (1 : ℝ)) (B := 1)
    aestronglyMeasurable_const (fun _ _ ↦ by simp) hy
  simpa only [mul_one, planarGreenKernelDisk_comm c ρ _ y] using h

/-- **The Green potential vanishes on the circle.** For `a` on the boundary circle,
`∫_D G(w, a) g(w) dw = 0`, since the kernel vanishes there. -/
theorem setIntegral_planarGreenKernelDisk_mul_eq_zero (g : ℂ → ℝ) {a : ℂ}
    (ha : a ∈ sphere c ρ) :
    ∫ w in ball c ρ, planarGreenKernelDisk c ρ w a * g w = 0 := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [ball_eq_empty.2 hρ, Measure.restrict_empty, integral_zero_measure]
  · simp [planarGreenKernelDisk_eq_zero_of_norm_sub_eq hρ (mem_sphere_iff_norm.1 ha)]

/-- **Continuity of the Green potential.** For `g` bounded and measurable on the disc, the Green
potential `a ↦ ∫_D G(w, a) g(w) dw` is continuous on the closed disc. -/
theorem continuousOn_setIntegral_planarGreenKernelDisk_mul
    (hgm : AEStronglyMeasurable g (volume.restrict (ball c ρ)))
    (hgB : ∀ w ∈ ball c ρ, ‖g w‖ ≤ B) :
    ContinuousOn (fun a ↦ ∫ w in ball c ρ, planarGreenKernelDisk c ρ w a * g w)
      (closedBall c ρ) :=
  locallyIntegrable_planarNewtonianKernel.continuousOn_setIntegral_mul_of_abs_le
    measurableSet_ball isBounded_ball isBounded_closedBall
    (fun a _ ↦ aestronglyMeasurable_planarGreenKernelDisk_left a)
    (fun w hw a ha hwa ↦ by
      rw [← planarNewtonianKernel_neg, neg_sub]
      exact abs_planarGreenKernelDisk_le (mem_ball_iff_norm.1 hw).le
        (mem_closedBall_iff_norm.1 ha) (Ne.symm hwa))
    (fun w hw a ha hwa ↦ (differentiableAt_planarGreenKernelDisk (mem_ball_iff_norm.1 hw).le
      (mem_closedBall_iff_norm.1 ha) (Ne.symm hwa)).continuousAt.continuousWithinAt)
    hgm hgB

end Potential

/-! ### The distributional Laplacian of the Green potential -/

section Laplacian

variable {g : ℂ → ℝ}

/-- **The distributional Laplacian of the Green potential.** For `g` integrable on the disc, the
Green potential `q(a) = ∫_D G(w, a) g(w) dw` satisfies `∫ Δφ q = -∫ φ g` for every test
function `φ` supported in the disc: `-Δq = g` in the sense of distributions on the disc. -/
theorem integral_laplacian_mul_setIntegral_planarGreenKernelDisk_mul
    (hg : IntegrableOn g (ball c ρ)) {Ω : Opens ℂ} (hΩ : (Ω : Set ℂ) ⊆ ball c ρ)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ a, Δ (φ : ℂ → ℝ) a * ∫ w in ball c ρ, planarGreenKernelDisk c ρ w a * g w =
      -∫ w, (φ : ℂ → ℝ) w * g w := by
  have hφ : ContDiff ℝ 2 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
  have hΔsupp : Function.support (Δ (φ : ℂ → ℝ)) ⊆ ball c ρ :=
    (subset_tsupport _).trans ((tsupport_laplacian_subset _).trans (φ.tsupport_subset.trans hΩ))
  have hφsupp : Function.support (φ : ℂ → ℝ) ⊆ ball c ρ :=
    (subset_tsupport _).trans (φ.tsupport_subset.trans hΩ)
  obtain ⟨C, hC⟩ :=
    hφ.continuous_laplacian.bounded_above_of_compact_support φ.hasCompactSupport.laplacian
  -- Fubini's theorem for the symmetric kernel `K x y = G(y, x)`.
  have hGf : Integrable (Function.uncurry fun x y ↦ planarGreenKernelDisk c ρ y x * g y)
      ((volume.restrict (ball c ρ)).prod (volume.restrict (ball c ρ))) := by
    refine locallyIntegrable_planarNewtonianKernel.integrable_uncurry_mul_of_abs_le
      (G := fun x y ↦ planarGreenKernelDisk c ρ y x)
      (C := |(2 * Real.pi)⁻¹ * Real.log (2 * ρ)|) measurableSet_ball isBounded_ball
      ((measurable_planarGreenKernelDisk c ρ).comp measurable_swap).aestronglyMeasurable
      (fun x hx y hy hxy ↦ ?_) hg
    exact abs_planarGreenKernelDisk_le (mem_ball_iff_norm.1 hy).le
      (mem_closedBall_iff_norm.1 (ball_subset_closedBall hx)) hxy
  have key := Integrable.setIntegral_mul_integral_mul_comm hGf measurableSet_ball
    (fun x y ↦ planarGreenKernelDisk_comm c ρ y x)
    hφ.continuous_laplacian.aestronglyMeasurable hC hΔsupp
  calc ∫ a, Δ (φ : ℂ → ℝ) a * ∫ w in ball c ρ, planarGreenKernelDisk c ρ w a * g w
      = ∫ a in ball c ρ, Δ (φ : ℂ → ℝ) a *
          ∫ w in ball c ρ, planarGreenKernelDisk c ρ w a * g w :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha ↦ by
          rw [Function.notMem_support.1 fun h ↦ ha (hΔsupp h), zero_mul]).symm
    _ = ∫ x in ball c ρ, g x * ∫ a, planarGreenKernelDisk c ρ a x * Δ (φ : ℂ → ℝ) a :=
        key.symm
    _ = ∫ x in ball c ρ, g x * -(φ : ℂ → ℝ) x :=
        setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
          simp only [planarGreenKernelDisk_comm c ρ _ x]
          rw [integral_planarGreenKernelDisk_mul_laplacian hΩ φ hx]
    _ = -∫ w, (φ : ℂ → ℝ) w * g w := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [Function.notMem_support.1 fun h ↦ hx (hφsupp h), neg_zero, mul_zero],
          ← integral_neg]
        simp only [mul_neg, mul_comm]

end Laplacian

/-! ### The representation formulas -/

section Representation

variable {v : ℂ → ℝ}

/-- **Green's representation formula on a disc.** Let `v` be `C²` on a neighbourhood of the closed
disc `closedBall c ρ`, and let `h` be harmonic on the open disc, continuous on the closed disc and
equal to `v` on the circle. Then at every point `a` of the closed disc

`v(a) = h(a) - ∫_D G(w, a) Δv(w) dw`,

where `G = TauCeti.planarGreenKernelDisk c ρ` is the Green kernel of the disc, with pole `w`. -/
theorem eq_sub_setIntegral_planarGreenKernelDisk_mul_laplacian
    (hv : ∀ x ∈ closedBall c ρ, ContDiffAt ℝ 2 v x) {h : ℂ → ℝ}
    (hh : HarmonicOnNhd h (ball c ρ)) (hhc : ContinuousOn h (closedBall c ρ))
    (hhv : EqOn h v (sphere c ρ)) {a : ℂ} (ha : a ∈ closedBall c ρ) :
    v a = h a - ∫ w in ball c ρ, planarGreenKernelDisk c ρ w a * Δ v w := by
  set q : ℂ → ℝ := fun a ↦ ∫ w in ball c ρ, planarGreenKernelDisk c ρ w a * Δ v w
  set Ω : Opens ℂ := ⟨ball c ρ, isOpen_ball⟩
  have hvc : ContinuousOn v (closedBall c ρ) := fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
  have hv2 : ContDiffOn ℝ 2 v Ω := fun x hx ↦ (hv x (ball_subset_closedBall hx)).contDiffWithinAt
  have hΔc : ContinuousOn (Δ v) (closedBall c ρ) := fun x hx ↦
    (hv x hx).continuousAt_laplacian.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall c ρ).exists_bound_of_continuousOn hΔc
  have hΔm : AEStronglyMeasurable (Δ v) (volume.restrict (ball c ρ)) :=
    (hΔc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hΔB : ∀ w ∈ ball c ρ, ‖Δ v w‖ ≤ B := fun w hw ↦ hB w (ball_subset_closedBall hw)
  have hqc : ContinuousOn q (closedBall c ρ) :=
    continuousOn_setIntegral_planarGreenKernelDisk_mul hΔm hΔB
  -- `v + q` has distributional Laplacian `Δv - Δv = 0` in the disc.
  have hvq : WeaklyHarmonicOn volume Ω (fun x ↦ v x + q x) := by
    have hloc : LocallyIntegrableOn (fun x ↦ v x + q x) Ω volume :=
      ((hvc.add hqc).mono ball_subset_closedBall).locallyIntegrableOn measurableSet_ball
    refine weaklyHarmonicOn_iff.2 ⟨hloc, fun φ ↦ ?_⟩
    have hvi := φ.integrable_laplacian_smul (μ := volume) le_top
      ((hvc.mono ball_subset_closedBall).locallyIntegrableOn measurableSet_ball)
    have hqi := φ.integrable_laplacian_smul (μ := volume) le_top
      ((hqc.mono ball_subset_closedBall).locallyIntegrableOn measurableSet_ball)
    simp only [smul_add]
    rw [integral_add hvi hqi, hv2.integral_laplacian_smul_eq_integral_smul_laplacian φ]
    simp only [smul_eq_mul, q]
    rw [integral_laplacian_mul_setIntegral_planarGreenKernelDisk_mul
      ((hΔc.integrableOn_compact (isCompact_closedBall c ρ)).mono_set ball_subset_closedBall)
      subset_rfl φ,
      add_neg_cancel]
  -- Hence `u = v + q - h` is harmonic in the disc, by Weyl's lemma.
  set u : ℂ → ℝ := fun x ↦ v x + q x - h x
  have huc : ContinuousOn u (closedBall c ρ) := (hvc.add hqc).sub hhc
  have hu : HarmonicOnNhd u (ball c ρ) :=
    (harmonicOnNhd_iff_weaklyHarmonicOn (huc.mono ball_subset_closedBall)).2
      (hvq.sub hh.weaklyHarmonicOn)
  -- `u` vanishes on the circle, so it vanishes on the closed disc.
  have hu0 : ∀ x ∈ sphere c ρ, u x = 0 := fun x hx ↦ by
    simp only [u, q, hhv hx, setIntegral_planarGreenKernelDisk_mul_eq_zero _ hx, add_zero,
      sub_self]
  have h₁ := hu.subharmonicOn.le_of_le_sphere huc (harmonicOnNhd_const 0) continuousOn_const
    (fun x hx ↦ (hu0 x hx).le) a ha
  have h₂ := hu.neg.subharmonicOn.le_of_le_sphere huc.neg (harmonicOnNhd_const 0)
    continuousOn_const (fun x hx ↦ by simp [hu0 x hx]) a ha
  simp only [u, Pi.neg_apply] at h₁ h₂
  linarith

/-- **Green's representation formula on a disc through the Poisson integral.** Let `v` be `C²` on
a neighbourhood of the closed disc `closedBall c ρ`. Then at every point `a` of the open disc

`v(a) = P_{c,ρ}[v](a) - ∫_D G(w, a) Δv(w) dw`,

where `P_{c,ρ}[v] = TauCeti.planarPoissonIntegral v c ρ` is the Poisson integral of the values of
`v` on the circle and `G = TauCeti.planarGreenKernelDisk c ρ` the Green kernel of the disc, with
pole `w`: `v` is the harmonic extension of its boundary values minus the Green potential of its
Laplacian. -/
theorem eq_planarPoissonIntegral_sub_setIntegral_planarGreenKernelDisk_mul_laplacian
    (hv : ∀ x ∈ closedBall c ρ, ContDiffAt ℝ 2 v x) {a : ℂ} (ha : a ∈ ball c ρ) :
    v a = planarPoissonIntegral v c ρ a -
      ∫ w in ball c ρ, planarGreenKernelDisk c ρ w a * Δ v w := by
  have hρ : 0 < ρ := pos_of_mem_ball ha
  obtain ⟨h, hh, hhc, hhv⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (c := c) (r := ρ) (g := v) fun y hy ↦
      (hv y (sphere_subset_closedBall hy)).continuousAt.continuousWithinAt
  -- `h` is the Poisson integral of its values on the circle, which are those of `v`.
  have hcl : HarmonicContOnCl h (ball c ρ) := ⟨hh, by rwa [closure_ball c hρ.ne']⟩
  rw [eq_sub_setIntegral_planarGreenKernelDisk_mul_laplacian hv hh hhc hhv
    (ball_subset_closedBall ha), ← hcl.circleAverage_poissonKernel_smul ha,
    ← planarPoissonIntegral_def, planarPoissonIntegral_congr_sphere (by rwa [abs_of_pos hρ])]

/-- **Jensen's formula for `C²` functions.** If `v` is `C²` on a neighbourhood of the closed disc
`closedBall c ρ`, then its value at the centre is its circle average minus the logarithmic
potential of its Laplacian:

`v(c) = circleAverage v c ρ - (2π)⁻¹ ∫_D log (ρ / ‖w - c‖) Δv(w) dw`. -/
theorem eq_circleAverage_sub_setIntegral_log_mul_laplacian (hρ : 0 ≤ ρ)
    (hv : ∀ x ∈ closedBall c ρ, ContDiffAt ℝ 2 v x) :
    v c = circleAverage v c ρ -
      (2 * Real.pi)⁻¹ * ∫ w in ball c ρ, Real.log (ρ / ‖w - c‖) * Δ v w := by
  rcases hρ.eq_or_lt with rfl | hρ
  · simp
  obtain ⟨h, hh, hhc, hhv⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (c := c) (r := ρ) (g := v) fun x hx ↦
      (hv x (sphere_subset_closedBall hx)).continuousAt.continuousWithinAt
  have hmean : h c = circleAverage v c ρ := by
    have hcl : HarmonicContOnCl h (ball c |ρ|) := by
      rw [abs_of_pos hρ]
      exact ⟨hh, by rwa [closure_ball c hρ.ne']⟩
    rw [← hcl.circleAverage_eq]
    exact circleAverage_congr_sphere (by rwa [abs_of_pos hρ])
  rw [eq_sub_setIntegral_planarGreenKernelDisk_mul_laplacian hv hh hhc hhv
    (mem_closedBall_self hρ.le), hmean, ← integral_const_mul]
  simp only [planarGreenKernelDisk_center_right, mul_assoc]

/-- **The Riesz mass bound from Jensen's formula.** If `v` is `C²` on a neighbourhood of the closed
disc `closedBall c R` and `Δv ≥ 0` on the open disc, then for `0 ≤ R' ≤ R` the mass of `Δv` on the
smaller disc `ball c R'` is controlled by the gap between the circle average of `v` and its value
at the centre:

`log (R / R') ∫_{ball c R'} Δv ≤ 2π (circleAverage v c R - v(c))`. -/
theorem log_div_mul_setIntegral_laplacian_le {R' R : ℝ} (hR' : 0 ≤ R') (hR'R : R' ≤ R)
    (hv : ∀ x ∈ closedBall c R, ContDiffAt ℝ 2 v x) (hΔ : ∀ x ∈ ball c R, 0 ≤ Δ v x) :
    Real.log (R / R') * ∫ w in ball c R', Δ v w ≤ 2 * Real.pi * (circleAverage v c R - v c) := by
  have hR : 0 ≤ R := hR'.trans hR'R
  have hΔc : ContinuousOn (Δ v) (closedBall c R) := fun x hx ↦
    (hv x hx).continuousAt_laplacian.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hΔc
  -- The logarithmic weight is `2π` times the Green kernel with pole at the centre.
  have hint : IntegrableOn (fun w ↦ Real.log (R / ‖w - c‖) * Δ v w) (ball c R) := by
    have h := (integrableOn_planarGreenKernelDisk_mul (c := c) (ρ := R)
      ((hΔc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
      (fun w hw ↦ hB w (ball_subset_closedBall hw)) (mem_closedBall_self hR)).const_mul
      (2 * Real.pi)
    refine IntegrableOn.congr_fun h (fun w _ ↦ ?_) measurableSet_ball
    simp only [planarGreenKernelDisk_center_right]
    field_simp
  have hΔint : IntegrableOn (Δ v) (ball c R') :=
    (hΔc.integrableOn_compact (isCompact_closedBall c R)).mono_set
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hR'R))
  have hJ := eq_circleAverage_sub_setIntegral_log_mul_laplacian hR hv
  calc Real.log (R / R') * ∫ w in ball c R', Δ v w
      = ∫ w in ball c R', Real.log (R / R') * Δ v w := (integral_const_mul _ _).symm
    _ ≤ ∫ w in ball c R', Real.log (R / ‖w - c‖) * Δ v w := by
        refine integral_mono_ae (hΔint.const_mul _) (hint.mono_set (ball_subset_ball hR'R)) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (volume.ae_ne c)] with w hw hwc
        have hd : 0 < ‖w - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hwc)
        have hwR' : ‖w - c‖ < R' := mem_ball_iff_norm.1 hw
        refine mul_le_mul_of_nonneg_right (Real.log_le_log (div_pos (by linarith) (by linarith))
          (div_le_div_of_nonneg_left hR hd hwR'.le)) (hΔ w (ball_subset_ball hR'R hw))
    _ ≤ ∫ w in ball c R, Real.log (R / ‖w - c‖) * Δ v w := by
        refine setIntegral_mono_set hint ?_ (Eventually.of_forall (ball_subset_ball hR'R))
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (volume.ae_ne c)] with w hw hwc
        have hd : 0 < ‖w - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hwc)
        exact mul_nonneg (Real.log_nonneg ((one_le_div hd).2 (mem_ball_iff_norm.1 hw).le))
          (hΔ w hw)
    _ = 2 * Real.pi * (circleAverage v c R - v c) := by
        rw [hJ]
        field_simp
        ring

end Representation

end TauCeti
