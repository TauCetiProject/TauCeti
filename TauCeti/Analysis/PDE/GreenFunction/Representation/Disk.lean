/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Disk
public import TauCeti.Analysis.PDE.GreenFunction.Representation.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DirichletBall
public import TauCeti.Analysis.PDE.PoissonIntegral.Rescaled
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential
import TauCeti.Analysis.PDE.GreenFunction.Representation.Jensen
import TauCeti.MeasureTheory.Integral.Kernel.Potential
import TauCeti.Topology.Algebra.Support

/-!
# Green's representation formula on a disk of any centre and radius

Let `B = B(c, R)` be a disk of `ℝ²`, identified with the disk `B(e c, R)` of `ℂ` by a linear
isometry `e : ℝ² ≃ ℂ`, and let `G(x, y) = TauCeti.planarGreenKernelDisk (e c) R (e x) (e y)` be its
Dirichlet Green kernel. Off the diagonal

`G(x, y) = Φ(e y - e x) - φ(x, y)`, `Φ(z) = -(2π)⁻¹ log ‖z‖`,

where the corrector `φ(x, y) = TauCeti.planarGreenCorrectorDisk (e c) R (e x) (e y)` is
`Φ(1 - conj x' * y') - (2π)⁻¹ log R` in the coordinates `x' = R⁻¹ • (e x - e c)` and
`y' = R⁻¹ • (e y - e c)`.

This file proves that the Green kernel inverts the Dirichlet Laplacian on `B`: the weak solution
`u ∈ H¹₀(B)` of `-Δu = f` in `B`, `u = 0` on `∂B`, is

`u(x) = ∫_B G(x, y) f(y) dy`

for almost every `x ∈ B`, for every `f ∈ L²(B)`
(`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_setIntegral_planarGreenKernelDisk_mul`). This is
the two-dimensional case of Green's representation formula, whose kernel is logarithmic; for the
other dimensions see
`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_setIntegral_rescaledBallGreenKernel_mul`.
The kernel does not depend on the choice of `e`, since `‖e x - e y‖ = ‖x - y‖` and
`‖1 - conj x' * y'‖² = 1 - 2 ⟪x', y'⟫ + ‖x'‖² ‖y'‖²`.

For `c = 0` and `R = 1`, `G(x, y)` is the Green kernel `TauCeti.planarGreenKernel (e x) (e y)` of
the unit disk (`TauCeti.planarGreenKernelDisk_zero_one`).

## Smooth data

Let `f` be of class `C²` with `tsupport f ⊆ B`. Its Newtonian potential in the coordinates `e` is
`V = (Φ ∘ e) ⋆ f`, so `-ΔV = f` (`TauCeti.laplacian_planarNewtonianKernel_comp_convolution`). The
corrector term `h(x) = ∫ φ(x, y) f(y) dy` is harmonic in `B` and continuous on the closed disk, and
since `φ(x, y) = Φ(e y - e x)` for `x` on the circle, `h = V` there. So the weak solution is `V - h`
(`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_sub_of_laplacian_eq_neg`), which is the Green
potential of `f`
(`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_integral_planarGreenKernelDisk_mul`).

## Functions of class `C²`

A function `v` of class `C²` on a neighbourhood of the closed disk is the Poisson integral of its
values on the circle minus the Green potential of its Laplacian,
`v(x) = P[v](x) - ∫_B G(x, y) Δv(y) dy` for `x ∈ B`
(`TauCeti.eq_rescaledBallPoissonIntegral_sub_setIntegral_planarGreenKernelDisk_mul_laplacian`). This
is Green's representation formula on the disks of `ℂ`
(`TauCeti.eq_sub_setIntegral_planarGreenKernelDisk_mul_laplacian`) read in the coordinates `e`,
whose Laplacian and Lebesgue measure are those of `ℝ²`; the harmonic function with the boundary
values of `v` is their Poisson integral
(`TauCeti.eqOn_rescaledBallPoissonIntegral_of_harmonicOnNhd`).

## Data in `L²(B)`

At distinct points of the disk `|G(x, y)| ≤ |Φ(e (x - y))| + |(2π)⁻¹ log (2R)|`
(`TauCeti.abs_planarGreenKernelDisk_comp_le`, from `TauCeti.abs_planarGreenKernelDisk_le`). As `Φ`
is locally integrable, the Green operator acts on `L¹(B)`
(`TauCeti.integrable_planarGreenKernelDisk_mul`), and since `G` is symmetric
(`TauCeti.planarGreenKernelDisk_comm`) the representation for smooth data extends to `L²(B)` by
duality (`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_setIntegral_mul_of_forall_contDiff`).

## Main declarations

* `TauCeti.harmonicOnNhd_integral_planarGreenCorrectorDisk_mul`,
  `TauCeti.continuousOn_integral_planarGreenCorrectorDisk_mul`,
  `TauCeti.integral_planarGreenCorrectorDisk_mul_eq_convolution`: the harmonic correction and its
  boundary values.
* `TauCeti.integral_planarGreenKernelDisk_mul_eq_sub`: the Green potential is the corrected
  Newtonian potential.
* `TauCeti.measurable_planarGreenKernelDisk_comp`, `TauCeti.abs_planarGreenKernelDisk_comp_le`: the
  Green kernel in the coordinates `e` is measurable and dominated by `|Φ(e (x - y))|` up to a
  constant.
* `TauCeti.integrable_planarGreenKernelDisk_mul`: the Green operator on `L¹(B)`.
* `TauCeti.eq_rescaledBallPoissonIntegral_sub_setIntegral_planarGreenKernelDisk_mul_laplacian`:
  Green's representation of functions of class `C²` on the closed disk.
* `TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_integral_planarGreenKernelDisk_mul`: the
  representation for data of class `C²` supported in the disk.
* `TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_setIntegral_planarGreenKernelDisk_mul`: the
  representation for data in `L²(B)`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.2.4 (Green's function, and
  Theorem 12 on the representation formula).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Sections 2.4 and 2.5.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology
open scoped Convolution

variable (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ)

/-- A linear isometry `e : ℝ² ≃ ℂ` carries the distance to `c` to the distance to `e c`. -/
private theorem norm_map_sub_map (x c : EuclideanSpace ℝ (Fin 2)) : ‖e x - e c‖ = ‖x - c‖ := by
  rw [← map_sub, e.norm_map]

/-! ### The Green operator on `L¹` of the disk -/

section Integrals

/-- The Green kernel of a disk in the coordinates `e` is jointly measurable. -/
theorem measurable_planarGreenKernelDisk_comp (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 2) ↦
      planarGreenKernelDisk (e c) R (e x) (e y)) :=
  (measurable_planarGreenKernelDisk (e c) R).comp
    (e.continuous.measurable.prodMap e.continuous.measurable)

/-- **The Green kernel of a disk is dominated by the logarithmic kernel.** At distinct points of
the disk `B(c, R)`, `|G(x, y)| ≤ |Φ(e (x - y))| + |(2π)⁻¹ log (2R)|`. -/
theorem abs_planarGreenKernelDisk_comp_le (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    ∀ x ∈ ball c R, ∀ y ∈ ball c R, x ≠ y →
      |planarGreenKernelDisk (e c) R (e x) (e y)| ≤
        |(planarNewtonianKernel ∘ e) (x - y)| + |(2 * Real.pi)⁻¹ * Real.log (2 * R)| := by
  intro x hx y hy hxy
  have h := abs_planarGreenKernelDisk_le (c := e c)
    ((norm_map_sub_map e x c).trans_le (mem_ball_iff_norm.1 hx).le)
    ((norm_map_sub_map e y c).trans_le (mem_ball_iff_norm.1 hy).le) (e.injective.ne hxy.symm)
  rwa [planarNewtonianKernel_sub_comm, ← map_sub] at h

/-- **The Green operator on `L¹` of a disk.** For `g` integrable on the disk `B(c, R)` of `ℝ²`,
the function `(x, y) ↦ G(x, y) g(y)` is integrable on the square of the disk. -/
theorem integrable_planarGreenKernelDisk_mul {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : IntegrableOn g (ball c R)) :
    Integrable (Function.uncurry fun x y ↦ planarGreenKernelDisk (e c) R (e x) (e y) * g y)
      ((volume.restrict (ball c R)).prod (volume.restrict (ball c R))) :=
  (locallyIntegrable_planarNewtonianKernel_comp e).integrable_uncurry_mul_of_abs_le
    measurableSet_ball isBounded_ball
    (measurable_planarGreenKernelDisk_comp e c R).aestronglyMeasurable
    (abs_planarGreenKernelDisk_comp_le e c R) hg

end Integrals

/-! ### The Newtonian potential and the harmonic correction -/

section Smooth

variable {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- The corrector in the coordinates `e` is jointly smooth wherever
`‖x - c‖ * ‖y - c‖ ≠ R ^ 2`. -/
private theorem contDiffOn_planarGreenCorrectorDisk_comp {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      planarGreenCorrectorDisk (e c) R (e p.1) (e p.2)) {p | ‖p.1 - c‖ * ‖p.2 - c‖ ≠ R ^ 2} :=
  (contDiffOn_planarGreenCorrectorDisk (e c) R).comp
    ((e.contDiff.comp contDiff_fst).prodMk (e.contDiff.comp contDiff_snd)).contDiffOn
    fun p hp ↦ by
      simpa only [mem_ofPred_eq, Function.comp_apply, norm_map_sub_map] using hp

/-- The set on which the corrector is smooth is open. -/
private theorem isOpen_setOf_norm_sub_mul_norm_sub_ne :
    IsOpen {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      ‖p.1 - c‖ * ‖p.2 - c‖ ≠ R ^ 2} :=
  isOpen_ne_fun (by fun_prop) continuous_const

/-- The integrand `φ(x, y) f(y)` of the harmonic correction is continuous on
`closedBall c R × ℝ²`. -/
private theorem continuousOn_planarGreenCorrectorDisk_mul (hf : Continuous f)
    (hsupp : tsupport f ⊆ ball c R) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      planarGreenCorrectorDisk (e c) R (e p.1) (e p.2) * f p.2) (closedBall c R ×ˢ univ) := by
  simpa only [smul_eq_mul] using hf.continuousOn_smul_comp_snd_of_continuousAt
    (F := fun p ↦ planarGreenCorrectorDisk (e c) R (e p.1) (e p.2)) fun x hx y hy ↦
      (contDiffOn_planarGreenCorrectorDisk_comp e (k := 0)).continuousOn.continuousAt
        (isOpen_setOf_norm_sub_mul_norm_sub_ne.mem_nhds
          (norm_sub_mul_norm_sub_lt_sq hx (hsupp hy)).ne)

/-- **The harmonic correction is continuous up to the boundary.** For `f` continuous with
`tsupport f` inside `B(c, R)`, `x ↦ ∫ φ(x, y) f(y) dy` is continuous on the closed disk. -/
theorem continuousOn_integral_planarGreenCorrectorDisk_mul (hf : Continuous f)
    (hsupp : tsupport f ⊆ ball c R) :
    ContinuousOn (fun x ↦ ∫ y, planarGreenCorrectorDisk (e c) R (e x) (e y) * f y)
      (closedBall c R) :=
  continuousOn_integral_of_compact_support
    (HasCompactSupport.of_tsupport_subset_ball hsupp)
    (continuousOn_planarGreenCorrectorDisk_mul e hf hsupp) fun _ _ _ hy => by
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

/-- **The harmonic correction is harmonic.** For `f` continuous with `tsupport f` inside
`B(c, R)`, `x ↦ ∫ φ(x, y) f(y) dy` is harmonic in `B(c, R)`. -/
theorem harmonicOnNhd_integral_planarGreenCorrectorDisk_mul (hf : Continuous f)
    (hsupp : tsupport f ⊆ ball c R) :
    HarmonicOnNhd (fun x ↦ ∫ y, planarGreenCorrectorDisk (e c) R (e x) (e y) * f y)
      (ball c R) := by
  refine harmonicOnNhd_integral_mul_of_contDiffOn
    (F := fun p ↦ planarGreenCorrectorDisk (e c) R (e p.1) (e p.2)) hf
    (HasCompactSupport.of_tsupport_subset_ball hsupp) isOpen_setOf_norm_sub_mul_norm_sub_ne
    (contDiffOn_planarGreenCorrectorDisk_comp e) isOpen_ball
    (fun x hx y hy ↦ (norm_sub_mul_norm_sub_lt_sq (ball_subset_closedBall hx) (hsupp hy)).ne)
    fun y hy x hx ↦ ?_
  -- By symmetry the corrector is harmonic in its first variable.
  simp_rw [planarGreenCorrectorDisk_comm _ _ _ (e y)]
  exact (harmonicAt_comp_linearIsometryEquiv_right_iff e).2
    (harmonicOnNhd_planarGreenCorrectorDisk
      ((norm_map_sub_map e y c).trans_lt (mem_ball_iff_norm.1 (hsupp hy))) _
      (mem_ball_iff_norm.2 ((norm_map_sub_map e x c).trans_lt (mem_ball_iff_norm.1 hx))))

/-- **Boundary values of the harmonic correction.** On the circle `‖x - c‖ = R` the corrector is
the logarithmic kernel, so for `f` supported in `B(c, R)` the harmonic correction equals the
Newtonian potential `(Φ ∘ e) ⋆ f` there. -/
theorem integral_planarGreenCorrectorDisk_mul_eq_convolution
    (hsupp : Function.support f ⊆ ball c R) {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x - c‖ = R) :
    ∫ y, planarGreenCorrectorDisk (e c) R (e x) (e y) * f y =
      ((planarNewtonianKernel ∘ e) ⋆ f) x := by
  rcases eq_or_ne R 0 with rfl | hR
  · -- A disk of radius zero is empty, so `f = 0`.
    obtain rfl : f = 0 := Function.support_eq_empty_iff.1 (by simpa using hsupp)
    simp
  rw [planarNewtonianKernel_comp_convolution_apply]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rcases eq_or_ne y x with rfl | hyx
  · -- `f` vanishes on the circle.
    rw [Function.notMem_support.1 fun h ↦ (mem_ball_iff_norm.1 (hsupp h)).ne hx, mul_zero, mul_zero]
  · rw [planarGreenCorrectorDisk_eq_planarNewtonianKernel_sub_of_norm_sub_eq_left hR
      ((norm_map_sub_map e x c).trans hx) (e.injective.ne hyx)]

/-- **The Green potential is the corrected Newtonian potential.** For `f` continuous with
`tsupport f` inside `B(c, R)` and `x` in the closed disk,
`∫ G(x, y) f(y) dy = ((Φ ∘ e) ⋆ f)(x) - ∫ φ(x, y) f(y) dy`. The subtracted term is harmonic in the
disk, continuous on its closure and equal to `(Φ ∘ e) ⋆ f` on the circle. -/
theorem integral_planarGreenKernelDisk_mul_eq_sub (hf : Continuous f)
    (hsupp : tsupport f ⊆ ball c R) {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x - c‖ ≤ R) :
    ∫ y, planarGreenKernelDisk (e c) R (e x) (e y) * f y =
      ((planarNewtonianKernel ∘ e) ⋆ f) x -
        ∫ y, planarGreenCorrectorDisk (e c) R (e x) (e y) * f y := by
  rcases eq_or_ne R 0 with rfl | hR
  · -- A disk of radius zero is empty, so `f = 0`.
    obtain rfl : f = 0 := tsupport_eq_empty_iff.1 (by simpa using hsupp)
    simp
  have hc : HasCompactSupport f := HasCompactSupport.of_tsupport_subset_ball hsupp
  have h1 : Integrable fun y => planarNewtonianKernel (e y - e x) * f y := by
    refine (hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (locallyIntegrable_planarNewtonianKernel_comp e) hf x).integrable_swap.congr
      (Eventually.of_forall fun y => ?_)
    simp [planarNewtonianKernel_sub_comm (e x)]
  have h2 : Integrable fun y => planarGreenCorrectorDisk (e c) R (e x) (e y) * f y := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hc.mul_left
    exact (continuousOn_planarGreenCorrectorDisk_mul e hf hsupp).comp_continuous
      (continuous_const.prodMk continuous_id) fun _ => ⟨mem_closedBall_iff_norm.2 hx, mem_univ _⟩
  rw [planarNewtonianKernel_comp_convolution_apply, ← integral_sub h1 h2]
  -- The kernels agree off the diagonal, a null set.
  refine integral_congr_ae ((volume.ae_ne x).mono fun y hy ↦ ?_)
  simp only [planarGreenKernelDisk_eq_sub_planarGreenCorrectorDisk hR (e.injective.ne hy), sub_mul]

end Smooth

/-! ### Functions of class `C²` -/

section Laplacian

variable {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- **Green's representation formula on a disk.** Let `B = B(c, R)` be a disk of `ℝ²` and
`G(x, y) = TauCeti.planarGreenKernelDisk (e c) R (e x) (e y)` its Green kernel. A function `v` of
class `C²` on a neighbourhood of the closed disk is the Poisson integral of its values on the circle
minus the Green potential of its Laplacian:

`v(x) = P_{c,R}[v](x) - ∫_B G(x, y) Δv(y) dy` for `x ∈ B`.

This is the two-dimensional counterpart of
`TauCeti.eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel_mul_laplacian`,
which excludes `n = 2`, where `TauCeti.ballGreenKernel` vanishes identically
(`TauCeti.ballGreenKernel_two`). -/
theorem eq_rescaledBallPoissonIntegral_sub_setIntegral_planarGreenKernelDisk_mul_laplacian
    (hv : ∀ x ∈ closedBall c R, ContDiffAt ℝ 2 v x) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ball c R) :
    v x = rescaledBallPoissonIntegral c R v x -
      ∫ y in ball c R, planarGreenKernelDisk (e c) R (e x) (e y) * Δ v y := by
  have hR : 0 < R := pos_of_mem_ball hx
  -- The harmonic extension `h` of the boundary values of `v` is their Poisson integral.
  obtain ⟨h, hh, hhc, hhv⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (c := c) (r := R) (g := v) fun y hy ↦
      (hv y (sphere_subset_closedBall hy)).continuousAt.continuousWithinAt
  have hball : e.symm ⁻¹' ball c R = ball (e c) R := by
    rw [LinearIsometryEquiv.preimage_ball, LinearIsometryEquiv.symm_symm]
  have hball' : e ⁻¹' ball (e c) R = ball c R := by
    rw [LinearIsometryEquiv.preimage_ball, LinearIsometryEquiv.symm_apply_apply]
  have hdist (z : ℂ) : dist (e.symm z) c = dist z (e c) := by
    rw [← e.dist_map, LinearIsometryEquiv.apply_symm_apply]
  have hcl : MapsTo e.symm (closedBall (e c) R) (closedBall c R) := fun z hz ↦
    (hdist z).trans_le hz
  -- Green's representation on the disk of `ℂ` for `v ∘ e.symm` and `h ∘ e.symm`.
  have hrep := eq_sub_setIntegral_planarGreenKernelDisk_mul_laplacian (c := e c) (ρ := R)
    (v := v ∘ e.symm) (h := h ∘ e.symm)
    (fun z hz ↦ (hv _ (hcl hz)).comp z e.symm.contDiff.contDiffAt)
    (by rw [← hball]; exact (harmonicOnNhd_comp_linearIsometryEquiv_right_iff e.symm).2 hh)
    (hhc.comp e.symm.continuous.continuousOn hcl)
    (fun z hz ↦ hhv ((hdist z).trans hz))
    (a := e x) (by simpa using ball_subset_closedBall hx)
  rw [laplacian_comp_linearIsometryEquiv_right] at hrep
  simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] at hrep
  -- The substitution `z = e y` carries the integral over the disk of `ℂ` to that of `ℝ²`.
  have hsub : ∫ z in ball (e c) R, planarGreenKernelDisk (e c) R z (e x) * Δ v (e.symm z) =
      ∫ y in ball c R, planarGreenKernelDisk (e c) R (e x) (e y) * Δ v y := by
    rw [← (e.measurePreserving).setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding,
      hball']
    refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
    simp [planarGreenKernelDisk_comm _ _ (e y)]
  rw [hrep, hsub, eqOn_rescaledBallPoissonIntegral_of_harmonicOnNhd two_ne_zero hhc hh hx,
    rescaledBallPoissonIntegral_congr hR.le hhv]

end Laplacian

/-! ### Weak solutions of the Dirichlet problem -/

namespace PDE

open TopologicalSpace

variable {Omega : Opens (EuclideanSpace ℝ (Fin 2))} {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ}

/-- **Green's representation formula on a disk for smooth data.** Let `f` be of class `C²` with
`tsupport f` inside the disk `B = B(c, R)` of `ℝ²`. The weak solution `u ∈ H¹₀(B)` of `-Δu = f` in
`B`, `u = 0` on `∂B`, is the Green potential of `f`: `u(x) = ∫ G(x, y) f(y) dy` for almost every
`x ∈ B`, where `G(x, y) = TauCeti.planarGreenKernelDisk (e c) R (e x) (e y)`. -/
theorem IsWeakSolutionDirichlet.value_ae_eq_integral_planarGreenKernelDisk_mul
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f) (hsupp : tsupport f ⊆ ball c R)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 2))) = ball c R)
    {g : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))}
    (hg : g =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))] f)
    {u : W1p0 volume Omega 2} (hu : IsWeakSolutionDirichlet (fun _ => 1) 0 0 g u) :
    W1p.value (u : W1p volume Omega 2)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x => ∫ y, planarGreenKernelDisk (e c) R (e x) (e y) * f y := by
  have hc : HasCompactSupport f := HasCompactSupport.of_tsupport_subset_ball hsupp
  have hV := contDiff_planarNewtonianKernel_comp_convolution e hf hc
  refine (hu.value_ae_eq_sub_of_laplacian_eq_neg hV.contDiffOn hV.continuous.continuousOn
    (fun x _ => congrFun (laplacian_planarNewtonianKernel_comp_convolution e hf hc) x)
    (harmonicOnNhd_integral_planarGreenCorrectorDisk_mul e hf.continuous hsupp)
    (continuousOn_integral_planarGreenCorrectorDisk_mul e hf.continuous hsupp)
    (fun x hx => integral_planarGreenCorrectorDisk_mul_eq_convolution e
      (subset_closure.trans hsupp) (mem_sphere_iff_norm.1 hx)) hΩ hg).trans ?_
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
  rw [hΩ, mem_ball_iff_norm] at hx
  exact (integral_planarGreenKernelDisk_mul_eq_sub e hf.continuous hsupp hx.le).symm

/-- **Green's representation formula on a disk.** Let `B = B(c, R)` be a disk of `ℝ²` and
`G(x, y) = TauCeti.planarGreenKernelDisk (e c) R (e x) (e y)` its Green kernel. For every
`f ∈ L²(B)`, the weak solution `u ∈ H¹₀(B)` of `-Δu = f` in `B`, `u = 0` on `∂B`, is the Green
potential of `f`:

`u(x) = ∫_B G(x, y) f(y) dy` for almost every `x ∈ B`. -/
theorem IsWeakSolutionDirichlet.value_ae_eq_setIntegral_planarGreenKernelDisk_mul
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 2))) = ball c R)
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))}
    {u : W1p0 volume Omega 2} (hu : IsWeakSolutionDirichlet (fun _ => 1) 0 0 f u) :
    W1p.value (u : W1p volume Omega 2)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x => ∫ y in ball c R, planarGreenKernelDisk (e c) R (e x) (e y) * f y := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 (hΩ ▸ measure_ball_lt_top.ne)
  have hf : IntegrableOn f (ball c R) := by
    rw [← hΩ]
    exact (Lp.memLp f).integrable one_le_two
  have hGf := integrable_planarGreenKernelDisk_mul e hf
  rw [← hΩ] at hGf ⊢
  exact hu.value_ae_eq_setIntegral_mul_of_forall_contDiff hΩ.le
    (fun x y => planarGreenKernelDisk_comm (e c) R (e x) (e y))
    (fun ψ hψ _ hψsupp g hg w hw => hw.value_ae_eq_integral_planarGreenKernelDisk_mul e
      (hψ.of_le (by simp)) (hΩ ▸ hψsupp) hΩ hg) hGf

end PDE

end TauCeti
