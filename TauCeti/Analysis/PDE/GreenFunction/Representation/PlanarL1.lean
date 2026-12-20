/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
public import TauCeti.Analysis.PDE.GreenFunction.Disk
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.PDE.GreenFunction.PoleContinuity
import TauCeti.Analysis.PDE.GreenFunction.Representation.Jensen
import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-!
# Green potentials on a disc as `L¹` functions, and mollified Riesz measures

Let `D = ball c R` be a disc of `ℂ` and `G = TauCeti.planarGreenKernelDisk c R` its Dirichlet Green
kernel, with `G(y, x)` the kernel with pole `y` evaluated at `x`. This file packages the kernel as
the map `y ↦ 1_D(y) G(y, ·)` from `ℂ` to `L¹(D)` (`TauCeti.planarGreenKernelDiskL1`), and proves:

* it is continuous (`TauCeti.continuous_planarGreenKernelDiskL1`), which is the continuity of the
  disc kernel in its pole in `L¹(D)`
  (`TauCeti.tendsto_setIntegral_abs_indicator_planarGreenKernelDisk_sub`) stated for the bundled
  map, and it is supported in the closed disc;
* its norm is the torsion function of the disc,
  `‖G(y, ·)‖_{L¹(D)} = (R² - ‖y - c‖²) / 4` for `y ∈ D`
  (`TauCeti.norm_planarGreenKernelDiskL1`), so `G(y, ·) → 0` in `L¹(D)` as the pole tends to the
  circle;
* its integral against a measure `ν` with a density `f` is the Green potential
  `x ↦ ∫_D G(y, x) f(y) dν(y)` (`TauCeti.coeFn_integral_smul_planarGreenKernelDiskL1`).

The application is to the Riesz representation `u = P[u] - ∫_D G(y, ·) dμ_u(y)` of a subharmonic
function `u` with Riesz measure `μ_u`, obtained from Green's representation
`TauCeti.eq_sub_setIntegral_planarGreenKernelDisk_mul_laplacian` of its smooth mollifications
`ρ_ε ⋆ u`. Let `u` be locally integrable on an open `Ω ⊇ closedBall c R` with distributional
Laplacian a measure `ν` on `Ω`, finite on compact sets, and let `ρ_ε` be smooth nonnegative kernels
of integral `1` with shrinking supports, for instance normalized bumps or the radial kernels that
mollify a subharmonic function from above. The Laplacians of the mollifications converge to `ν`
against continuous `L¹(D)`-valued functions with compact support in `Ω`
(`TauCeti.tendsto_integral_laplacian_convolution_smul`), so the Green potentials
`x ↦ ∫_D G(y, x) Δ(ρ_ε ⋆ u)(y) dy` converge in `L¹(D)` to the Green potential
`x ↦ ∫_D G(y, x) dν(y)` of `ν` on `D`
(`TauCeti.tendsto_setIntegral_abs_setIntegral_planarGreenKernelDisk_mul_laplacian_convolution_sub`),
hence almost everywhere along a subsequence
(`TauCeti.exists_seq_tendsto_ae_setIntegral_planarGreenKernelDisk_mul_laplacian_convolution`).

In dimensions other than two the Green kernel of the unit ball, `TauCeti.ballGreenKernel`, has the
same structure as an `L¹`-valued map (`TauCeti.ballGreenKernelL1`); in dimension two that kernel
vanishes identically, and the kernel of a disc is `TauCeti.planarGreenKernelDisk`.

## Main declarations

* `TauCeti.planarGreenKernelDiskL1`: the map `y ↦ 1_D(y) G(y, ·)` from `ℂ` to `L¹(D)`.
* `TauCeti.continuous_planarGreenKernelDiskL1`, `TauCeti.hasCompactSupport_planarGreenKernelDiskL1`:
  it is continuous with compact support.
* `TauCeti.norm_planarGreenKernelDiskL1`: its norm is the torsion function of the disc.
* `TauCeti.coeFn_integral_smul_planarGreenKernelDiskL1`,
  `TauCeti.coeFn_integral_planarGreenKernelDiskL1`: its integrals against measures are Green
  potentials.
* `TauCeti.tendsto_integral_laplacian_convolution_smul_planarGreenKernelDiskL1`,
  `TauCeti.tendsto_setIntegral_abs_setIntegral_planarGreenKernelDisk_mul_laplacian_convolution_sub`:
  the Green potentials of the mollified Riesz measures converge in `L¹(D)`.
* `TauCeti.exists_seq_tendsto_ae_setIntegral_planarGreenKernelDisk_mul_laplacian_convolution`: along
  a subsequence, they converge almost everywhere in `D`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4 (Proposition 4.22,
  the Riesz representation on balls).
* The mollification step follows the convergence of the Green potentials of mollified Riesz
  measures for the Green kernel of the unit ball in Tau Ceti PR 17461,
  https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/17461, adapted here to discs of `ℂ`.
-/

public section

namespace TauCeti

open ContinuousLinearMap InnerProductSpace Laplacian Metric MeasureTheory Set Filter Topology
open scoped Convolution Distributions ENNReal

variable {c : ℂ} {R : ℝ}

/-! ### The disc kernel as an `L¹`-valued map -/

section L1

/-- The function `1_D(y) G(y, ·)` is integrable on the disc `D` for every pole `y`. -/
private theorem integrableOn_indicator_planarGreenKernelDisk (c : ℂ) (R : ℝ) (y : ℂ) :
    IntegrableOn ((ball c R).indicator (planarGreenKernelDisk c R) y) (ball c R) := by
  by_cases hy : y ∈ ball c R
  · rw [indicator_of_mem hy]
    exact integrableOn_planarGreenKernelDisk (ball_subset_closedBall hy)
  · rw [indicator_of_notMem hy]
    exact integrableOn_zero

/-- **The Green kernel of a disc as an `L¹`-valued map.** The map `y ↦ 1_D(y) G(y, ·)` from `ℂ` to
`L¹(D)`, where `D = ball c R` and `G = TauCeti.planarGreenKernelDisk c R` is its Green kernel, with
pole `y`. As `G(y, ·)` vanishes when the pole is on the circle, `1_D(y) G(y, ·)` is `G(y, ·)` on the
closed disc and `0` outside it. -/
noncomputable def planarGreenKernelDiskL1 (c : ℂ) (R : ℝ) (y : ℂ) :
    Lp ℝ 1 (volume.restrict (ball c R)) :=
  (integrableOn_indicator_planarGreenKernelDisk c R y).toL1 _

/-- The element `TauCeti.planarGreenKernelDiskL1 c R y` of `L¹(D)` is the function
`1_D(y) G(y, ·)`. -/
theorem coeFn_planarGreenKernelDiskL1 (c : ℂ) (R : ℝ) (y : ℂ) :
    planarGreenKernelDiskL1 c R y =ᵐ[volume.restrict (ball c R)]
      (ball c R).indicator (planarGreenKernelDisk c R) y :=
  Integrable.coeFn_toL1 _

/-- For a pole in the closed disc, `TauCeti.planarGreenKernelDiskL1 c R y` is the function
`G(y, ·)`. -/
theorem coeFn_planarGreenKernelDiskL1_of_mem_closedBall {y : ℂ} (hy : y ∈ closedBall c R) :
    planarGreenKernelDiskL1 c R y =ᵐ[volume.restrict (ball c R)] planarGreenKernelDisk c R y := by
  filter_upwards [coeFn_planarGreenKernelDiskL1 c R y, ae_restrict_mem measurableSet_ball]
    with x h hx
  rw [h]
  by_cases hyD : y ∈ ball c R
  · rw [indicator_of_mem hyD]
  · -- The pole lies on the circle, where the kernel vanishes.
    have hyR : ‖y - c‖ = R :=
      (mem_closedBall_iff_norm.1 hy).antisymm (not_lt.1 fun h ↦ hyD (mem_ball_iff_norm.2 h))
    rw [indicator_of_notMem hyD, Pi.zero_apply, planarGreenKernelDisk_comm,
      planarGreenKernelDisk_eq_zero_of_norm_sub_eq (pos_of_mem_ball hx) hyR]

/-- Outside the open disc, `TauCeti.planarGreenKernelDiskL1 c R y` is zero. -/
@[simp]
theorem planarGreenKernelDiskL1_of_notMem_ball {y : ℂ} (hy : y ∉ ball c R) :
    planarGreenKernelDiskL1 c R y = 0 := by
  refine Lp.ext_iff.2 ((coeFn_planarGreenKernelDiskL1 c R y).trans ?_)
  rw [indicator_of_notMem hy]
  exact (Lp.coeFn_zero ..).symm

/-- **The `L¹` norm of the disc kernel is the torsion function.** For a pole `y` in the disc
`D = ball c R`, `‖G(y, ·)‖_{L¹(D)} = (R² - ‖y - c‖²) / 4`, the solution of `-Δv = 1` in `D`
vanishing on the circle; outside the disc the norm is `0`. -/
theorem norm_planarGreenKernelDiskL1 (c : ℂ) (R : ℝ) (y : ℂ) :
    ‖planarGreenKernelDiskL1 c R y‖ =
      (ball c R).indicator (fun y ↦ (R ^ 2 - ‖y - c‖ ^ 2) / 4) y := by
  by_cases hy : y ∈ ball c R
  swap
  · rw [planarGreenKernelDiskL1_of_notMem_ball hy, indicator_of_notMem hy, norm_zero]
  rw [indicator_of_mem hy, L1.norm_eq_integral_norm]
  have hy' := mem_ball_iff_norm.1 hy
  -- Green's representation of `v = (R² - ‖· - c‖²) / 4`, with `Δv = -1` and `v = 0` on the circle.
  set v : ℂ → ℝ := fun z ↦ (R ^ 2 - ‖z - c‖ ^ 2) / 4
  have hsq : ContDiff ℝ 2 fun z : ℂ ↦ ‖z - c‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hv : ContDiff ℝ 2 v := (contDiff_const.sub hsq).div_const 4
  have hΔv (z : ℂ) : Δ v z = -1 := by
    have h : v = (fun _ ↦ R ^ 2 / 4) + (-(1 / 4 : ℝ)) • fun z : ℂ ↦ ‖z - c‖ ^ 2 := by
      ext z
      simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h₂ : ContDiffAt ℝ 2 ((-(1 / 4 : ℝ)) • fun z : ℂ ↦ ‖z - c‖ ^ 2) z :=
      (hsq.const_smul (-(1 / 4 : ℝ))).contDiffAt
    rw [h, contDiffAt_const.laplacian_add h₂, laplacian_const,
      laplacian_smul _ hsq.contDiffAt, laplacian_norm_sub_sq, Complex.finrank_real_complex]
    norm_num
  have hrep := eq_sub_setIntegral_planarGreenKernelDisk_mul_laplacian (c := c) (ρ := R)
    (fun z _ ↦ hv.contDiffAt) (harmonicOnNhd_const 0) continuousOn_const
    (fun z hz ↦ by simp [v, mem_sphere_iff_norm.1 hz]) (ball_subset_closedBall hy)
  simp only [hΔv, mul_neg, mul_one, integral_neg, zero_sub, neg_neg, v] at hrep
  rw [hrep]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_planarGreenKernelDiskL1_of_mem_closedBall (ball_subset_closedBall hy),
    ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (volume.ae_ne y)] with x h hx hxy
  rw [h, Real.norm_of_nonneg (planarGreenKernelDisk_nonneg hy'.le
    (mem_ball_iff_norm.1 hx).le hxy), planarGreenKernelDisk_comm]

/-- By symmetry of the kernel, `1_D(y) G(y, x) = 1_D(y) G(x, y)`. -/
private theorem indicator_comm_planarGreenKernelDisk (x y : ℂ) :
    (ball c R).indicator (planarGreenKernelDisk c R) y x =
      (ball c R).indicator (planarGreenKernelDisk c R x) y := by
  by_cases hy : y ∈ ball c R
  · rw [indicator_of_mem hy, indicator_of_mem hy, planarGreenKernelDisk_comm]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, Pi.zero_apply]

/-- **The Green kernel of a disc is a continuous `L¹`-valued map.** The map `y ↦ 1_D(y) G(y, ·)`
from `ℂ` to `L¹(D)` is continuous; in particular `G(y, ·) → 0` in `L¹(D)` as the pole `y` tends to
the circle. -/
theorem continuous_planarGreenKernelDiskL1 (c : ℂ) (R : ℝ) :
    Continuous (planarGreenKernelDiskL1 c R) := by
  refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine (tendsto_setIntegral_abs_indicator_planarGreenKernelDisk_sub c R y₀).congr fun y ↦ ?_
  rw [L1.dist_eq_integral_dist]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_planarGreenKernelDiskL1 c R y, coeFn_planarGreenKernelDiskL1 c R y₀]
    with x h₁ h₂
  rw [h₁, h₂, Real.dist_eq, indicator_comm_planarGreenKernelDisk,
    indicator_comm_planarGreenKernelDisk]

/-- The map `y ↦ 1_D(y) G(y, ·)` is supported in the closed disc. -/
theorem tsupport_planarGreenKernelDiskL1_subset (c : ℂ) (R : ℝ) :
    tsupport (planarGreenKernelDiskL1 c R) ⊆ closedBall c R :=
  closure_minimal ((Function.support_subset_iff'.2 fun _ ↦
    planarGreenKernelDiskL1_of_notMem_ball).trans ball_subset_closedBall) isClosed_closedBall

/-- The map `y ↦ 1_D(y) G(y, ·)` has compact support. -/
theorem hasCompactSupport_planarGreenKernelDiskL1 (c : ℂ) (R : ℝ) :
    HasCompactSupport (planarGreenKernelDiskL1 c R) :=
  (isCompact_closedBall c R).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_planarGreenKernelDiskL1_subset c R)

/-- If `f` is integrable on the disc `D` for a measure `ν`, then `y ↦ f(y) 1_D(y) G(y, ·)` is an
integrable `L¹(D)`-valued function for `ν`. -/
theorem integrable_smul_planarGreenKernelDiskL1 {ν : Measure ℂ} {f : ℂ → ℝ}
    (hf : IntegrableOn f (ball c R) ν) :
    Integrable (fun y ↦ f y • planarGreenKernelDiskL1 c R y) ν :=
  (hf.smul_continuousOn_of_subset (continuous_planarGreenKernelDiskL1 c R).continuousOn
    measurableSet_ball (isCompact_closedBall c R)
    ball_subset_closedBall).integrable_of_forall_notMem_eq_zero fun _ hy ↦ by
    rw [planarGreenKernelDiskL1_of_notMem_ball hy, smul_zero]

/-- **Green potentials of weighted measures on a disc as `L¹` functions.** Let `ν` be an s-finite
measure on `ℂ` and `f` integrable on the disc `D` for `ν`. The `L¹(D)`-valued integral of
`y ↦ f(y) 1_D(y) G(y, ·)` against `ν` is the Green potential `x ↦ ∫_D G(y, x) f(y) dν(y)` of the
measure `f ν` on `D`. -/
theorem coeFn_integral_smul_planarGreenKernelDiskL1 {ν : Measure ℂ} [SFinite ν] {f : ℂ → ℝ}
    (hf : IntegrableOn f (ball c R) ν) :
    ⇑(∫ y, f y • planarGreenKernelDiskL1 c R y ∂ν) =ᵐ[volume.restrict (ball c R)]
      fun x ↦ ∫ y in ball c R, planarGreenKernelDisk c R y x * f y ∂ν := by
  -- A jointly measurable representative of the integrand: `(y, x) ↦ 1_D(y) f(y) G(y, x)`.
  have hXm : AEStronglyMeasurable
      (Function.uncurry fun y x ↦ (ball c R).indicator f y * planarGreenKernelDisk c R y x)
      (ν.prod (volume.restrict (ball c R))) :=
    ((aestronglyMeasurable_indicator_iff measurableSet_ball).2
      hf.aestronglyMeasurable).comp_fst.mul
      (measurable_planarGreenKernelDisk c R).aestronglyMeasurable
  have heq : ∀ᵐ y ∂ν, ⇑(f y • planarGreenKernelDiskL1 c R y) =ᵐ[volume.restrict (ball c R)]
      fun x ↦ (ball c R).indicator f y * planarGreenKernelDisk c R y x :=
    Eventually.of_forall fun y ↦ by
      filter_upwards [Lp.coeFn_smul (f y) (planarGreenKernelDiskL1 c R y),
        coeFn_planarGreenKernelDiskL1 c R y] with x h₁ h₂
      rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
      by_cases hy : y ∈ ball c R
      · simp only [indicator_of_mem hy]
      · simp only [indicator_of_notMem hy, Pi.zero_apply, mul_zero, zero_mul]
  refine ((integrable_smul_planarGreenKernelDiskL1 hf).coeFn_integral_Lp hXm heq).mono
    fun x hx ↦ ?_
  rw [hx]
  dsimp only
  rw [← integral_indicator measurableSet_ball]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ ball c R
  · simp only [indicator_of_mem hy, mul_comm]
  · simp only [indicator_of_notMem hy, zero_mul]

/-- **Green potentials of measures on a disc as `L¹` functions.** Let `ν` be a measure on `ℂ`,
finite on the disc `D`. The `L¹(D)`-valued integral of `y ↦ 1_D(y) G(y, ·)` against `ν` is the
Green potential `x ↦ ∫_D G(y, x) dν(y)` of the restriction of `ν` to `D`. -/
theorem coeFn_integral_planarGreenKernelDiskL1 {ν : Measure ℂ} (hν : ν (ball c R) ≠ ∞) :
    ⇑(∫ y, planarGreenKernelDiskL1 c R y ∂ν) =ᵐ[volume.restrict (ball c R)]
      fun x ↦ ∫ y in ball c R, planarGreenKernelDisk c R y x ∂ν := by
  -- The integrand vanishes outside `D`, so only the finite measure `ν.restrict D` matters.
  have : IsFiniteMeasure (ν.restrict (ball c R)) := isFiniteMeasure_restrict.2 hν
  have h := coeFn_integral_smul_planarGreenKernelDiskL1 (c := c) (R := R)
    (ν := ν.restrict (ball c R)) (f := fun _ ↦ (1 : ℝ)) (integrableOn_const (measure_ne_top _ _))
  simp only [one_smul, mul_one, Measure.restrict_restrict_of_subset subset_rfl] at h
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero
    fun _ hy ↦ planarGreenKernelDiskL1_of_notMem_ball hy] at h

end L1

/-! ### Green potentials of mollified Riesz measures -/

section Mollification

open scoped ContDiff

variable {Ω : TopologicalSpace.Opens ℂ} {u : ℂ → ℝ} {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν]
  {ι : Type*} {l : Filter ι} {ρ : ι → ℂ → ℝ}

/-- **The mollified Riesz measures converge against the disc kernel in `L¹`.** Let `u` be locally
integrable on an open `Ω` containing the closed disc `closedBall c R`, with distributional
Laplacian a measure `ν` on `Ω` that is finite on compact sets. If `ρ i` are smooth nonnegative
kernels of integral `1` whose supports shrink to `0`, then the `L¹(D)`-valued integrals
`∫ Δ(ρ i ⋆ u)(y) 1_D(y) G(y, ·) dy` converge to `∫ 1_D(y) G(y, ·) dν(y)`. -/
theorem tendsto_integral_laplacian_convolution_smul_planarGreenKernelDiskL1
    (hu : LocallyIntegrableOn u Ω)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : ℂ → ℝ) x • u x = ∫ t, (φ : ℂ → ℝ) t ∂ν)
    (hΩ : closedBall c R ⊆ Ω) (hρd : ∀ᶠ i in l, ContDiff ℝ ∞ (ρ i))
    (hρ0 : ∀ᶠ i in l, ∀ x, 0 ≤ ρ i x) (hρ1 : ∀ᶠ i in l, ∫ x, ρ i x = 1)
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets) :
    Tendsto (fun i ↦ ∫ y, Δ (ρ i ⋆[lsmul ℝ ℝ, volume] u) y • planarGreenKernelDiskL1 c R y) l
      (𝓝 (∫ t, planarGreenKernelDiskL1 c R t ∂ν)) :=
  tendsto_integral_laplacian_convolution_smul hu huν (continuous_planarGreenKernelDiskL1 c R)
    (hasCompactSupport_planarGreenKernelDiskL1 c R)
    ((tsupport_planarGreenKernelDiskL1_subset c R).trans hΩ) hρd hρ0 hρ1 hρs

/-- The `L¹(D)`-valued integral of the disc kernel against `ν` is the Green potential of `ν` on the
disc, almost everywhere on `D`. -/
private theorem coeFn_integral_planarGreenKernelDiskL1_subtype (hΩ : closedBall c R ⊆ Ω) :
    ∫ t, planarGreenKernelDiskL1 c R t ∂ν =ᵐ[volume.restrict (ball c R)]
      fun x ↦ ∫ t in ((↑) : Ω → ℂ) ⁻¹' ball c R, planarGreenKernelDisk c R t x ∂ν := by
  -- The integral is the `L¹(D)`-valued integral against the image of `ν` in `ℂ`, which is finite
  -- on the disc.
  have hval : AEMeasurable ((↑) : Ω → ℂ) ν := measurable_subtypeVal.aemeasurable
  have hmap : ∫ t, planarGreenKernelDiskL1 c R t ∂ν =
      ∫ y, planarGreenKernelDiskL1 c R y ∂(ν.map (↑)) :=
    (integral_map hval (continuous_planarGreenKernelDiskL1 c R).aestronglyMeasurable).symm
  have hK : IsCompact (((↑) : Ω → ℂ) ⁻¹' closedBall c R) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset fun x hx ↦ ⟨⟨x, hΩ hx⟩, rfl⟩]
    exact isCompact_closedBall c R
  have hfin : ν.map (↑) (ball c R) ≠ (∞ : ℝ≥0∞) := by
    rw [Measure.map_apply measurable_subtypeVal measurableSet_ball]
    exact ((measure_mono (preimage_mono ball_subset_closedBall)).trans_lt hK.measure_lt_top).ne
  rw [hmap]
  filter_upwards [coeFn_integral_planarGreenKernelDiskL1 hfin] with x hx
  rw [hx, setIntegral_map measurableSet_ball
    (measurable_planarGreenKernelDisk c R).of_uncurry_right.aestronglyMeasurable hval]

/-- **The Green potentials of the mollified Riesz measures converge in `L¹` of a disc.** Let `u` be
locally integrable on an open `Ω` containing the closed disc `closedBall c R`, with distributional
Laplacian a measure `ν` on `Ω` that is finite on compact sets. If `ρ i` are smooth nonnegative
kernels of integral `1` whose supports shrink to `0`, then the Green potentials
`x ↦ ∫_D G(y, x) Δ(ρ i ⋆ u)(y) dy` converge in `L¹(D)` to the Green potential
`x ↦ ∫_D G(y, x) dν(y)` of `ν` on `D`. -/
theorem tendsto_setIntegral_abs_setIntegral_planarGreenKernelDisk_mul_laplacian_convolution_sub
    (hu : LocallyIntegrableOn u Ω)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : ℂ → ℝ) x • u x = ∫ t, (φ : ℂ → ℝ) t ∂ν)
    (hΩ : closedBall c R ⊆ Ω) (hρd : ∀ᶠ i in l, ContDiff ℝ ∞ (ρ i))
    (hρ0 : ∀ᶠ i in l, ∀ x, 0 ≤ ρ i x) (hρ1 : ∀ᶠ i in l, ∫ x, ρ i x = 1)
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets) :
    Tendsto (fun i ↦ ∫ x in ball c R, |(∫ y in ball c R, planarGreenKernelDisk c R y x *
        Δ (ρ i ⋆[lsmul ℝ ℝ, volume] u) y) -
        ∫ t in ((↑) : Ω → ℂ) ⁻¹' ball c R, planarGreenKernelDisk c R t x ∂ν|) l (𝓝 0) := by
  have h := tendsto_iff_dist_tendsto_zero.1
    (tendsto_integral_laplacian_convolution_smul_planarGreenKernelDiskL1 hu huν hΩ hρd hρ0 hρ1
      hρs)
  refine h.congr' ?_
  -- Once the supports are small, the Laplacian of the mollification is continuous on the closed
  -- disc, so it is integrable on the disc.
  filter_upwards [eventually_continuousOn_laplacian_convolution Ω.isOpen hu
    (isCompact_closedBall c R) hΩ (hρd.mono fun i hi ↦ hi.of_le (by simp)) hρs] with i hi
  rw [L1.dist_eq_integral_dist]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_integral_smul_planarGreenKernelDiskL1
      ((hi.integrableOn_compact (μ := volume) (isCompact_closedBall c R)).mono_set
        ball_subset_closedBall),
    coeFn_integral_planarGreenKernelDiskL1_subtype (ν := ν) hΩ] with x h₁ h₂
  rw [h₁, h₂, Real.dist_eq]

/-- **The Green potentials of the mollified Riesz measures converge almost everywhere along a
subsequence.** Let `u` be locally integrable on an open `Ω` containing the closed disc
`closedBall c R`, with distributional Laplacian a measure `ν` on `Ω` that is finite on compact
sets. If `ρ k` are smooth nonnegative kernels of integral `1` whose supports shrink to `0`, then
along some subsequence the Green potentials `x ↦ ∫_D G(y, x) Δ(ρ k ⋆ u)(y) dy` converge at almost
every point of `D` to the Green potential `x ↦ ∫_D G(y, x) dν(y)` of `ν` on `D`. -/
theorem exists_seq_tendsto_ae_setIntegral_planarGreenKernelDisk_mul_laplacian_convolution
    {ρ : ℕ → ℂ → ℝ} (hu : LocallyIntegrableOn u Ω)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : ℂ → ℝ) x • u x = ∫ t, (φ : ℂ → ℝ) t ∂ν)
    (hΩ : closedBall c R ⊆ Ω) (hρd : ∀ᶠ k in atTop, ContDiff ℝ ∞ (ρ k))
    (hρ0 : ∀ᶠ k in atTop, ∀ x, 0 ≤ ρ k x) (hρ1 : ∀ᶠ k in atTop, ∫ x, ρ k x = 1)
    (hρs : Tendsto (fun k ↦ Function.support (ρ k)) atTop (𝓝 0).smallSets) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂volume.restrict (ball c R),
      Tendsto (fun j ↦ ∫ y in ball c R, planarGreenKernelDisk c R y x *
          Δ (ρ (ns j) ⋆[lsmul ℝ ℝ, volume] u) y) atTop
        (𝓝 (∫ t in ((↑) : Ω → ℂ) ⁻¹' ball c R, planarGreenKernelDisk c R t x ∂ν)) := by
  -- Convergence in `L¹(D)` gives almost everywhere convergence along a subsequence.
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_integral_laplacian_convolution_smul_planarGreenKernelDiskL1 hu huν hΩ hρd hρ0 hρ1
      hρs)).exists_seq_tendsto_ae
  -- Once the Laplacians are continuous on the closed disc, the `L¹(D)`-valued integrals are the
  -- Green potentials.
  obtain ⟨K, hK⟩ := eventually_atTop.1 (eventually_continuousOn_laplacian_convolution Ω.isOpen hu
    (isCompact_closedBall c R) hΩ (hρd.mono fun k hk ↦ hk.of_le (by simp)) hρs)
  have hid : ∀ᵐ x ∂volume.restrict (ball c R), ∀ k, K ≤ k →
      (∫ y, Δ (ρ k ⋆[lsmul ℝ ℝ, volume] u) y • planarGreenKernelDiskL1 c R y) x =
        ∫ y in ball c R, planarGreenKernelDisk c R y x * Δ (ρ k ⋆[lsmul ℝ ℝ, volume] u) y := by
    refine ae_all_iff.2 fun k ↦ ?_
    by_cases hk : K ≤ k
    · filter_upwards [coeFn_integral_smul_planarGreenKernelDiskL1
        (((hK k hk).integrableOn_compact (μ := volume) (isCompact_closedBall c R)).mono_set
          ball_subset_closedBall)] with x hx _
      exact hx
    · exact .of_forall fun x h ↦ absurd h hk
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae, hid, coeFn_integral_planarGreenKernelDiskL1_subtype (ν := ν) hΩ]
    with x hx hxk hxG
  rw [← hxG]
  refine hx.congr' ?_
  filter_upwards [hns.tendsto_atTop.eventually (eventually_ge_atTop K)] with j hj
  exact hxk _ hj

end Mollification

end TauCeti
