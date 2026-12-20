/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Greenian
public import TauCeti.Analysis.PDE.GreenFunction.Disk
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Superharmonic
import TauCeti.Analysis.PDE.GreenFunction.Representation.PlanarL1
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The Green function of a disc in the plane

In the plane the fundamental solution of `-Δ` is `Φ(x) = -(2π)⁻¹ log ‖x‖`, with the value `⊤` at
the origin (`TauCeti.fundamentalSolution 2`), and the Green function `TauCeti.greenFunction Ω` of a
Greenian set `Ω` is `Φ(x - y)` minus the greatest harmonic minorant of `Φ(· - x)` on `Ω`. Bounded
open sets are Greenian, and `TauCeti.Analysis.PDE.GreenFunction.Greenian` identifies the Green
function of a ball outside dimension two. This file treats the disc `B = B(c, R)` of
`ℝ² = EuclideanSpace ℝ (Fin 2)`, read in coordinates given by any linear isometry `e : ℝ² ≃ ℂ`,
where the explicit Green kernel is `TauCeti.planarGreenKernelDisk`.

* **The Green function.** For a pole `x ∈ B`, the greatest harmonic minorant of `Φ(· - x)` on `B`
  is the harmonic corrector `Φ₂(1 - conj x' y') - (2π)⁻¹ log R` of the disc kernel, where
  `x' = R⁻¹ (e x - e c)`, `y' = R⁻¹ (e y - e c)` and `Φ₂ = TauCeti.planarNewtonianKernel`
  (`TauCeti.greatestHarmonicMinorant_ball_two`). The corrector is a harmonic minorant because the
  disc kernel is positive, and it is the greatest because every harmonic minorant `h` satisfies
  `h - (corrector) ≤ (kernel)`, which tends to `0` at the circle. Hence `G_B(x, y)` is
  `TauCeti.planarGreenKernelDisk (e c) R (e x) (e y)` off the diagonal
  (`TauCeti.greenFunction_ball_two`) and `⊤` on it (`TauCeti.greenFunction_ball_two_self`).
* **Green potentials.** For a measure `ν` finite on `B`, the Green potential
  `x ↦ ∫_B G_B(x, y) dν(y)` is superharmonic on `B`
  (`TauCeti.isSuperharmonicOn_setLIntegral_greenFunction_ball_two`); for a point mass this is the
  superharmonicity of `G_B(·, y)` (`TauCeti.isSuperharmonicOn_greenFunction_ball_two`). In its
  first variable `G_B(·, y)` is `Φ(· - y)` minus a harmonic function, so it is continuous into
  `[0, ∞]` and dominates its averages over the balls in `B`; Fatou's lemma and Tonelli's theorem
  pass both properties to the potential. Its integral over `B` is at most `ν(B) R² / 4`, the `L¹`
  norm of the disc kernel being the torsion function (`TauCeti.norm_planarGreenKernelDiskL1`), so
  the potential is finite almost everywhere. Off the atoms of `ν` it is then the real integral
  `∫_B G(x, y) dν(y)` of the disc kernel
  (`TauCeti.ae_setLIntegral_greenFunction_ball_two_eq_ofReal_setIntegral`).

Together with `TauCeti.IsSuperharmonicOn.eqOn_of_ae_eq`, the superharmonicity of Green potentials
upgrades an identity between a superharmonic function and a Green potential holding almost
everywhere in the disc, such as the Riesz representation of a subharmonic function obtained by
mollification, to an identity at every point.

## References

* D. H. Armitage and S. J. Gardiner, *Classical Potential Theory*, Springer Monographs in
  Mathematics, Springer, 2001, Chapter 4 (Green functions and Green potentials).
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4 (Proposition 4.22).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.2.4.
-/

public section

namespace TauCeti

open InnerProductSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable (e : ℝ² ≃ₗᵢ[ℝ] ℂ) {c x y : ℝ²} {R : ℝ}

/-- The harmonic corrector of the disc `B(c, R)` with pole `x`, at `y`, in the coordinates `e`:
`Φ₂(1 - conj x' y') - (2π)⁻¹ log R` with `x' = R⁻¹ (e x - e c)` and `y' = R⁻¹ (e y - e c)`. -/
private noncomputable def diskCorrector (e : ℝ² ≃ₗᵢ[ℝ] ℂ) (c : ℝ²) (R : ℝ) (x y : ℝ²) : ℝ :=
  planarNewtonianKernel (1 - starRingEnd ℂ (R⁻¹ • (e x - e c)) * (R⁻¹ • (e y - e c))) -
    (2 * Real.pi)⁻¹ * Real.log R

/-- A point of the disc `B(c, R)` lies at distance less than `R` from `e c` after `e`. -/
private theorem norm_map_sub_lt (hx : x ∈ ball c R) : ‖e x - e c‖ < R := by
  rw [← map_sub, e.norm_map, ← dist_eq_norm]
  exact hx

private theorem diskCorrector_comm (x y : ℝ²) :
    diskCorrector e c R x y = diskCorrector e c R y x := by
  rw [diskCorrector, diskCorrector, planarNewtonianKernel_one_sub_conj_mul_comm]

private theorem harmonicOnNhd_diskCorrector (hx : x ∈ ball c R) :
    HarmonicOnNhd (diskCorrector e c R x) (ball c R) := by
  intro y hy
  have hR : 0 < R := pos_of_mem_ball hx
  have hx' : ‖R⁻¹ • (e x - e c)‖ < 1 := (norm_inv_smul_lt_one_iff hR).2 (norm_map_sub_lt e hx)
  have hy' : ‖(-(R⁻¹ • e c)) + R⁻¹ • e y‖ < 1 := by
    rw [neg_add_eq_sub, ← smul_sub]
    exact (norm_inv_smul_lt_one_iff hR).2 (norm_map_sub_lt e hy)
  have h := harmonicAt_planarNewtonianKernel_one_sub_conj_mul hx' hy'
  have h2 : HarmonicAt (fun w : ℂ ↦ planarNewtonianKernel
      (1 - starRingEnd ℂ (R⁻¹ • (e x - e c)) * (-(R⁻¹ • e c) + R⁻¹ • w))) (e y) :=
    (harmonicAt_comp_const_add_smul_iff (x := -(R⁻¹ • e c)) (inv_ne_zero hR.ne')
      (f := fun w : ℂ ↦ planarNewtonianKernel (1 - starRingEnd ℂ (R⁻¹ • (e x - e c)) * w))).2 h
  have h3 := (harmonicAt_comp_linearIsometryEquiv_right_iff e).2 (h2.sub (harmonicAt_const
    ((2 * Real.pi)⁻¹ * Real.log R)))
  convert h3 using 1
  funext w
  simp only [diskCorrector, Function.comp_apply, Pi.sub_apply, neg_add_eq_sub, smul_sub]

/-- Off the pole, `Φ(y - x)` splits as the Green kernel of the disc plus the corrector. -/
private theorem fundamentalSolution_sub_eq (hR : R ≠ 0) (hxy : y ≠ x) :
    fundamentalSolution 2 (y - x) =
      ((planarGreenKernelDisk (e c) R (e x) (e y) + diskCorrector e c R x y : ℝ) : EReal) := by
  rw [fundamentalSolution_two_of_ne_zero (sub_ne_zero.2 hxy), EReal.coe_eq_coe_iff]
  have hv : e y - e x ≠ 0 := sub_ne_zero.2 (e.injective.ne hxy)
  have hsub : R⁻¹ • (e y - e c) - R⁻¹ • (e x - e c) = R⁻¹ • (e y - e x) := by
    rw [← smul_sub, sub_sub_sub_cancel_right]
  rw [diskCorrector, planarGreenKernelDisk_def, planarGreenKernel_def, hsub,
    planarNewtonianKernel_smul (inv_ne_zero hR) hv, Real.log_inv, planarNewtonianKernel_def,
    ← map_sub, e.norm_map]
  ring

/-- The Green kernel of the disc, read on `ℝ²` through `e`, tends to `0` at the circle. -/
private theorem tendsto_planarGreenKernelDisk_frontier (hx : x ∈ ball c R) {ξ : ℝ²}
    (hξ : ξ ∈ frontier (ball c R)) :
    Tendsto (fun z ↦ planarGreenKernelDisk (e c) R (e x) (e z)) (𝓝 ξ) (𝓝 0) := by
  have hR : 0 < R := pos_of_mem_ball hx
  have hξ' : ‖e ξ - e c‖ = R := by
    rw [← map_sub, e.norm_map]
    simpa [dist_eq_norm] using frontier_ball_subset_sphere hξ
  have hx' := norm_map_sub_lt e hx
  have hξx : e ξ ≠ e x := fun h ↦ hx'.ne (h ▸ hξ')
  have hcont := ((differentiableAt_planarGreenKernelDisk hx'.le hξ'.le hξx).continuousAt).comp
    e.continuous.continuousAt
  simpa [Function.comp_def, planarGreenKernelDisk_eq_zero_of_norm_sub_eq hR hξ'] using
    hcont.tendsto

private theorem greatestHarmonicMinorant_ball_two_eq (hx : x ∈ ball c R) (hy : y ∈ ball c R) :
    greatestHarmonicMinorant (fun z ↦ fundamentalSolution 2 (z - x)) (ball c R) y =
      diskCorrector e c R x y := by
  have hR : 0 < R := pos_of_mem_ball hx
  have hcorr := harmonicOnNhd_diskCorrector e hx
  have hx' := norm_map_sub_lt e hx
  refine le_antisymm (greatestHarmonicMinorant_le fun h hh hle ↦ ?_)
    (le_greatestHarmonicMinorant hcorr (fun z hz ↦ ?_) y)
  · -- Comparison principle for `h` against the corrector, with limsup boundary values.
    refine EReal.coe_le_coe_iff.2 (hh.subharmonicOn.le_of_forall_frontier_eventually_le
      isOpen_ball isBounded_ball (by simpa using hcorr.neg.subharmonicOn) (fun ξ hξ δ hδ ↦ ?_)
      y hy)
    have hξx : ξ ≠ x := fun h ↦ by
      rw [h] at hξ
      exact (mem_ball.1 hx).ne (frontier_ball_subset_sphere hξ)
    filter_upwards [nhdsWithin_le_nhds
      ((tendsto_planarGreenKernelDisk_frontier e hx hξ).eventually (gt_mem_nhds hδ)),
      nhdsWithin_le_nhds (eventually_ne_nhds hξx), self_mem_nhdsWithin]
      with z hzδ hzx hz
    have := hle z hz
    rw [fundamentalSolution_sub_eq e hR.ne' hzx, EReal.coe_le_coe_iff] at this
    linarith
  · rcases eq_or_ne z x with rfl | hzx
    · rw [sub_self, fundamentalSolution_zero]
      exact le_top
    · rw [fundamentalSolution_sub_eq e hR.ne' hzx, EReal.coe_le_coe_iff]
      exact le_add_of_nonneg_left
        (planarGreenKernelDisk_pos hR hx' (norm_map_sub_lt e hz) (e.injective.ne hzx)).le

/-- **The greatest harmonic minorant on a disc.** In the plane, for a pole `x` in the disc
`B(c, R)`, the greatest harmonic minorant of `Φ(· - x)` on the disc is the harmonic corrector of
its Green kernel: in coordinates `e` onto `ℂ`, with `x' = R⁻¹ (e x - e c)` and
`y' = R⁻¹ (e y - e c)`, it is `Φ₂(1 - conj x' y') - (2π)⁻¹ log R` at every point `y` of the disc,
where `Φ₂ = TauCeti.planarNewtonianKernel`. -/
theorem greatestHarmonicMinorant_ball_two (hx : x ∈ ball c R) (hy : y ∈ ball c R) :
    greatestHarmonicMinorant (fun z ↦ fundamentalSolution 2 (z - x)) (ball c R) y =
      ((planarNewtonianKernel (1 - starRingEnd ℂ (R⁻¹ • (e x - e c)) * (R⁻¹ • (e y - e c))) -
        (2 * Real.pi)⁻¹ * Real.log R : ℝ) : EReal) :=
  greatestHarmonicMinorant_ball_two_eq e hx hy

/-- In the plane, the Green function of a disc is `Φ(x - y)` minus the corrector with pole `y`,
at every pair of points of the disc. -/
private theorem greenFunction_ball_two_eq (hx : x ∈ ball c R) (hy : y ∈ ball c R) :
    greenFunction (ball c R) x y =
      (fundamentalSolution 2 (x - y) - diskCorrector e c R y x).toENNReal := by
  rw [greenFunction_def, greatestHarmonicMinorant_ball_two_eq e hx hy, diskCorrector_comm]

/-- **The Green function of a disc.** In the plane, `G_{B(c,R)}(x, y)` is the Green kernel
`TauCeti.planarGreenKernelDisk` of the disc, read in coordinates `e` onto `ℂ`, for distinct `x`
and `y` in the disc. -/
theorem greenFunction_ball_two (hx : x ∈ ball c R) (hy : y ∈ ball c R) (hxy : x ≠ y) :
    greenFunction (ball c R) x y = ENNReal.ofReal (planarGreenKernelDisk (e c) R (e x) (e y)) := by
  rw [greenFunction_ball_two_eq e hx hy, fundamentalSolution_sub_eq e (pos_of_mem_ball hx).ne' hxy,
    ← EReal.coe_sub, EReal.real_coe_toENNReal, add_sub_cancel_right, planarGreenKernelDisk_comm]

/-- In the plane, the Green function of a disc is `⊤` on the diagonal of the disc. -/
@[simp]
theorem greenFunction_ball_two_self (hx : x ∈ ball c R) : greenFunction (ball c R) x x = ⊤ := by
  rw [greenFunction_ball_two_eq Complex.orthonormalBasisOneI.repr.symm hx hx, sub_self,
    fundamentalSolution_zero, EReal.top_sub_coe, EReal.toENNReal_top]

/-! ### Green potentials of a disc -/

/-- The Green function of the disc as a kernel defined at every pair of points: `Φ(x - y)`
minus the corrector with pole `y`. It agrees with `TauCeti.greenFunction` on the disc. -/
private noncomputable def diskGreen (e : ℝ² ≃ₗᵢ[ℝ] ℂ) (c : ℝ²) (R : ℝ) (x y : ℝ²) : ℝ≥0∞ :=
  (fundamentalSolution 2 (x - y) + ((-diskCorrector e c R y x : ℝ) : EReal)).toENNReal

private theorem greenFunction_ball_two_eq_diskGreen (hx : x ∈ ball c R) (hy : y ∈ ball c R) :
    greenFunction (ball c R) x y = diskGreen e c R x y := by
  rw [greenFunction_ball_two_eq e hx hy, diskGreen, EReal.coe_neg, sub_eq_add_neg]

private theorem diskGreen_self (x : ℝ²) : diskGreen e c R x x = ⊤ := by
  rw [diskGreen, sub_self, fundamentalSolution_zero, EReal.top_add_coe, EReal.toENNReal_top]

/-- Off the pole, `Φ` is its real kernel, so the kernel is `ofReal` of a real function. -/
private theorem diskGreen_of_ne (hxy : x ≠ y) :
    diskGreen e c R x y =
      ENNReal.ofReal (fundamentalSolutionKernel 2 (x - y) - diskCorrector e c R y x) := by
  rw [diskGreen, fundamentalSolution_eq_coe_fundamentalSolutionKernel (sub_ne_zero.2 hxy),
    ← EReal.coe_add, EReal.real_coe_toENNReal, ← sub_eq_add_neg]

/-- In the disc, the real kernel of `Φ` minus the corrector is the Green kernel of the disc. -/
private theorem fundamentalSolutionKernel_sub_diskCorrector (hR : R ≠ 0) (hxy : x ≠ y) :
    fundamentalSolutionKernel 2 (x - y) - diskCorrector e c R y x =
      planarGreenKernelDisk (e c) R (e y) (e x) := by
  have h := fundamentalSolution_sub_eq e (c := c) hR hxy
  rw [fundamentalSolution_eq_coe_fundamentalSolutionKernel (sub_ne_zero.2 hxy),
    EReal.coe_eq_coe_iff] at h
  rw [h, add_sub_cancel_right]

private theorem measurable_diskGreen : Measurable (Function.uncurry (diskGreen e c R)) := by
  have h1 : Measurable fun p : ℝ² × ℝ² ↦ fundamentalSolution 2 (p.1 - p.2) :=
    ((continuous_fundamentalSolution le_rfl).comp (continuous_fst.sub continuous_snd)).measurable
  have h2 : Measurable fun p : ℝ² × ℝ² ↦ ((-diskCorrector e c R p.2 p.1 : ℝ) : EReal) := by
    unfold diskCorrector
    have := measurable_planarNewtonianKernel
    fun_prop
  exact EReal.continuous_toENNReal.measurable.comp (h1.add h2)

/-- For a pole in the disc, the kernel is continuous on the disc, with value `⊤` at the pole. -/
private theorem continuousOn_diskGreen (hy : y ∈ ball c R) :
    ContinuousOn (fun x ↦ diskGreen e c R x y) (ball c R) := by
  intro x hx
  have hΦ : ContinuousAt (fun x ↦ fundamentalSolution 2 (x - y)) x :=
    ((continuous_fundamentalSolution le_rfl).comp (continuous_sub_right y)).continuousAt
  have hcorr : ContinuousAt (fun x ↦ ((-diskCorrector e c R y x : ℝ) : EReal)) x :=
    continuous_coe_real_ereal.continuousAt.comp
      ((harmonicOnNhd_diskCorrector e hy).continuousOn.continuousAt
        (isOpen_ball.mem_nhds hx)).neg
  have hadd := EReal.continuousAt_add (p := (fundamentalSolution 2 (x - y),
    ((-diskCorrector e c R y x : ℝ) : EReal))) (Or.inr (EReal.coe_ne_bot _))
    (Or.inr (EReal.coe_ne_top _))
  exact (EReal.continuous_toENNReal.continuousAt.comp
    (hadd.comp_of_eq (hΦ.prodMk hcorr) rfl)).continuousWithinAt

/-- **The super-mean-value inequality of the Green function of a disc in its first variable.** -/
private theorem setLIntegral_ball_diskGreen_le (hy : y ∈ ball c R) {z : ℝ²} {r : ℝ}
    (hr : 0 < r) (hzr : closedBall z r ⊆ ball c R) :
    ∫⁻ x in ball z r, diskGreen e c R x y ≤ volume (ball z r) * diskGreen e c R z y := by
  rcases eq_or_ne z y with rfl | hzy
  · rw [diskGreen_self, ENNReal.mul_top (measure_ball_pos volume z hr).ne']
    exact le_top
  have hR : R ≠ 0 := (pos_of_mem_ball hy).ne'
  have hkl : LocallyIntegrable fun x ↦ fundamentalSolutionKernel 2 (x - y) := by
    simpa only [fundamentalSolutionKernel_sub_comm _ _ y] using
      (locallyIntegrable_fundamentalSolutionKernel 2).comp_sub_left y
  set k : ℝ² → ℝ := fun x ↦ fundamentalSolutionKernel 2 (x - y)
  set h : ℝ² → ℝ := diskCorrector e c R y
  have hh : HarmonicOnNhd h (closedBall z r) := (harmonicOnNhd_diskCorrector e hy).mono hzr
  have hki : IntegrableOn k (ball z r) :=
    (hkl.integrableOn_isCompact (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  have hhi : IntegrableOn h (ball z r) :=
    (hh.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set
      ball_subset_closedBall
  -- The kernel is `ofReal (k - h)`, with `k - h ≥ 0` off the pole in the disc.
  have hae : ∀ᵐ x ∂(volume.restrict (ball z r)), diskGreen e c R x y = ENNReal.ofReal (k x - h x) :=
    ae_restrict_of_ae ((volume.ae_ne y).mono fun x hxy ↦ diskGreen_of_ne e hxy)
  have hnonneg : 0 ≤ᵐ[volume.restrict (ball z r)] fun x ↦ k x - h x := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (volume.ae_ne y)]
      with x hx hxy
    have hxB := hzr (ball_subset_closedBall hx)
    rw [Pi.zero_apply, fundamentalSolutionKernel_sub_diskCorrector e hR hxy]
    refine planarGreenKernelDisk_nonneg ?_ ?_ (e.injective.ne hxy)
    · exact (norm_map_sub_lt e hy).le
    · exact (norm_map_sub_lt e hxB).le
  -- The averages: `⨍ k ≤ k z` by the super-mean-value inequality of `Φ`, `⨍ h = h z`.
  have hpos : 0 < volume.real (ball z r) := Metric.measureReal_ball_pos volume z hr
  have hk : ∫ x in ball z r, k x ≤ volume.real (ball z r) * k z := by
    have := setAverage_ball_fundamentalSolutionKernel_sub_le hzy hr
    rwa [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hpos] at this
  have hint : ∫ x in ball z r, (k x - h x) ≤ volume.real (ball z r) * (k z - h z) := by
    rw [integral_sub hki hhi, hh.setIntegral_ball_eq, smul_eq_mul, mul_sub]
    linarith
  rw [lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ k x - h x) (hki.sub hhi) hnonneg,
    diskGreen_of_ne e hzy, ← ofReal_measureReal measure_ball_lt_top.ne,
    ← ENNReal.ofReal_mul measureReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hint

/-- The integral of the kernel over the disc is at most `R² / 4`, uniformly in the pole: it is
the torsion function `(R² - ‖y - c‖²) / 4` of the disc. -/
private theorem setLIntegral_diskGreen_le (hy : y ∈ ball c R) :
    ∫⁻ x in ball c R, diskGreen e c R x y ≤ ENNReal.ofReal (R ^ 2 / 4) := by
  have hy' : e y ∈ closedBall (e c) R :=
    mem_closedBall_iff_norm.2 (norm_map_sub_lt e hy).le
  -- On the disc, off the pole, the kernel is `ofReal (G(e y, e x))`.
  have hae : ∀ᵐ x ∂(volume.restrict (ball c R)),
      diskGreen e c R x y = ENNReal.ofReal (planarGreenKernelDisk (e c) R (e y) (e x)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (volume.ae_ne y)]
      with x hx hxy
    rw [← greenFunction_ball_two_eq_diskGreen e hx hy, greenFunction_ball_two e hx hy hxy,
      planarGreenKernelDisk_comm]
  have hpre : e ⁻¹' ball (e c) R = ball c R := by
    rw [LinearIsometryEquiv.preimage_ball, LinearIsometryEquiv.symm_apply_apply]
  have hmap := e.measurePreserving.setLIntegral_comp_preimage_emb
    e.toHomeomorph.measurableEmbedding
    (fun w ↦ ENNReal.ofReal (planarGreenKernelDisk (e c) R (e y) w)) (ball (e c) R)
  rw [hpre] at hmap
  rw [lintegral_congr_ae hae]
  calc ∫⁻ x in ball c R, ENNReal.ofReal (planarGreenKernelDisk (e c) R (e y) (e x))
      = ∫⁻ w in ball (e c) R, ENNReal.ofReal (planarGreenKernelDisk (e c) R (e y) w) := hmap
    _ ≤ ∫⁻ w, ‖planarGreenKernelDiskL1 (e c) R (e y) w‖ₑ ∂(volume.restrict (ball (e c) R)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [coeFn_planarGreenKernelDiskL1_of_mem_closedBall hy'] with w hw
      rw [hw, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ = ENNReal.ofReal ‖planarGreenKernelDiskL1 (e c) R (e y)‖ :=
      (L1.ofReal_norm_eq_lintegral _).symm
    _ ≤ ENNReal.ofReal (R ^ 2 / 4) := by
      rw [norm_planarGreenKernelDiskL1]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases h : e y ∈ ball (e c) R
      · rw [indicator_of_mem h]
        have := sq_nonneg ‖e y - e c‖
        linarith
      · rw [indicator_of_notMem h]
        positivity

/-- The Green potential of a measure finite on the disc is integrable over the disc. -/
private theorem setLIntegral_setLIntegral_diskGreen_ne_top {ν : Measure ℝ²}
    (hν : ν (ball c R) ≠ ⊤) :
    ∫⁻ x in ball c R, ∫⁻ y in ball c R, diskGreen e c R x y ∂ν ≠ ⊤ := by
  have : IsFiniteMeasure (ν.restrict (ball c R)) := isFiniteMeasure_restrict.2 hν
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := R ^ 2 / 4)) hν) ?_
  rw [lintegral_lintegral_swap (measurable_diskGreen e).aemeasurable, ← setLIntegral_const]
  exact setLIntegral_mono' measurableSet_ball fun y hy ↦ setLIntegral_diskGreen_le e hy

/-- The Green potential of a measure finite on the disc, for the everywhere-defined kernel, is
superharmonic on the disc. -/
private theorem isSuperharmonicOn_setLIntegral_diskGreen {ν : Measure ℝ²}
    (hν : ν (ball c R) ≠ ⊤) :
    IsSuperharmonicOn (fun x ↦ ((∫⁻ y in ball c R, diskGreen e c R x y ∂ν : ℝ≥0∞) : EReal))
      (ball c R) := by
  have : IsFiniteMeasure (ν.restrict (ball c R)) := isFiniteMeasure_restrict.2 hν
  have hmeas := measurable_diskGreen e (c := c) (R := R)
  -- Tonelli for the kernel against `volume` on a set and `ν` on the disc.
  have hswap (s : Set ℝ²) : ∫⁻ x in s, ∫⁻ y in ball c R, diskGreen e c R x y ∂ν =
      ∫⁻ y in ball c R, (∫⁻ x in s, diskGreen e c R x y) ∂ν :=
    lintegral_lintegral_swap hmeas.aemeasurable
  refine
    { lowerSemicontinuousOn := fun x hx ↦ ?_
      ne_bot := fun x _ ↦ EReal.coe_ennreal_ne_bot _
      ballMean_le := fun z r hr hzr ↦ ?_
      exists_ne_top := fun x hx ↦ ?_ }
  · -- Fatou's lemma, the kernel being continuous on the disc in its first variable.
    have hlsc : LowerSemicontinuousAt
        (fun x ↦ ∫⁻ y in ball c R, diskGreen e c R x y ∂ν) x := by
      refine lowerSemicontinuousAt_lintegral
        (fun x ↦ (hmeas.comp measurable_prodMk_left).aemeasurable)
        ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦ ?_)
      exact ((continuousOn_diskGreen e hy).continuousAt
        (isOpen_ball.mem_nhds hx)).lowerSemicontinuousAt
    exact (continuous_coe_ennreal_ereal.continuousAt.comp_lowerSemicontinuousAt hlsc
      (fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 h)).lowerSemicontinuousWithinAt _
  · -- The super-mean-value inequality of the kernel, integrated against `ν`.
    have hle : ∫⁻ x in ball z r, ∫⁻ y in ball c R, diskGreen e c R x y ∂ν ≤
        volume (ball z r) * ∫⁻ y in ball c R, diskGreen e c R z y ∂ν := by
      rw [hswap, ← lintegral_const_mul' _ _ measure_ball_lt_top.ne]
      exact setLIntegral_mono' measurableSet_ball fun y hy ↦
        setLIntegral_ball_diskGreen_le e hy hr hzr
    refine (ballMean_coe_ennreal_le_setLAverage _).trans
      (EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_)
    rw [setLAverage_eq]
    exact ENNReal.div_le_of_le_mul' hle
  · -- The potential is integrable on the disc, so it is finite somewhere.
    rw [(convex_ball c R).isPreconnected.connectedComponentIn hx]
    have hint := setLIntegral_setLIntegral_diskGreen_ne_top e hν
    have : (ae (volume.restrict (ball c R))).NeBot :=
      ae_restrict_neBot.2 (measure_ball_pos volume c (pos_of_mem_ball hx)).ne'
    obtain ⟨y, hyB, hy⟩ := ((ae_restrict_mem measurableSet_ball).and
      (ae_lt_top hmeas.lintegral_prod_right' hint)).exists
    exact ⟨y, hyB, EReal.coe_ennreal_eq_top_iff.not.2 hy.ne⟩

/-- **Green potentials of a disc are superharmonic.** In the plane, let `ν` be a measure finite on
the disc `B = B(c, R)`. Its Green potential `x ↦ ∫_B G_B(x, y) dν(y)`, with
`G_B = TauCeti.greenFunction B` valued in `[0, ∞]` and equal to `⊤` on the diagonal, is
superharmonic on `B`. -/
theorem isSuperharmonicOn_setLIntegral_greenFunction_ball_two {ν : Measure ℝ²}
    (hν : ν (ball c R) ≠ ⊤) :
    IsSuperharmonicOn
      (fun x ↦ ((∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν : ℝ≥0∞) : EReal))
      (ball c R) :=
  (isSuperharmonicOn_setLIntegral_diskGreen Complex.orthonormalBasisOneI.repr.symm hν).congr
    fun x hx ↦ by
      rw [setLIntegral_congr_fun measurableSet_ball fun y hy ↦
        greenFunction_ball_two_eq_diskGreen Complex.orthonormalBasisOneI.repr.symm hx hy]

/-- **The Green function of a disc is superharmonic in its first variable.** In the plane, for a
pole `y` in the disc `B = B(c, R)`, the function `x ↦ G_B(x, y)`, equal to `⊤` at `y`, is
superharmonic on `B`: it is the Green potential of the point mass at `y`. -/
theorem isSuperharmonicOn_greenFunction_ball_two (hy : y ∈ ball c R) :
    IsSuperharmonicOn (fun x ↦ (greenFunction (ball c R) x y : EReal)) (ball c R) := by
  classical
  refine (isSuperharmonicOn_setLIntegral_greenFunction_ball_two (ν := Measure.dirac y)
    (measure_ne_top _ _)).congr fun x _ ↦ ?_
  simp only [setLIntegral_dirac, hy, ↓reduceIte]

/-- **The Green potential of a disc as a real integral.** In the plane, for a measure `ν` finite on
the disc `B = B(c, R)`, at almost every point `x` of the disc the Green potential
`∫_B G_B(x, y) dν(y)` is finite and equals the real integral of the Green kernel
`TauCeti.planarGreenKernelDisk`, read in coordinates `e` onto `ℂ`. The exceptional set contains
the atoms of `ν` in the disc, where the potential is `⊤`. -/
theorem ae_setLIntegral_greenFunction_ball_two_eq_ofReal_setIntegral {ν : Measure ℝ²}
    (hν : ν (ball c R) ≠ ⊤) :
    ∀ᵐ x ∂(volume.restrict (ball c R)),
      ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν =
        ENNReal.ofReal (∫ y in ball c R, planarGreenKernelDisk (e c) R (e x) (e y) ∂ν) := by
  have : IsFiniteMeasure (ν.restrict (ball c R)) := isFiniteMeasure_restrict.2 hν
  have hmeas := measurable_diskGreen e (c := c) (R := R)
  -- The potential is finite almost everywhere on the disc, and `ν` has countably many atoms.
  have hfin :=
    ae_lt_top hmeas.lintegral_prod_right' (setLIntegral_setLIntegral_diskGreen_ne_top e hν)
  have hatoms : ∀ᵐ x, ν.restrict (ball c R) {x} = 0 := by
    have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν.restrict (ball c R))
      (fun x : ℝ² ↦ measurableSet_singleton x) fun x y hxy ↦ Set.disjoint_singleton.2 hxy
    filter_upwards [hc.ae_notMem volume] with x hx
    simpa using hx
  filter_upwards [hfin, ae_restrict_of_ae hatoms, ae_restrict_mem measurableSet_ball]
    with x hx hxa hxB
  have hpot : ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν =
      ∫⁻ y in ball c R, diskGreen e c R x y ∂ν :=
    setLIntegral_congr_fun measurableSet_ball fun y hy ↦
      greenFunction_ball_two_eq_diskGreen e hxB hy
  -- Off the pole `x`, which is not an atom, the kernel is `ofReal` of the nonnegative Green kernel.
  have hne : ∀ᵐ y ∂(ν.restrict (ball c R)), y ∈ ball c R ∧ y ≠ x := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      measure_eq_zero_iff_ae_notMem.1 hxa] with y hy hyx
    exact ⟨hy, hyx⟩
  have hae : ∀ᵐ y ∂(ν.restrict (ball c R)), greenFunction (ball c R) x y =
      ENNReal.ofReal (planarGreenKernelDisk (e c) R (e x) (e y)) :=
    hne.mono fun y hy ↦ greenFunction_ball_two e hxB hy.1 (Ne.symm hy.2)
  have hnn : 0 ≤ᵐ[ν.restrict (ball c R)] fun y ↦ planarGreenKernelDisk (e c) R (e x) (e y) := by
    filter_upwards [hne] with y hy
    refine planarGreenKernelDisk_nonneg ?_ ?_ (e.injective.ne hy.2)
    · exact (norm_map_sub_lt e hxB).le
    · exact (norm_map_sub_lt e hy.1).le
  have hint : Integrable (fun y ↦ planarGreenKernelDisk (e c) R (e x) (e y))
      (ν.restrict (ball c R)) := by
    refine ⟨((measurable_planarGreenKernelDisk (e c) R).comp
      (measurable_const.prodMk e.continuous.measurable)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
    rw [← lintegral_congr_ae hae, hpot]
    exact hx
  rw [lintegral_congr_ae hae, ofReal_integral_eq_lintegral_ofReal hint hnn]

end TauCeti
