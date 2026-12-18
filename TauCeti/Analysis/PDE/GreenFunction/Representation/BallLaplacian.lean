/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Ball
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.GreenFunction.DistributionalLaplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.Kernel.Potential

/-!
# Green's representation of `C²` functions on the unit ball

Let `B` be the unit ball of `ℝⁿ`, `n = 1` or `n ≥ 3`, with sphere `S`, Green kernel
`G = TauCeti.ballGreenKernel n` and Poisson integral `P = TauCeti.ballPoissonIntegral`. A function
`v` of class `C²` on a neighbourhood of the closed ball, with any boundary values, is the harmonic
extension of its boundary values minus the Green potential of its Laplacian:

`v(x) = P[v|_S](x) - ∫_B G(x, y) Δv(y) dy` for `x ∈ B`

(`TauCeti.eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel_mul_laplacian`). The same holds
on the closed ball with any harmonic `h` continuous up to `S` and equal to `v` there in place of
`P[v|_S]` (`TauCeti.eq_sub_setIntegral_ballGreenKernel_mul_laplacian`). For a subharmonic `v` the
Laplacian is a nonnegative density, and the formula writes `v` as a harmonic function minus the
Green potential of this density; it is the smooth case of the Riesz representation of subharmonic
functions on balls. In the plane the counterpart, on discs of any centre and radius with the
logarithmic kernel, is `TauCeti.eq_sub_setIntegral_planarGreenKernelDisk_mul_laplacian`.

## The argument

For a bounded measurable `g` on `B`, the Green potential `q(x) = ∫_B G(x, y) g(y) dy`

* is continuous on the closed ball (`TauCeti.continuousOn_setIntegral_ballGreenKernel_mul`),
  since `|G(x, y)| ≤ |Φ(x - y)| + C` (`TauCeti.exists_abs_ballGreenKernel_le`) with the locally
  integrable Newtonian kernel `Φ`, `G` vanishes when one variable is on the sphere, and `G(·, y)`
  is continuous off its pole
  (`MeasureTheory.LocallyIntegrable.continuousOn_setIntegral_mul_of_abs_le`);
* vanishes on the sphere, where the kernel vanishes;
* has distributional Laplacian `-g` in `B`
  (`TauCeti.integral_laplacian_mul_setIntegral_ballGreenKernel_mul`), since
  `∫ Δφ(y) G(x, y) dy = -φ(x)` for every test function `φ` on `B`
  (`TauCeti.integral_laplacian_mul_ballGreenKernel`), and Fubini's theorem for the symmetric
  kernel `G` (`MeasureTheory.Integrable.setIntegral_mul_integral_mul_comm`) moves the Laplacian onto
  the kernel.

For `g = Δv`, the sum `v + q` is continuous on the closed ball and weakly harmonic in `B`, hence
harmonic by Weyl's lemma (`TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn`). It equals `v` on the
sphere, so it is the harmonic extension of `v|_S` by the maximum principle
(`TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier`).

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.2.4, Theorem 12.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, 2012, Chapter I, §4.B,
  Proposition 4.22, for the Green representation of subharmonic functions on balls.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian _root_.MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped Distributions

variable {n : ℕ}

/-! ### The Green potential of a bounded density -/

section Potential

variable {g : EuclideanSpace ℝ (Fin n) → ℝ} {B : ℝ}

/-- The Green kernel of the unit ball is dominated by the Newtonian kernel up to a constant for a
point of the open ball and a pole of the closed ball: on the sphere the kernel vanishes. -/
private theorem exists_abs_ballGreenKernel_le_of_mem_closedBall (n : ℕ) :
    ∃ C : ℝ, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ x ∈ closedBall 0 1, y ≠ x →
      |ballGreenKernel n y x| ≤ |newtonianKernel n (y - x)| + C := by
  obtain ⟨C, hC⟩ := exists_abs_ballGreenKernel_le n
  refine ⟨|C|, fun y hy x hx hyx ↦ ?_⟩
  rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hx' | hx'
  · exact (hC y hy x (mem_ball_zero_iff.2 hx') hyx).trans (by gcongr; exact le_abs_self C)
  · rw [ballGreenKernel_eq_zero_of_norm_eq_one_right y hx', abs_zero]
    positivity

/-- **Continuity of the Green potential of a bounded density.** For `g` bounded and measurable on
the unit ball, the Green potential `x ↦ ∫_B G(x, y) g(y) dy` is continuous on the closed ball. -/
theorem continuousOn_setIntegral_ballGreenKernel_mul
    (hgm : AEStronglyMeasurable g (volume.restrict (ball 0 1)))
    (hgB : ∀ y ∈ ball 0 1, ‖g y‖ ≤ B) :
    ContinuousOn (fun x ↦ ∫ y in ball 0 1, ballGreenKernel n x y * g y) (closedBall 0 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Set.subsingleton_of_subsingleton.continuousOn _
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  obtain ⟨C, hC⟩ := exists_abs_ballGreenKernel_le_of_mem_closedBall n
  refine ((locallyIntegrable_newtonianKernel n).continuousOn_setIntegral_mul_of_abs_le
    (G := ballGreenKernel n) measurableSet_ball isBounded_ball isBounded_closedBall
    (fun x _ ↦ ((measurable_ballGreenKernel n).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable) hC
    (fun y hy x hx hyx ↦ ?_) hgm hgB).congr fun x _ ↦
      setIntegral_congr_fun measurableSet_ball fun y _ ↦ by rw [ballGreenKernel_comm]
  have hxy : ‖y‖ * ‖x‖ ≠ 1 := ((mul_le_of_le_one_right (norm_nonneg y)
    (mem_closedBall_zero_iff.1 hx)).trans_lt (mem_ball_zero_iff.1 hy)).ne
  have hG : ballGreenKernel n y = fun z ↦ newtonianKernel n (z - y) - ballGreenCorrector n y z :=
    funext (ballGreenKernel_def y)
  rw [hG]
  exact ((contDiffAt_newtonianKernel_sub n (Ne.symm hyx)).continuousAt.sub
    ((continuousAt_ballGreenCorrector hxy).comp
      (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt

end Potential

/-! ### The distributional Laplacian of the Green potential -/

section Laplacian

variable {g : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **The distributional Laplacian of the Green potential.** For `n = 1` or `n ≥ 3` and `g`
integrable on the unit ball, the Green potential `q(x) = ∫_B G(x, y) g(y) dy` satisfies
`∫ Δφ q = -∫ φ g` for every test function `φ` on the ball: `-Δq = g` in the sense of
distributions on the ball. -/
theorem integral_laplacian_mul_setIntegral_ballGreenKernel_mul (hn : n ≠ 2) (hn0 : n ≠ 0)
    (hg : IntegrableOn g (ball 0 1))
    (φ : 𝓓((⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ∫ y in ball 0 1, ballGreenKernel n x y * g y =
      -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * g x := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  have hφ : ContDiff ℝ 2 (φ : EuclideanSpace ℝ (Fin n) → ℝ) := φ.contDiff.of_le (by simp)
  have hΔsupp : Function.support (Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) ⊆ ball 0 1 :=
    (subset_tsupport _).trans ((tsupport_laplacian_subset _).trans φ.tsupport_subset)
  have hφsupp : Function.support (φ : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ ball 0 1 :=
    (subset_tsupport _).trans φ.tsupport_subset
  obtain ⟨C, hC⟩ :=
    hφ.continuous_laplacian.bounded_above_of_compact_support φ.hasCompactSupport.laplacian
  obtain ⟨C', hC'⟩ := exists_abs_ballGreenKernel_le n
  have hGg : Integrable (Function.uncurry fun x y ↦ ballGreenKernel n x y * g y)
      ((volume.restrict (ball 0 1)).prod (volume.restrict (ball 0 1))) :=
    (locallyIntegrable_newtonianKernel n).integrable_uncurry_mul_of_abs_le measurableSet_ball
      isBounded_ball (measurable_ballGreenKernel n).aestronglyMeasurable hC' hg
  have key := Integrable.setIntegral_mul_integral_mul_comm hGg measurableSet_ball
    (fun x y ↦ ballGreenKernel_comm x y) hφ.continuous_laplacian.aestronglyMeasurable hC hΔsupp
  calc ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ∫ y in ball 0 1, ballGreenKernel n x y * g y
      = ∫ x in ball 0 1, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
          ∫ y in ball 0 1, ballGreenKernel n x y * g y :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [Function.notMem_support.1 fun h ↦ hx (hΔsupp h), zero_mul]).symm
    _ = ∫ x in ball 0 1, g x * ∫ y, ballGreenKernel n x y * Δ (φ : _ → ℝ) y := key.symm
    _ = ∫ x in ball 0 1, g x * -(φ : EuclideanSpace ℝ (Fin n) → ℝ) x :=
        setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
          simp only [mul_comm (ballGreenKernel n x _)]
          rw [integral_laplacian_mul_ballGreenKernel hn hn0 (mem_ball_zero_iff.1 hx).le φ]
    _ = -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * g x := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [Function.notMem_support.1 fun h ↦ hx (hφsupp h), neg_zero, mul_zero],
          ← integral_neg]
        simp only [mul_neg, mul_comm]

end Laplacian

/-! ### The representation formulas -/

section Representation

variable {v : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Green's representation formula on the unit ball.** Let `n = 1` or `n ≥ 3`, let `v` be `C²`
on a neighbourhood of the closed unit ball of `ℝⁿ`, and let `h` be harmonic in the open ball,
continuous on the closed ball and equal to `v` on the sphere. Then at every point `x` of the
closed ball

`v(x) = h(x) - ∫_B G(x, y) Δv(y) dy`,

where `G = TauCeti.ballGreenKernel n` is the Green kernel of the ball. -/
theorem eq_sub_setIntegral_ballGreenKernel_mul_laplacian (hn : n ≠ 2) (hn0 : n ≠ 0)
    (hv : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ContDiffAt ℝ 2 v x)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : HarmonicOnNhd h (ball 0 1))
    (hhc : ContinuousOn h (closedBall 0 1)) (hhv : EqOn h v (sphere 0 1))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall 0 1) :
    v x = h x - ∫ y in ball 0 1, ballGreenKernel n x y * Δ v y := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  set q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∫ y in ball 0 1, ballGreenKernel n x y * Δ v y
  set Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 1, isOpen_ball⟩
  have hvc : ContinuousOn v (closedBall 0 1) := fun x hx ↦
    (hv x hx).continuousAt.continuousWithinAt
  have hv2 : ContDiffOn ℝ 2 v Ω := fun x hx ↦ (hv x (ball_subset_closedBall hx)).contDiffWithinAt
  have hΔc : ContinuousOn (Δ v) (closedBall 0 1) := fun x hx ↦
    (hv x hx).continuousAt_laplacian.continuousWithinAt
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_bound_of_continuousOn hΔc
  have hqc : ContinuousOn q (closedBall 0 1) :=
    continuousOn_setIntegral_ballGreenKernel_mul
      ((hΔc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
      fun y hy ↦ hB y (ball_subset_closedBall hy)
  -- `v + q` has distributional Laplacian `Δv - Δv = 0` in the ball, so it is harmonic there.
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
    rw [integral_laplacian_mul_setIntegral_ballGreenKernel_mul hn hn0
      ((hΔc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall) φ,
      add_neg_cancel]
  have hu : HarmonicOnNhd (fun x ↦ v x + q x) (ball 0 1) :=
    (harmonicOnNhd_iff_weaklyHarmonicOn ((hvc.add hqc).mono ball_subset_closedBall)).2 hvq
  -- `v + q` and `h` agree on the sphere, where `q` vanishes, so they agree on the closed ball.
  have huh := eqOn_of_harmonicOnNhd_of_eqOn_frontier (isCompact_closedBall 0 1) (hvc.add hqc) hhc
    (by rwa [interior_closedBall _ one_ne_zero]) (by rwa [interior_closedBall _ one_ne_zero])
    fun y hy ↦ by
      rw [frontier_closedBall _ one_ne_zero] at hy
      have hq : q y = 0 := by
        simp [q, ballGreenKernel_eq_zero_of_norm_eq_one_left (norm_eq_of_mem_sphere ⟨y, hy⟩)]
      simp only [Pi.add_apply, hq, add_zero, hhv hy]
  exact eq_sub_of_add_eq (huh hx)

/-- **Green's representation formula on the unit ball through the Poisson integral.** Let `n = 1`
or `n ≥ 3` and let `v` be `C²` on a neighbourhood of the closed unit ball `B` of `ℝⁿ`. Then at
every point `x` of the open ball

`v(x) = P[v|_S](x) - ∫_B G(x, y) Δv(y) dy`,

where `P` is the Poisson integral of the unit sphere `S` and `G = TauCeti.ballGreenKernel n` the
Green kernel of the ball: `v` is the harmonic extension of its boundary values minus the Green
potential of its Laplacian. -/
theorem eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel_mul_laplacian (hn : n ≠ 2)
    (hn0 : n ≠ 0) (hv : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ContDiffAt ℝ 2 v x)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    v x = ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ v y) x -
      ∫ y in ball 0 1, ballGreenKernel n x y * Δ v y := by
  obtain ⟨u, hu, huc, huv, huP⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eq
    (g := fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ v y)
    (continuous_iff_continuousAt.2 fun y ↦
      (hv y (sphere_subset_closedBall y.property)).continuousAt.comp
        continuous_subtypeVal.continuousAt)
  rw [eq_sub_setIntegral_ballGreenKernel_mul_laplacian hn hn0 hv hu huc
    (fun y hy ↦ huv ⟨y, hy⟩) (ball_subset_closedBall hx), huP hx]

end Representation

end TauCeti
