/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Planar
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
public import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Topology.MetricSpace.Defs

/-!
# The planar Green kernel on a disk

Translation and dilation carry the Green kernel of the complex unit disk to any disk of
positive radius. The resulting kernel is harmonic away from its pole, positive in the disk,
and zero on its boundary. Its singular part is the scaled planar Newtonian kernel;
the difference is harmonic throughout the disk. These properties allow the kernel to be
used in Green-potential representations on balls with arbitrary center and radius.

The kernel is symmetric in its pole and its point (`TauCeti.planarGreenKernelDisk_comm`), and with
its pole at the centre it is `(2π)⁻¹ log (R / ‖z - c‖)`
(`TauCeti.planarGreenKernelDisk_center_left`). For a pole `a` and a point `z ≠ a` of the closed
disk it is nonnegative (`TauCeti.planarGreenKernelDisk_nonneg`) and at most
`(2π)⁻¹ log (2R / ‖z - a‖)` (`TauCeti.planarGreenKernelDisk_le`), so it is dominated by the
Newtonian kernel up to a constant (`TauCeti.abs_planarGreenKernelDisk_le`).

Off the diagonal the kernel is `Φ(z - a)` minus its corrector `TauCeti.planarGreenCorrectorDisk`,
the reflected logarithmic term normalized by the constant `(2π)⁻¹ log R`
(`TauCeti.planarGreenKernelDisk_eq_sub_planarGreenCorrectorDisk`). The corrector is harmonic in the
disk (`TauCeti.harmonicOnNhd_planarGreenCorrectorDisk`), jointly smooth up to the boundary circle in
one variable (`TauCeti.contDiffOn_planarGreenCorrectorDisk`), and equal to `Φ(z - a)` when the pole
lies on the circle
(`TauCeti.planarGreenCorrectorDisk_eq_planarNewtonianKernel_sub_of_norm_sub_eq_left`).

The normalization follows the standard method-of-images formula in Evans,
*Partial Differential Equations*, Chapter 2, Section 2.2.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace

/-- The Dirichlet Green kernel of the disk `Metric.ball c R`, obtained from the unit-disk
kernel by the similarity `z ↦ R⁻¹ • (z - c)`. The parameter `R` is intended to be positive. -/
def planarGreenKernelDisk (c : ℂ) (R : ℝ) (a z : ℂ) : ℝ :=
  planarGreenKernel (R⁻¹ • (a - c)) (R⁻¹ • (z - c))

/-- The disk kernel is the unit-disk kernel in normalized coordinates. -/
theorem planarGreenKernelDisk_def (c : ℂ) (R : ℝ) (a z : ℂ) :
    planarGreenKernelDisk c R a z =
      planarGreenKernel (R⁻¹ • (a - c)) (R⁻¹ • (z - c)) := by
  rw [planarGreenKernelDisk]

/-- The disk kernel specializes to the unit-disk kernel. -/
@[simp] theorem planarGreenKernelDisk_zero_one (a z : ℂ) :
    planarGreenKernelDisk 0 1 a z = planarGreenKernel a z := by
  simp [planarGreenKernelDisk]

/-- The Green kernel is harmonic in the disk away from its pole. -/
theorem harmonicAt_planarGreenKernelDisk {c a z : ℂ} {R : ℝ}
    (ha : ‖a - c‖ < R) (hz : ‖z - c‖ < R) (hza : z ≠ a) :
    HarmonicAt (planarGreenKernelDisk c R a) z := by
  have hR : 0 < R := (norm_nonneg _).trans_lt ha
  have hRne : R⁻¹ ≠ 0 := inv_ne_zero hR.ne'
  have hnormalized : R⁻¹ • (z - c) ≠ R⁻¹ • (a - c) := by
    intro heq
    have := smul_right_injective ℂ hRne heq
    exact hza (sub_left_inj.mp this)
  have hh := harmonicAt_planarGreenKernel ((norm_inv_smul_lt_one_iff hR).2 ha)
    ((norm_inv_smul_lt_one_iff hR).2 hz) hnormalized
  have hfun : planarGreenKernelDisk c R a =
      fun w : ℂ ↦ planarGreenKernel (R⁻¹ • (a - c)) (-(R⁻¹ • c) + R⁻¹ • w) := by
    funext w
    simp only [planarGreenKernelDisk_def, smul_sub, neg_add_eq_sub]
  rw [hfun]
  exact (harmonicAt_comp_const_add_smul_iff (x := -(R⁻¹ • c)) hRne).2
    (by simpa only [smul_sub, neg_add_eq_sub] using hh)

/-- The Green kernel vanishes on the boundary circle of its disk. For `R = 0` the circle is the
point `c`, and the kernel is identically zero. -/
@[simp] theorem planarGreenKernelDisk_eq_zero_of_norm_sub_eq {c a z : ℂ} {R : ℝ}
    (hz : ‖z - c‖ = R) : planarGreenKernelDisk c R a z = 0 := by
  rcases ((norm_nonneg _).trans_eq hz).eq_or_lt with rfl | hR
  · simp [planarGreenKernelDisk_def]
  · exact planarGreenKernel_eq_zero_of_norm_eq_one ((norm_inv_smul_eq_one_iff hR).2 hz)

/-- The Green kernel is strictly positive inside the disk away from its pole. -/
theorem planarGreenKernelDisk_pos {c a z : ℂ} {R : ℝ}
    (ha : ‖a - c‖ < R) (hz : ‖z - c‖ < R) (hza : z ≠ a) :
    0 < planarGreenKernelDisk c R a z := by
  have hR : 0 < R := (norm_nonneg _).trans_lt ha
  have hRne : R⁻¹ ≠ 0 := inv_ne_zero hR.ne'
  have hnormalized : R⁻¹ • (z - c) ≠ R⁻¹ • (a - c) := by
    intro heq
    have := smul_right_injective ℂ hRne heq
    exact hza (sub_left_inj.mp this)
  exact planarGreenKernel_pos ((norm_inv_smul_lt_one_iff hR).2 ha)
    ((norm_inv_smul_lt_one_iff hR).2 hz) hnormalized

/-- The difference between the disk Green kernel and its scaled Newtonian singularity is
harmonic throughout the disk, including at the pole. The scale matters at the pole because
the totalized logarithmic kernel has the assigned value zero there. -/
theorem harmonicAt_planarGreenKernelDisk_sub_newtonianKernel {c a z : ℂ} {R : ℝ}
    (ha : ‖a - c‖ < R) (hz : ‖z - c‖ < R) :
    HarmonicAt (fun w : ℂ ↦ planarGreenKernelDisk c R a w -
      planarNewtonianKernel (R⁻¹ • (w - a))) z := by
  have hR : 0 < R := (norm_nonneg _).trans_lt ha
  have hRne : R⁻¹ ≠ 0 := inv_ne_zero hR.ne'
  have hh := harmonicAt_planarGreenKernel_sub_newtonianKernel
    ((norm_inv_smul_lt_one_iff hR).2 ha) ((norm_inv_smul_lt_one_iff hR).2 hz)
  have hfun : (fun w : ℂ ↦ planarGreenKernelDisk c R a w -
      planarNewtonianKernel (R⁻¹ • (w - a))) =
      fun w : ℂ ↦ planarGreenKernel (R⁻¹ • (a - c)) (-(R⁻¹ • c) + R⁻¹ • w) -
        planarNewtonianKernel ((-(R⁻¹ • c) + R⁻¹ • w) - R⁻¹ • (a - c)) := by
    funext w
    rw [planarGreenKernelDisk_def]
    simp only [smul_sub, neg_add_eq_sub]
    congr 1
    abel_nf
  rw [hfun]
  exact (harmonicAt_comp_const_add_smul_iff (x := -(R⁻¹ • c)) hRne).2
    (by simpa only [neg_add_eq_sub, ← smul_sub] using hh)

/-- The disk kernel is symmetric in the pole and the point. -/
theorem planarGreenKernelDisk_comm (c : ℂ) (R : ℝ) (a z : ℂ) :
    planarGreenKernelDisk c R a z = planarGreenKernelDisk c R z a := by
  rw [planarGreenKernelDisk_def, planarGreenKernelDisk_def, planarGreenKernel_comm]

/-- The disk kernel is jointly measurable in the pole and the point. -/
@[fun_prop]
theorem measurable_planarGreenKernelDisk (c : ℂ) (R : ℝ) :
    Measurable (Function.uncurry (planarGreenKernelDisk c R)) := by
  have h : Function.uncurry (planarGreenKernelDisk c R) =
      Function.uncurry planarGreenKernel ∘ fun p : ℂ × ℂ ↦ (R⁻¹ • (p.1 - c), R⁻¹ • (p.2 - c)) :=
    funext fun p ↦ planarGreenKernelDisk_def c R p.1 p.2
  rw [h]
  exact measurable_planarGreenKernel.comp (by fun_prop)

/-- The Green kernel of a positive-radius disk with its pole in the closed disk is differentiable
at every other point of the closed disk. For a pole on the boundary circle the kernel is
identically zero. -/
theorem differentiableAt_planarGreenKernelDisk {c a z : ℂ} {R : ℝ}
    (ha : ‖a - c‖ ≤ R) (hz : ‖z - c‖ ≤ R) (hza : z ≠ a) :
    DifferentiableAt ℝ (planarGreenKernelDisk c R a) z := by
  have hR : 0 < R := Metric.pos_of_mem_closedBall_of_ne
    (mem_closedBall_iff_norm.2 hz) (mem_closedBall_iff_norm.2 ha) hza
  rcases ha.lt_or_eq with ha | ha
  swap
  · have h0 : planarGreenKernelDisk c R a = fun _ ↦ 0 := funext fun w ↦ by
      rw [planarGreenKernelDisk_comm, planarGreenKernelDisk_eq_zero_of_norm_sub_eq ha]
    rw [h0]
    exact differentiableAt_const _
  have hcoord : DifferentiableAt ℝ (fun w : ℂ => R⁻¹ • (w - c)) z := by
    fun_prop
  have hne : R⁻¹ • (z - c) - R⁻¹ • (a - c) ≠ 0 := by
    rw [← smul_sub, sub_sub_sub_cancel_right]
    exact smul_ne_zero (inv_ne_zero hR.ne') (sub_ne_zero.2 hza)
  have hca : 1 - starRingEnd ℂ (R⁻¹ • (a - c)) * R⁻¹ • (z - c) ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      ((norm_inv_smul_le_iff hR).2 (by rwa [mul_one])) ((norm_inv_smul_lt_one_iff hR).2 ha)
  -- The disk kernel is opaque here, so use its public equation to rewrite the whole function.
  have hfun : planarGreenKernelDisk c R a =
      fun w : ℂ => planarGreenKernel (R⁻¹ • (a - c)) (R⁻¹ • (w - c)) :=
    funext (planarGreenKernelDisk_def c R a)
  rw [hfun]
  simpa only [Function.comp_def] using
    (differentiableAt_planarGreenKernel hne hca).comp z hcoord

/-- With its pole at the centre, the disk kernel is `G(c, z) = (2π)⁻¹ log (R / ‖z - c‖)`. -/
@[simp] theorem planarGreenKernelDisk_center_left (c : ℂ) (R : ℝ) (z : ℂ) :
    planarGreenKernelDisk c R c z = (2 * Real.pi)⁻¹ * Real.log (R / ‖z - c‖) := by
  rw [planarGreenKernelDisk_def, sub_self, smul_zero, planarGreenKernel_zero_left]
  rcases eq_or_ne R 0 with rfl | hR
  · simp
  rcases eq_or_ne z c with rfl | hz
  · simp
  have hz' : ‖z - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hz)
  rw [planarNewtonianKernel_smul (inv_ne_zero hR) (sub_ne_zero.2 hz), Real.log_inv,
    planarNewtonianKernel_def, Real.log_div hR hz']
  ring

/-- Evaluated at the centre, the disk kernel with pole `a` is
`G(a, c) = (2π)⁻¹ log (R / ‖a - c‖)`. -/
@[simp] theorem planarGreenKernelDisk_center_right (c : ℂ) (R : ℝ) (a : ℂ) :
    planarGreenKernelDisk c R a c = (2 * Real.pi)⁻¹ * Real.log (R / ‖a - c‖) := by
  rw [planarGreenKernelDisk_comm, planarGreenKernelDisk_center_left]

/-- The Green kernel is nonnegative on the closed disk away from its pole, for a pole in the closed
disk: it is positive in the open disk and zero as soon as the pole or the point lies on the
boundary circle. -/
theorem planarGreenKernelDisk_nonneg {c a z : ℂ} {R : ℝ} (ha : ‖a - c‖ ≤ R)
    (hz : ‖z - c‖ ≤ R) (hza : z ≠ a) : 0 ≤ planarGreenKernelDisk c R a z := by
  rcases ha.lt_or_eq with ha | ha
  · rcases hz.lt_or_eq with hz | hz
    · exact (planarGreenKernelDisk_pos ha hz hza).le
    · exact (planarGreenKernelDisk_eq_zero_of_norm_sub_eq hz).ge
  · rw [planarGreenKernelDisk_comm]
    exact (planarGreenKernelDisk_eq_zero_of_norm_sub_eq ha).ge

/-- On the diagonal of the closed disk the kernel is nonpositive: `G(z, z) = -Φ(1 - ‖z'‖²)` for
the normalized point `z' = R⁻¹ • (z - c)`, and `0 ≤ 1 - ‖z'‖² ≤ 1`. -/
theorem planarGreenKernelDisk_self_nonpos {c z : ℂ} {R : ℝ} (hz : ‖z - c‖ ≤ R) :
    planarGreenKernelDisk c R z z ≤ 0 := by
  set z' := R⁻¹ • (z - c)
  have hz' : ‖z'‖ ≤ 1 := by
    rw [norm_inv_smul_of_nonneg ((norm_nonneg _).trans hz)]
    exact div_le_one_of_le₀ hz ((norm_nonneg _).trans hz)
  have hre : 1 - starRingEnd ℂ z' * z' = ((1 - ‖z'‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']
    push_cast
    ring
  rw [planarGreenKernelDisk_def, planarGreenKernel_def, sub_self, planarNewtonianKernel_zero,
    zero_sub, neg_nonpos, planarNewtonianKernel_nonneg_iff, hre, Complex.norm_real,
    Real.norm_of_nonneg (by nlinarith [norm_nonneg z'])]
  nlinarith [norm_nonneg z']

/-- **The logarithmic bound on the disk kernel.** For a pole `a` and a point `z` of the closed
disk, `G(a, z) ≤ (2π)⁻¹ log (2R / ‖z - a‖)`. Away from the pole this is the unit-disk bound
`TauCeti.planarGreenKernel_le` in normalized coordinates, and at the pole both sides are at most
`0` (the right side is `log 0 = 0`). -/
theorem planarGreenKernelDisk_le {c a z : ℂ} {R : ℝ} (ha : ‖a - c‖ ≤ R) (hz : ‖z - c‖ ≤ R) :
    planarGreenKernelDisk c R a z ≤ (2 * Real.pi)⁻¹ * Real.log (2 * R / ‖z - a‖) := by
  rcases eq_or_ne z a with rfl | hza
  · -- At the pole the right side is `log 0 = 0`.
    rw [sub_self, norm_zero, div_zero, Real.log_zero, mul_zero]
    exact planarGreenKernelDisk_self_nonpos hz
  have hR : 0 < R := Metric.pos_of_mem_closedBall_of_ne
    (mem_closedBall_iff_norm.2 hz) (mem_closedBall_iff_norm.2 ha) hza
  have ha' : ‖R⁻¹ • (a - c)‖ ≤ 1 := by rw [norm_inv_smul_le_iff hR, mul_one]; exact ha
  have hz' : ‖R⁻¹ • (z - c)‖ ≤ 1 := by rw [norm_inv_smul_le_iff hR, mul_one]; exact hz
  have hd : ‖z - a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hza)
  have h := planarGreenKernel_le ha' hz'
  -- Scaling gives `Φ(R⁻¹ • (z - a)) = Φ(z - a) + (2π)⁻¹ log R`.
  rw [← planarGreenKernelDisk_def, ← smul_sub, sub_sub_sub_cancel_right,
    planarNewtonianKernel_smul (inv_ne_zero hR.ne') (sub_ne_zero.2 hza), Real.log_inv,
    planarNewtonianKernel_def, planarNewtonianKernel_def, Complex.norm_two] at h
  rw [Real.log_div (by positivity) hd, Real.log_mul two_ne_zero hR.ne']
  linarith

/-- **The disk kernel is dominated by the Newtonian kernel.** For a pole `a` and a point `z ≠ a`
of the closed disk, `|G(a, z)| ≤ |Φ(z - a)| + |(2π)⁻¹ log (2R)|`, where
`Φ = TauCeti.planarNewtonianKernel`. So the disk kernel is as integrable as `Φ`. -/
theorem abs_planarGreenKernelDisk_le {c a z : ℂ} {R : ℝ} (ha : ‖a - c‖ ≤ R)
    (hz : ‖z - c‖ ≤ R) (hza : z ≠ a) :
    |planarGreenKernelDisk c R a z| ≤
      |planarNewtonianKernel (z - a)| + |(2 * Real.pi)⁻¹ * Real.log (2 * R)| := by
  have hR : 0 < R := Metric.pos_of_mem_closedBall_of_ne
    (mem_closedBall_iff_norm.2 hz) (mem_closedBall_iff_norm.2 ha) hza
  have hd : ‖z - a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hza)
  have hle := planarGreenKernelDisk_le ha hz
  rw [Real.log_div (by positivity) hd] at hle
  rw [abs_of_nonneg (planarGreenKernelDisk_nonneg ha hz hza)]
  have h₁ := le_abs_self (planarNewtonianKernel (z - a))
  have h₂ := le_abs_self ((2 * Real.pi)⁻¹ * Real.log (2 * R))
  rw [planarNewtonianKernel_def] at h₁ ⊢
  linarith

/-! ### The corrector -/

/-- The corrector of the Dirichlet Green kernel of the disk `Metric.ball c R`:
`Φ(1 - conj a' * z') - (2π)⁻¹ log R` in the normalized coordinates `a' = R⁻¹ • (a - c)` and
`z' = R⁻¹ • (z - c)`, where `Φ = TauCeti.planarNewtonianKernel`. The constant makes the Green kernel
`Φ(z - a)` minus the corrector (`TauCeti.planarGreenKernelDisk_eq_sub_planarGreenCorrectorDisk`). -/
def planarGreenCorrectorDisk (c : ℂ) (R : ℝ) (a z : ℂ) : ℝ :=
  planarNewtonianKernel (1 - starRingEnd ℂ (R⁻¹ • (a - c)) * (R⁻¹ • (z - c))) -
    (2 * Real.pi)⁻¹ * Real.log R

/-- The defining formula for the corrector of the Green kernel of a disk. -/
theorem planarGreenCorrectorDisk_def (c : ℂ) (R : ℝ) (a z : ℂ) :
    planarGreenCorrectorDisk c R a z =
      planarNewtonianKernel (1 - starRingEnd ℂ (R⁻¹ • (a - c)) * (R⁻¹ • (z - c))) -
        (2 * Real.pi)⁻¹ * Real.log R := by
  rw [planarGreenCorrectorDisk]

/-- The corrector of the unit disk is the reflected logarithmic term `Φ(1 - conj a * z)`. -/
@[simp] theorem planarGreenCorrectorDisk_zero_one (a z : ℂ) :
    planarGreenCorrectorDisk 0 1 a z = planarNewtonianKernel (1 - starRingEnd ℂ a * z) := by
  simp [planarGreenCorrectorDisk_def]

/-- The corrector of the Green kernel of a disk is symmetric in the pole and the point. -/
theorem planarGreenCorrectorDisk_comm (c : ℂ) (R : ℝ) (a z : ℂ) :
    planarGreenCorrectorDisk c R a z = planarGreenCorrectorDisk c R z a := by
  rw [planarGreenCorrectorDisk_def, planarGreenCorrectorDisk_def,
    planarNewtonianKernel_one_sub_conj_mul_comm]

/-- Off the diagonal the Green kernel of a disk is the Newtonian kernel minus the corrector:
`G(a, z) = Φ(z - a) - φ(a, z)`. -/
theorem planarGreenKernelDisk_eq_sub_planarGreenCorrectorDisk {c a z : ℂ} {R : ℝ} (hR : R ≠ 0)
    (hza : z ≠ a) :
    planarGreenKernelDisk c R a z =
      planarNewtonianKernel (z - a) - planarGreenCorrectorDisk c R a z := by
  rw [planarGreenKernelDisk_def, planarGreenKernel_def, planarGreenCorrectorDisk_def, ← smul_sub,
    sub_sub_sub_cancel_right,
    planarNewtonianKernel_smul (inv_ne_zero hR) (sub_ne_zero.2 hza), Real.log_inv]
  ring

/-- For a pole `a` on the circle `‖a - c‖ = R` the corrector is the Newtonian kernel `Φ(z - a)`,
at every point `z ≠ a`. -/
theorem planarGreenCorrectorDisk_eq_planarNewtonianKernel_sub_of_norm_sub_eq_left {c a z : ℂ}
    {R : ℝ} (hR : R ≠ 0) (ha : ‖a - c‖ = R) (hza : z ≠ a) :
    planarGreenCorrectorDisk c R a z = planarNewtonianKernel (z - a) := by
  have h := planarGreenKernelDisk_eq_sub_planarGreenCorrectorDisk (c := c) hR hza
  rw [planarGreenKernelDisk_comm, planarGreenKernelDisk_eq_zero_of_norm_sub_eq ha] at h
  linarith

/-- **The corrector is harmonic in the disk**, for a pole in the disk. -/
theorem harmonicOnNhd_planarGreenCorrectorDisk {c a : ℂ} {R : ℝ} (ha : ‖a - c‖ < R) :
    HarmonicOnNhd (planarGreenCorrectorDisk c R a) (Metric.ball c R) := by
  intro z hz
  have h := (harmonicAt_planarGreenKernelDisk_sub_newtonianKernel ha
    (mem_ball_iff_norm.1 hz)).neg.sub (harmonicAt_const ((2 * Real.pi)⁻¹ * Real.log R))
  convert h using 1
  funext w
  simp only [planarGreenCorrectorDisk_def, Pi.sub_apply, Pi.neg_apply, planarGreenKernelDisk_def,
    planarGreenKernel_def, ← smul_sub, sub_sub_sub_cancel_right]
  ring

/-- The corrector of the Green kernel of a disk is jointly smooth wherever
`‖a - c‖ * ‖z - c‖ ≠ R ^ 2`, in particular when one of the points lies in the closed disk and the
other in the open disk. -/
theorem contDiffOn_planarGreenCorrectorDisk (c : ℂ) (R : ℝ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (fun p : ℂ × ℂ ↦ planarGreenCorrectorDisk c R p.1 p.2)
      {p | ‖p.1 - c‖ * ‖p.2 - c‖ ≠ R ^ 2} := by
  intro p hp
  simp only [planarGreenCorrectorDisk_def]
  have hinner : ContDiff ℝ k fun p : ℂ × ℂ ↦
      1 - starRingEnd ℂ (R⁻¹ • (p.1 - c)) * (R⁻¹ • (p.2 - c)) :=
    contDiff_const.sub ((Complex.conjCLE.contDiff.comp
      ((contDiff_fst.sub contDiff_const).const_smul R⁻¹)).mul
      ((contDiff_snd.sub contDiff_const).const_smul R⁻¹))
  refine (((contDiffAt_planarNewtonianKernel fun h ↦ hp ?_).comp p hinner.contDiffAt).sub
    contDiffAt_const).contDiffWithinAt
  -- If the reflected term vanishes, its two factors have norms with product `1`.
  have hn := congrArg norm (sub_eq_zero.1 h)
  rw [norm_one, norm_mul, Complex.norm_conj, norm_smul, norm_smul, norm_inv, Real.norm_eq_abs] at hn
  have hR : |R| ≠ 0 := fun h0 ↦ by simp [h0] at hn
  have h2 : ‖p.1 - c‖ * ‖p.2 - c‖ = |R| ^ 2 := by
    field_simp at hn
    linarith
  rw [h2, sq_abs]

/-- The corrector of the Green kernel of a disk is jointly measurable. -/
@[fun_prop]
theorem measurable_planarGreenCorrectorDisk (c : ℂ) (R : ℝ) :
    Measurable (Function.uncurry (planarGreenCorrectorDisk c R)) := by
  have h : Function.uncurry (planarGreenCorrectorDisk c R) = fun p : ℂ × ℂ ↦
      planarNewtonianKernel (1 - starRingEnd ℂ (R⁻¹ • (p.1 - c)) * (R⁻¹ • (p.2 - c))) -
        (2 * Real.pi)⁻¹ * Real.log R :=
    funext fun p ↦ planarGreenCorrectorDisk_def c R p.1 p.2
  rw [h]
  have hconj : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  fun_prop

end TauCeti

end

end
