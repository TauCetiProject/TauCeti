/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.KernelDistributionalLaplacian
public import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# The Coulomb gas kernel as a fundamental solution

In dimension `d`, the Coulomb exponent is `s = d - 2`. After removing the normalizing surface
area of the unit sphere, the real representative of the corresponding Riesz gas kernel is Tau
Ceti's fundamental solution of the negative Laplacian. This includes the logarithmic planar
kernel and the kernel `-|x|` on the line. The distributional identities for the kernel and for
potentials of compactly supported finite measures follow from the point-source identities and
Tonelli's theorem.

## References

* S. Serfaty, *Lectures on Coulomb and Riesz gases*, 2024, arXiv:2407.21194, §1.1.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Laplacian _root_.MeasureTheory Metric Set
open scoped RealInnerProductSpace

variable {n : ℕ}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)

/-- The real representative of the Coulomb gas kernel is the area of the unit sphere times the
real fundamental-solution kernel. At the pole both real representatives take the value zero. -/
theorem toReal_gasKernel_coulomb (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (gasKernel ((n : ℝ) - 2) x).toReal =
      roundSphereVolume (n - 1) * fundamentalSolutionKernel n x := by
  rcases n with _ | _ | _ | n
  · have hx : x = 0 := Subsingleton.elim _ _
    subst x
    norm_num [gasKernel_of_neg, fundamentalSolutionKernel_of_ne_two]
  · norm_num [gasKernel_of_neg, fundamentalSolutionKernel_of_ne_two, Real.rpow_one]
    rw [newtonianKernel_one]
    ring
  · norm_num only [Nat.cast_ofNat, Nat.add_sub_cancel]
    by_cases hx : x = 0
    · subst x
      simp [gasKernel_apply_zero_of_nonneg, fundamentalSolutionKernel_def]
    · rw [gasKernel_zero_apply_of_ne_zero hx, EReal.toReal_coe,
        fundamentalSolutionKernel_def, ite_eq_left rfl, roundSphereVolume_one]
      field_simp
  · norm_num only [Nat.cast_add, Nat.cast_one]
    have _hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hs : 0 < (n : ℝ) + 1 + 1 + 1 - 2 := by linarith
    by_cases hx : x = 0
    · subst x
      rw [gasKernel_apply_zero_of_nonneg hs.le]
      simp [fundamentalSolutionKernel_of_ne_two]
    · have hω := finrank_mul_volume_real_ball_eq_roundSphereVolume
        (E := EuclideanSpace ℝ (Fin (n + 3)))
      rw [finrank_euclideanSpace_fin] at hω
      norm_num only [Nat.cast_add, Nat.cast_one] at hω
      rw [gasKernel_of_ne_zero hs.ne' hx, EReal.toReal_coe,
        fundamentalSolutionKernel_of_ne_two (by omega), newtonianKernel_def, ← hω]
      have hexp : -((n : ℝ) + 1 + 1 + 1 - 2) = 2 - (↑(n + 1 + 1 + 1) : ℝ) := by
        push_cast
        ring
      rw [hexp]
      have hV : volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1 + 1 + 1))) 1) ≠ 0 :=
        (volume_real_unitBall_pos (n + 3)).ne'
      field_simp [hV, hs.ne']
      push_cast
      ring

/-- **The distributional Laplacian of a Coulomb gas potential.** For a compactly supported
finite measure `μ` and a compactly supported `C²` test function `f`, pairing `Δf` with the real
potential `x ↦ ∫ a, g_(n-2)(x-a).toReal dμ(a)` gives `-|Sⁿ⁻¹| ∫ f dμ`. -/
theorem laplacian_gasPotential (hn : n ≠ 0) {μ : Measure Eₙ} [IsFiniteMeasure μ]
    (hμ : IsCompact μ.support) {f : Eₙ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    ∫ x, Δ f x * ∫ a, (gasKernel ((n : ℝ) - 2) (x - a)).toReal ∂μ =
      -roundSphereVolume (n - 1) * ∫ a, f a ∂μ := by
  calc
    ∫ x, Δ f x * ∫ a, (gasKernel ((n : ℝ) - 2) (x - a)).toReal ∂μ =
        ∫ x, roundSphereVolume (n - 1) *
          (Δ f x * ∫ a, fundamentalSolutionKernel n (x - a) ∂μ) := by
      apply integral_congr_ae
      filter_upwards with x
      simp_rw [toReal_gasKernel_coulomb, integral_const_mul]
      ring
    _ = roundSphereVolume (n - 1) * ∫ x, Δ f x *
        ∫ a, fundamentalSolutionKernel n (x - a) ∂μ := by rw [integral_const_mul]
    _ = roundSphereVolume (n - 1) * (-∫ a, f a ∂μ) := congrArg _
      (integral_laplacian_mul_integral_fundamentalSolutionKernel_sub hn hμ hf hc)
    _ = -roundSphereVolume (n - 1) * ∫ a, f a ∂μ := by ring

/-- **The Coulomb gas kernel is the sphere-area multiple of a fundamental solution of `-Δ`.**
For every compactly supported `C²` test function `f` on `ℝⁿ`, pairing `Δf` with the real
representative of `g_(n-2)` gives `-|Sⁿ⁻¹| f(0)`. -/
theorem laplacian_gasKernel (hn : n ≠ 0) {f : Eₙ → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∫ x, Δ f x * (gasKernel ((n : ℝ) - 2) x).toReal =
      -roundSphereVolume (n - 1) * f 0 := by
  simpa only [integral_dirac, sub_zero] using
    laplacian_gasPotential hn (μ := Measure.dirac 0) (by simp) hf hc

end TauCeti
