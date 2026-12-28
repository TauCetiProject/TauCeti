/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.BlochWigner
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.SingleValued

/-!
# The Laplacian and the sign of the Bloch–Wigner function

The Bloch–Wigner function `D(z) = Im Li₂(z) + arg (1 - z) log |z|` is real analytic off `{0, 1}`,
and differentiating `dD = log |z| d arg (1 - z) - log |1 - z| d arg z` once more gives its Euclidean
Laplacian

`ΔD(z) = -2 Im z / (|z|² |1 - z|²)`.

So `D` is strictly superharmonic on the upper half-plane and strictly subharmonic on the lower one.
Since `D` vanishes on the real axis and at infinity, the minimum principle gives `D(z) > 0` for
`Im z > 0`, and by conjugation `D(z) < 0` for `Im z < 0`: the sign of `D(z)` is the sign of `Im z`,
and `D` vanishes exactly on the real axis.

For `Im z > 0` the number `D(z)` is classically the volume of the ideal hyperbolic tetrahedron with
vertices `∞, 0, 1, z`. The positivity proved here is purely analytic and uses no hyperbolic
geometry, so it is available for constructing such volumes.

## Main results

* `TauCeti.Polylog.laplacian_blochWigner`: the Laplacian of `D` at `z ≠ 0, 1`.
* `TauCeti.Polylog.laplacian_blochWigner_neg`, `TauCeti.Polylog.laplacian_blochWigner_pos`: its sign
  on the upper and on the lower half-plane.
* `TauCeti.Polylog.blochWigner_pos`, `TauCeti.Polylog.blochWigner_neg`: `D` is positive on the upper
  and negative on the lower half-plane.
* `TauCeti.Polylog.sign_blochWigner`: `D(z)` and `Im z` have the same sign, with the consequences
  `TauCeti.Polylog.blochWigner_pos_iff`, `TauCeti.Polylog.blochWigner_neg_iff` and
  `TauCeti.Polylog.blochWigner_eq_zero_iff`.

## References

* Don Zagier, *The dilogarithm function*, in Frontiers in Number Theory, Physics, and
  Geometry II (2007), Part I, §3, p. 10.
* Alexander B. Goncharov, *Explicit regulator maps on polylogarithmic motivic complexes*,
  arXiv:math/0003086, §4, Lemma 4.2, (29), p. 18, for the differential of `D`.
-/

public section

open Complex Filter Set InnerProductSpace Laplacian
open scoped ComplexConjugate Topology

namespace TauCeti.Polylog

/-- **The Laplacian of the Bloch–Wigner function**: `ΔD(z) = -2 Im z / (|z|² |1 - z|²)` for
`z ≠ 0, 1`, the points of the cut `(1, ∞)` included. -/
theorem laplacian_blochWigner {z : ℂ} (h₀ : z ≠ 0) (h₁ : z ≠ 1) :
    Δ blochWigner z = -2 * z.im / (‖z‖ ^ 2 * ‖1 - z‖ ^ 2) := by
  have h₁' : z - 1 ≠ 0 := sub_ne_zero.mpr h₁
  have h₂ : 1 - z ≠ 0 := sub_ne_zero.mpr h₁.symm
  -- The real derivative of `c(z) = log |z| / (z - 1) - log |1 - z| / z`, where `dD = Im (c dz)`.
  have hlog := ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_log_norm_of_ne h₀)
  have hlog₁ := ofRealCLM.hasFDerivAt.comp z ((hasFDerivAt_log_norm_of_ne h₂).comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_sub 1))
  have hinv : HasDerivAt (fun w : ℂ ↦ w⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv h₀
  have hinv₁ : HasDerivAt (fun w : ℂ ↦ (w - 1)⁻¹) (-1 / (z - 1) ^ 2) z :=
    ((hasDerivAt_id' z).sub_const 1).fun_inv h₁'
  have hc := (hlog.mul (hinv₁.hasFDerivAt.restrictScalars ℝ)).sub
    (hlog₁.mul (hinv.hasFDerivAt.restrictScalars ℝ))
  -- So the derivative of `w ↦ dD(w)[v]` is `Im (dc · v)`; take `v = 1` and `v = i`.
  have hdir (v : ℂ) := (imCLM.hasFDerivAt.comp z (hc.mul_const v)).congr_of_eventuallyEq
    (f₁ := fun w ↦ fderiv ℝ blochWigner w v) (by
      filter_upwards [isOpen_ne.mem_nhds h₀, isOpen_ne.mem_nhds h₁] with w hw₀ hw₁
      rw [(hasFDerivAt_blochWigner hw₀ hw₁).fderiv]
      simp [div_eq_mul_inv])
  have hd : DifferentiableAt ℝ (fderiv ℝ blochWigner) z :=
    (analyticAt_blochWigner h₀ h₁).fderiv.differentiableAt
  rw [laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hd, (hdir 1).fderiv,
    (hdir I).fderiv]
  have hn : normSq z ≠ 0 := (normSq_pos.mpr h₀).ne'
  have hn' : normSq (z - 1) ≠ 0 := (normSq_pos.mpr h₁').ne'
  simp [Complex.sq_norm, norm_sub_rev 1 z]
  field_simp
  simp [normSq_apply]
  ring

/-- The Bloch–Wigner function is strictly superharmonic on the upper half-plane. -/
theorem laplacian_blochWigner_neg {z : ℂ} (hz : 0 < z.im) : Δ blochWigner z < 0 := by
  have h₀ : z ≠ 0 := ne_of_apply_ne im (by simpa using hz.ne')
  have h₁ : z ≠ 1 := ne_of_apply_ne im (by simpa using hz.ne')
  rw [laplacian_blochWigner h₀ h₁]
  have := norm_pos_iff.mpr h₀
  have := norm_pos_iff.mpr (sub_ne_zero.mpr h₁.symm)
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- The Bloch–Wigner function is strictly subharmonic on the lower half-plane. -/
theorem laplacian_blochWigner_pos {z : ℂ} (hz : z.im < 0) : 0 < Δ blochWigner z := by
  have h₀ : z ≠ 0 := ne_of_apply_ne im (by simpa using hz.ne)
  have h₁ : z ≠ 1 := ne_of_apply_ne im (by simpa using hz.ne)
  rw [laplacian_blochWigner h₀ h₁]
  have := norm_pos_iff.mpr h₀
  have := norm_pos_iff.mpr (sub_ne_zero.mpr h₁.symm)
  exact div_pos (by linarith) (by positivity)

private lemma contDiffAt_blochWigner_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    ContDiffAt ℝ 2 blochWigner z :=
  (analyticAt_blochWigner (ne_of_apply_ne im (by simpa using hz.ne'))
    (ne_of_apply_ne im (by simpa using hz.ne'))).contDiffAt

/-- The weak form of positivity: the maximum principle on the closed upper half-plane for `-D`,
which vanishes on the boundary and at infinity. -/
private lemma blochWigner_nonneg {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ blochWigner z := by
  have hK : IsClosed (im ⁻¹' Ici 0) := isClosed_Ici.preimage continuous_im
  have hint {w : ℂ} (hw : w ∈ interior (im ⁻¹' Ici 0)) : 0 < w.im := by
    rwa [interior_preimage_im, interior_Ici] at hw
  have h := le_of_laplacian_nonneg_of_eventually_le_add_mul (u := -blochWigner)
    (h := fun _ ↦ 1) (m := 0) hK continuous_blochWigner.neg.continuousOn continuousOn_const
    (fun w hw _ ↦ (contDiffAt_blochWigner_of_im_pos (hint hw)).neg)
    (fun w hw _ ↦ by
      rw [laplacian_neg, Pi.neg_apply]
      exact neg_nonneg.mpr (laplacian_blochWigner_neg (hint hw)).le)
    (fun _ _ ↦ contDiffAt_const) (fun w _ ↦ by simp)
    (fun w hw ↦ by
      rw [frontier_preimage_im, frontier_Ici] at hw
      simp [blochWigner_eq_zero_of_im_eq_zero hw])
    (fun ε hε ↦ (tendsto_blochWigner_cocompact.eventually_const_lt
      (neg_lt_zero.mpr hε)).filter_mono inf_le_left |>.mono fun w hw ↦ by
        rw [Pi.neg_apply]; linarith) (x := z) hz
  simpa using h

/-- **The Bloch–Wigner function is positive on the upper half-plane.** -/
theorem blochWigner_pos {z : ℂ} (hz : 0 < z.im) : 0 < blochWigner z := by
  -- A zero would be an interior local minimum, which strict superharmonicity excludes.
  refine (blochWigner_nonneg hz.le).lt_of_ne' fun h ↦ ?_
  refine not_isLocalMin_of_laplacian_neg (contDiffAt_blochWigner_of_im_pos hz)
    (laplacian_blochWigner_neg hz) ?_
  filter_upwards [(isOpen_Ioi.preimage continuous_im).mem_nhds hz] with w hw
  exact h ▸ blochWigner_nonneg (le_of_lt hw)

/-- The Bloch–Wigner function is negative on the lower half-plane. -/
theorem blochWigner_neg {z : ℂ} (hz : z.im < 0) : blochWigner z < 0 := by
  have h := blochWigner_pos (z := conj z) (by simpa using hz)
  rwa [blochWigner_conj, neg_pos] at h

/-- The Bloch–Wigner function `D(z)` has the sign of `Im z`. -/
@[simp]
theorem sign_blochWigner (z : ℂ) : SignType.sign (blochWigner z) = SignType.sign z.im := by
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · rw [sign_neg hz, sign_neg (blochWigner_neg hz)]
  · rw [hz, blochWigner_eq_zero_of_im_eq_zero hz]
  · rw [sign_pos hz, sign_pos (blochWigner_pos hz)]

/-- `D(z)` is positive exactly on the upper half-plane. -/
@[simp]
theorem blochWigner_pos_iff {z : ℂ} : 0 < blochWigner z ↔ 0 < z.im := by
  rw [← sign_eq_one_iff, sign_blochWigner, sign_eq_one_iff]

/-- `D(z)` is negative exactly on the lower half-plane. -/
@[simp]
theorem blochWigner_neg_iff {z : ℂ} : blochWigner z < 0 ↔ z.im < 0 := by
  rw [← sign_eq_neg_one_iff, sign_blochWigner, sign_eq_neg_one_iff]

/-- `D(z)` vanishes exactly on the real axis. -/
@[simp]
theorem blochWigner_eq_zero_iff {z : ℂ} : blochWigner z = 0 ↔ z.im = 0 := by
  rw [← sign_eq_zero_iff, sign_blochWigner, sign_eq_zero_iff]

end TauCeti.Polylog
