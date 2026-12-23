/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Plancherel.Equality

/-!
# The non-linear Fourier transform determines the scattering data

Let `q` be square-integrable on `[0, ∞)`, let `q^ = ρ(∞, ·)` be its non-linear Fourier transform
on the upper half-plane (`TauCeti.diracScatteringRhoLimit`) and `q^*` its boundary function on `ℝ`
(`TauCeti.diracNonlinearFourierBoundary`). As `a(∞, ·)` is the outer function of its boundary
log-modulus and `log |a(∞, x)| = -½ log (1 - |q^*(x)|²)` almost everywhere, `a(∞, ·)` is explicitly
determined by `|q^*|`, and `b(∞, ·) = q^ a(∞, ·)` by `q^*`. The Plancherel identity shows that the
transform vanishes only for the zero potential.

## Main results

* `TauCeti.diracScatteringALimit_eq_exp_integral_log_one_sub`: for `Im z > 0`,
  `a(∞, z) = exp (-(2πi)⁻¹ ∫ log (1 - |q^*(x)|²) / (x - z) dx)`;
* `TauCeti.eqOn_diracScatteringALimit_of_ae_norm_eq`: two potentials with `|q^*| = |p^*|` almost
  everywhere have the same `a(∞, ·)` on the upper half-plane;
* `TauCeti.eqOn_diracScatteringBLimit_of_ae_eq`: two potentials with `q^* = p^*` almost everywhere
  have the same `b(∞, ·)` on the upper half-plane;
* `TauCeti.diracNonlinearFourierBoundary_ae_eq_iff_eqOn`: `q^* = p^*` almost everywhere exactly when
  `q^ = p^` on the upper half-plane (the converse direction holds everywhere on `ℝ` and for all
  potentials, `TauCeti.diracNonlinearFourierBoundary_eq_of_eqOn`);
* `TauCeti.diracNonlinearFourierBoundary_ae_eq_zero_iff` and
  `TauCeti.eqOn_diracScatteringRhoLimit_zero_iff`: the transform, on `ℝ` or on the upper
  half-plane, is zero exactly when `q = 0` almost everywhere on `[0, ∞)`.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open Complex MeasureTheory Set Filter
open UpperHalfPlane (upperHalfPlaneSet)
open scoped Real

namespace TauCeti

variable {p q : ℝ → ℂ}

/-- **Recovery of the transmission coefficient.** For a potential square-integrable on `[0, ∞)` and
`Im z > 0`, `a(∞, z) = exp (-(2πi)⁻¹ ∫ log (1 - |q^*(x)|²) / (x - z) dx)`, where `q^*` is the
boundary function of the non-linear Fourier transform. -/
theorem diracScatteringALimit_eq_exp_integral_log_one_sub
    (hq : MemLp q 2 (volume.restrict (Ici 0))) {z : ℂ} (hz : 0 < z.im) :
    diracScatteringALimit q z =
      exp (-(2 * π * I)⁻¹ *
        ∫ x : ℝ, (Real.log (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2) : ℂ) / (x - z)) := by
  rw [eqOn_diracScatteringALimit_upperHalfPlaneOuterNormalized hq hz,
    upperHalfPlaneOuterNormalized_def, upperHalfPlaneSchwarzIntegralFunNormalized_def,
    ← integral_const_mul, ← integral_const_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_eq hq] with x hx
  rw [neg_eq_iff_eq_neg.1 hx]
  push_cast
  field_simp

/-- **`|q^*|` determines `a(∞, ·)`.** Potentials square-integrable on `[0, ∞)` whose non-linear
Fourier transforms have almost everywhere the same modulus on `ℝ` have the same infinite-time
transmission coefficient on the upper half-plane. -/
theorem eqOn_diracScatteringALimit_of_ae_norm_eq (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (hp : MemLp p 2 (volume.restrict (Ici 0)))
    (h : ∀ᵐ x, ‖diracNonlinearFourierBoundary q x‖ = ‖diracNonlinearFourierBoundary p x‖) :
    EqOn (diracScatteringALimit q) (diracScatteringALimit p) upperHalfPlaneSet := by
  intro z hz
  rw [diracScatteringALimit_eq_exp_integral_log_one_sub hq hz,
    diracScatteringALimit_eq_exp_integral_log_one_sub hp hz]
  congr 2
  exact integral_congr_ae (h.mono fun x hx ↦ by simp only [hx])

/-- For potentials square-integrable on `[0, ∞)`, the boundary functions `q^*` and `p^*` of the
non-linear Fourier transforms agree almost everywhere on `ℝ` exactly when the transforms agree on
the upper half-plane. -/
theorem diracNonlinearFourierBoundary_ae_eq_iff_eqOn (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (hp : MemLp p 2 (volume.restrict (Ici 0))) :
    diracNonlinearFourierBoundary q =ᵐ[volume] diracNonlinearFourierBoundary p ↔
      EqOn (diracScatteringRhoLimit q) (diracScatteringRhoLimit p) upperHalfPlaneSet := by
  refine ⟨fun h z hz ↦ ?_, fun h ↦ .of_eq (diracNonlinearFourierBoundary_eq_of_eqOn h)⟩
  rw [diracScatteringRhoLimit_eq_upperHalfPlanePoissonIntegralFun hq hz,
    diracScatteringRhoLimit_eq_upperHalfPlanePoissonIntegralFun hp hz,
    upperHalfPlanePoissonIntegralFun_congr_ae h]

/-- **`q^*` determines `b(∞, ·)`.** Potentials square-integrable on `[0, ∞)` whose non-linear
Fourier transforms agree almost everywhere on `ℝ` have the same infinite-time reflection numerator
on the upper half-plane. -/
theorem eqOn_diracScatteringBLimit_of_ae_eq (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (hp : MemLp p 2 (volume.restrict (Ici 0)))
    (h : diracNonlinearFourierBoundary q =ᵐ[volume] diracNonlinearFourierBoundary p) :
    EqOn (diracScatteringBLimit q) (diracScatteringBLimit p) upperHalfPlaneSet := by
  intro z hz
  rw [diracScatteringBLimit_def, diracScatteringBLimit_def,
    (diracNonlinearFourierBoundary_ae_eq_iff_eqOn hq hp).1 h hz,
    eqOn_diracScatteringALimit_of_ae_norm_eq hq hp (h.mono fun x hx ↦ by rw [hx]) hz]

/-- **The non-linear Fourier transform vanishes only for the zero potential.** For `q`
square-integrable on `[0, ∞)`, the boundary function `q^*` is zero almost everywhere on `ℝ` exactly
when `q` is zero almost everywhere on `[0, ∞)`. -/
theorem diracNonlinearFourierBoundary_ae_eq_zero_iff (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    diracNonlinearFourierBoundary q =ᵐ[volume] 0 ↔ q =ᵐ[volume.restrict (Ici 0)] 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ .of_forall fun x ↦ ?_⟩
  · have hint := integral_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq hq
    rw [integral_eq_zero_of_ae (h.mono fun x hx ↦ by simp [hx]), eq_comm,
      mul_eq_zero_iff_left Real.pi_ne_zero, ← integral_Ici_eq_integral_Ioi,
      integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (hq.integrable_norm_pow two_ne_zero)] at hint
    exact hint.mono fun x hx ↦ by simpa using hx
  · rw [diracNonlinearFourierBoundary_congr_ae h, diracNonlinearFourierBoundary_zero_potential,
      Pi.zero_apply]

/-- For `q` square-integrable on `[0, ∞)`, the non-linear Fourier transform `q^` is zero on the
upper half-plane exactly when `q` is zero almost everywhere on `[0, ∞)`. -/
theorem eqOn_diracScatteringRhoLimit_zero_iff (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    EqOn (diracScatteringRhoLimit q) 0 upperHalfPlaneSet ↔ q =ᵐ[volume.restrict (Ici 0)] 0 := by
  rw [← diracNonlinearFourierBoundary_ae_eq_zero_iff hq]
  have h := diracNonlinearFourierBoundary_ae_eq_iff_eqOn hq (p := 0) MemLp.zero
  rwa [funext diracNonlinearFourierBoundary_zero_potential,
    funext diracScatteringRhoLimit_zero_potential, Iff.comm] at h

end TauCeti
