/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralIntegral

/-!
# The coordinate integral of a projection-valued measure on the line

Let `P` be a projection-valued measure on `ℝ` acting on a complex Hilbert space `H`. Its
**coordinate integral** `A = ∫ s dP(s)` is the self-adjoint operator
`P.spectralIntegral (fun s ↦ (s : ℂ)) _`, with domain the vectors `x` for which
`∫ s² d⟪x, P(s) x⟫` is finite. This file identifies the resolvent of `A` in terms of `P`: for
nonreal `z`, the bounded integral of `s ↦ (z - s)⁻¹` against `P` is the resolvent `(z - A)⁻¹`. It
maps `H` into the domain of `A`, with an explicit bound on the second moment.

The proofs use that the spectral measure of `A` is `P`
(`TauCeti.ProjValMeasure.spectralPVM_spectralIntegral_ofReal`), so that the statements follow from
those for the resolvent of a self-adjoint operator.

## Main declarations

* `TauCeti.ProjValMeasure.isResolventAt_integral_resolventSymbol`: the integral of `s ↦ (z - s)⁻¹`
  inverts `z - A`.
* `TauCeti.ProjValMeasure.integral_sq_diag_integral_resolventSymbol_le`: the bound
  `∫ s² dμ ≤ (1 + ‖z‖ / |Im z|)² ‖x‖²` for the diagonal measure `μ` at `∫ (z - s)⁻¹ dP(s) x`.
* `TauCeti.ProjValMeasure.inner_resolvent_spectralIntegral_ofReal`: the resolvent formula, at every
  point of the resolvent set.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS (2009), Theorem 3.2 and Theorem 3.7.
-/

public section

noncomputable section

open Complex MeasureTheory
open scoped InnerProductSpace

namespace TauCeti.ProjValMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (P : ProjValMeasure ℝ H)

/-- **The resolvent of the coordinate integral.** For nonreal `z`, the resolvent of `∫ s dP(s)` at
`z` is the bounded integral of `s ↦ (z - s)⁻¹` against `P`. -/
theorem resolvent_spectralIntegral_ofReal {z : ℂ} (hz : z.im ≠ 0) :
    (P.spectralIntegral (fun s : ℝ ↦ (s : ℂ)) continuous_ofReal.measurable).resolvent z =
      P.integral (BoundedBorelFunction.resolventSymbol z hz) := by
  have hA := P.isSelfAdjoint_spectralIntegral_ofReal (f := fun s : ℝ ↦ s) measurable_id
  rw [← hA.integral_spectralPVM_resolventSymbol hz, spectralPVM_spectralIntegral_ofReal]

/-- For nonreal `z`, the bounded integral of `s ↦ (z - s)⁻¹` against `P` takes its values in the
domain of `A = ∫ s dP(s)` and is a two-sided inverse of `z - A`. -/
theorem isResolventAt_integral_resolventSymbol {z : ℂ} (hz : z.im ≠ 0) :
    (P.spectralIntegral (fun s : ℝ ↦ (s : ℂ)) continuous_ofReal.measurable).IsResolventAt z
      (P.integral (BoundedBorelFunction.resolventSymbol z hz)) := by
  rw [← P.resolvent_spectralIntegral_ofReal hz]
  exact LinearPMap.isResolventAt_resolvent
    ((P.isSelfAdjoint_spectralIntegral_ofReal (f := fun s : ℝ ↦ s)
      measurable_id).mem_continuousResolventSet_of_im_ne_zero hz)

/-- **The resolvent formula for the coordinate integral**: for `z` in the resolvent set of
`∫ s dP(s)`, `⟪x, (z - ∫ s dP(s))⁻¹ x⟫ = ∫ (z - s)⁻¹ dμ(s)` for the diagonal measure `μ` of `P` at
`x`. Every nonreal `z` is in the resolvent set, by
`IsSelfAdjoint.mem_continuousResolventSet_of_im_ne_zero`. -/
theorem inner_resolvent_spectralIntegral_ofReal {z : ℂ}
    (hz : z ∈ (P.spectralIntegral (fun s : ℝ ↦ (s : ℂ))
      continuous_ofReal.measurable).continuousResolventSet) (x : H) :
    ⟪x, (P.spectralIntegral (fun s : ℝ ↦ (s : ℂ)) continuous_ofReal.measurable).resolvent z x⟫_ℂ =
      ∫ s : ℝ, (z - s)⁻¹ ∂P.diag x := by
  have hA := P.isSelfAdjoint_spectralIntegral_ofReal (f := fun s : ℝ ↦ s) measurable_id
  rw [hA.inner_resolvent_apply_eq_integral hz, spectralPVM_spectralIntegral_ofReal]

/-- For nonreal `z`, the diagonal measure of `P` at `∫ (z - s)⁻¹ dP(s) x` has second moment at most
`(1 + ‖z‖ / |Im z|)² ‖x‖²`. That this second moment is finite is the first field of
`isResolventAt_integral_resolventSymbol`. -/
theorem integral_sq_diag_integral_resolventSymbol_le {z : ℂ} (hz : z.im ≠ 0) (x : H) :
    ∫ s : ℝ, s ^ 2 ∂P.diag (P.integral (BoundedBorelFunction.resolventSymbol z hz) x) ≤
      (1 + ‖z‖ / |z.im|) ^ 2 * ‖x‖ ^ 2 := by
  have h := P.isResolventAt_integral_resolventSymbol hz
  have hR : ‖P.integral (BoundedBorelFunction.resolventSymbol z hz)‖ ≤ |z.im|⁻¹ := by
    rw [← P.resolvent_spectralIntegral_ofReal hz]
    exact (P.isSelfAdjoint_spectralIntegral_ofReal (f := fun s : ℝ ↦ s)
      measurable_id).isFormalAdjoint.norm_resolvent_le hz
  have hsq := P.norm_sq_spectralIntegral_apply continuous_ofReal.measurable ⟨_, h.mem_domain x⟩
  simp only [norm_real, Real.norm_eq_abs, sq_abs] at hsq
  rw [← hsq, h.apply_eq_smul_sub, ← mul_pow]
  gcongr
  calc ‖z • P.integral (BoundedBorelFunction.resolventSymbol z hz) x - x‖
      ≤ ‖z‖ * (|z.im|⁻¹ * ‖x‖) + ‖x‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul]
        gcongr
        exact ContinuousLinearMap.le_of_opNorm_le _ hR x
    _ = (1 + ‖z‖ / |z.im|) * ‖x‖ := by ring

end TauCeti.ProjValMeasure
