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
`∫ s² d⟪x, P(s) x⟫` is finite. This file identifies the resolvent and the spectral measure of `A` in
terms of `P`:

* for nonreal `z`, the bounded integral of `s ↦ (z - s)⁻¹` against `P` is the resolvent
  `(z - A)⁻¹`. It maps `H` into the domain of `A`, with an explicit bound on the second moment;
* the spectral measure of `A` is `P`.

Since a self-adjoint operator is the coordinate integral of its spectral measure, taking spectral
measures is a bijection from the self-adjoint operators on `H` to the projection-valued measures on
`ℝ`, with inverse the coordinate integral. A statement about the spectral measure of an arbitrary
self-adjoint operator is therefore a statement about an arbitrary projection-valued measure on `ℝ`.

## Main declarations

* `TauCeti.ProjValMeasure.isResolventAt_integral_resolventSymbol`: the integral of `s ↦ (z - s)⁻¹`
  inverts `z - A`.
* `TauCeti.ProjValMeasure.integral_sq_diag_integral_resolventSymbol_le`: the bound
  `∫ s² dμ ≤ (1 + ‖z‖ / |Im z|)² ‖x‖²` for the diagonal measure `μ` at `∫ (z - s)⁻¹ dP(s) x`.
* `TauCeti.ProjValMeasure.inner_resolvent_spectralIntegral_ofReal`: the resolvent formula.
* `TauCeti.ProjValMeasure.spectralPVM_spectralIntegral_ofReal`: the spectral measure of the
  coordinate integral of `P` is `P`.
* `TauCeti.ProjValMeasure.selfAdjointEquiv`: the resulting bijection with self-adjoint operators.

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

/-- **The spectral measure of the coordinate integral** `∫ s dP(s)` is `P`. -/
@[simp]
theorem spectralPVM_spectralIntegral_ofReal
    (hA : IsSelfAdjoint (P.spectralIntegral (fun s : ℝ ↦ (s : ℂ)) continuous_ofReal.measurable)) :
    (P.spectralIntegral (fun s : ℝ ↦ (s : ℂ)) continuous_ofReal.measurable).spectralPVM hA = P :=
  (hA.eq_spectralPVM_of_spectralIntegral_ofReal_eq P rfl).symm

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

/-- **The resolvent formula for the coordinate integral**: for nonreal `z`,
`⟪x, (z - ∫ s dP(s))⁻¹ x⟫ = ∫ (z - s)⁻¹ dμ(s)` for the diagonal measure `μ` of `P` at `x`. -/
theorem inner_resolvent_spectralIntegral_ofReal {z : ℂ} (hz : z.im ≠ 0) (x : H) :
    ⟪x, (P.spectralIntegral (fun s : ℝ ↦ (s : ℂ)) continuous_ofReal.measurable).resolvent z x⟫_ℂ =
      ∫ s : ℝ, (z - s)⁻¹ ∂P.diag x := by
  simp only [P.resolvent_spectralIntegral_ofReal hz, ← P.integral_diag_eq_inner_integral,
    BoundedBorelFunction.resolventSymbol_apply]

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
      measurable_id).norm_resolvent_le hz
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

variable (H) in
/-- **Projection-valued measures on the line are self-adjoint operators.** The coordinate integral
`P ↦ ∫ s dP(s)` is a bijection from the projection-valued measures on `ℝ` acting on `H` to the
self-adjoint operators on `H`, with inverse the spectral measure. -/
def selfAdjointEquiv : ProjValMeasure ℝ H ≃ {A : H →ₗ.[ℂ] H // IsSelfAdjoint A} where
  toFun P := ⟨P.spectralIntegral (fun s : ℝ ↦ (s : ℂ)) continuous_ofReal.measurable,
    P.isSelfAdjoint_spectralIntegral_ofReal (f := fun s : ℝ ↦ s) measurable_id⟩
  invFun A := (A : H →ₗ.[ℂ] H).spectralPVM A.property
  left_inv P := P.spectralPVM_spectralIntegral_ofReal _
  right_inv A := Subtype.ext A.property.spectralIntegral_ofReal_spectralPVM

@[simp]
theorem coe_selfAdjointEquiv_apply :
    (selfAdjointEquiv H P : H →ₗ.[ℂ] H) =
      P.spectralIntegral (fun s : ℝ ↦ (s : ℂ)) continuous_ofReal.measurable :=
  (rfl)

@[simp]
theorem selfAdjointEquiv_symm_apply (A : {A : H →ₗ.[ℂ] H // IsSelfAdjoint A}) :
    (selfAdjointEquiv H).symm A = (A : H →ₗ.[ℂ] H).spectralPVM A.property :=
  (rfl)

end TauCeti.ProjValMeasure
