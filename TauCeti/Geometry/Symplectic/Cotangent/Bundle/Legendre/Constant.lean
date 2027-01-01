/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Hamilton
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Legendre.Metric
import TauCeti.Geometry.Manifold.Flow.Diffeomorph

/-!
# The kinetic Hamiltonian of a metric with constant coefficients

Let `g` be a nondegenerate metric of any signature on a finite-dimensional real normed space `E`
whose value at every point is one bilinear form `B`, for instance the Minkowski metric. In the
global coordinates `(q, p)` of `T*E` its kinetic Hamiltonian `½ g⁻¹(p, p)` does not depend on `q`,
so Hamilton's equations read `q̇ = p^♯`, `ṗ = 0`: the momentum is constant and the position moves
on the straight line with velocity `p^♯`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`, for a metric `g` with
`g x v w = B v w` for all `x`:

* `hamiltonianVectorField_kineticHamiltonian_of_forall_apply_eq`: the Hamiltonian vector field of
  the kinetic Hamiltonian is `(p^♯, 0)`.
* `isMIntegralCurve_kineticHamiltonian_iff_of_forall_apply_eq`: its integral curves are
  `t ↦ (q + t p^♯, p)`.

## References

* R. Abraham, J. E. Marsden, *Foundations of Mechanics*, 2nd ed., Benjamin/Cummings, 1978,
  Section 3.7.
-/

public section

open Bundle TauCeti.CotangentBundle
open scoped Manifold ContDiff

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ∞ω}
  {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E) k} {B : E →L[ℝ] E →L[ℝ] ℝ}

/-- The sharp map of a metric with constant coefficients `B` is the inverse of `B`. -/
private theorem sharp_eq_inverse_of_forall_apply_eq (hg : ∀ x v w : E, g x v w = B v w) (x : E)
    (φ : E →L[ℝ] ℝ) : g.sharp x (φ : E →ₗ[ℝ] ℝ) = B.inverse φ := by
  have h : g x = B := ContinuousLinearMap.ext₂ (hg x)
  exact (g.inverse_apply x φ).symm.trans (congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ ↦ A.inverse φ) h)

/-- **Hamilton's equations for a metric with constant coefficients**: the Hamiltonian vector field
of the kinetic Hamiltonian `½ g⁻¹(p, p)` is `(p^♯, 0)` in the coordinates `(q, p)` of `T*E`. -/
theorem hamiltonianVectorField_kineticHamiltonian_of_forall_apply_eq
    (hg : ∀ x v w : E, g x v w = B v w) (z : CotangentBundle 𝓘(ℝ, E) E) :
    (symplecticForm 𝓘(ℝ, E) E).hamiltonianVectorField g.kineticHamiltonian z =
      ((g.sharp z.proj z.snd, 0) : E × (E →L[ℝ] ℝ)) := by
  let S : (E →L[ℝ] ℝ) →L[ℝ] E := B.inverse
  have hsymm (φ ψ : E →L[ℝ] ℝ) : ψ (S φ) = φ (S ψ) := by
    have h := g.isStrong.apply_inverse_apply_comm (0 : E) ψ φ
    rwa [inverse_apply, inverse_apply, sharp_eq_inverse_of_forall_apply_eq hg,
      sharp_eq_inverse_of_forall_apply_eq hg] at h
  -- In coordinates the kinetic Hamiltonian is `(q, p) ↦ ½ p (S p)`.
  have hH : g.kineticHamiltonian =
      (fun y : E × StrongDual ℝ E ↦ 2⁻¹ * y.2 (S y.2)) ∘ modelSpaceDiffeomorph E := by
    funext p
    rw [kineticHamiltonian_eq_apply_sharp, Function.comp_apply, modelSpaceDiffeomorph_apply]
    exact congrArg (fun v : E ↦ 2⁻¹ * (p.snd : E →L[ℝ] ℝ) v)
      (sharp_eq_inverse_of_forall_apply_eq hg p.proj p.snd)
  have hd (y : E × StrongDual ℝ E) :
      HasFDerivAt (fun y : E × StrongDual ℝ E ↦ 2⁻¹ * y.2 (S y.2))
        ((0 : StrongDual ℝ E).comp (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) +
          (ContinuousLinearMap.apply ℝ ℝ (S y.2)).comp
            (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))) y := by
    have h2 : HasFDerivAt (fun y : E × StrongDual ℝ E ↦ y.2)
      (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)) y := hasFDerivAt_snd
    refine ((h2.clm_apply (S.hasFDerivAt.comp y h2)).const_mul 2⁻¹).congr_fderiv ?_
    ext v
    · simp
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, add_apply,
        smul_apply, smul_eq_mul, ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.apply_apply, zero_apply, zero_add, hsymm v y.2]
      ring
  rw [hH, symplecticForm_hamiltonianVectorField_comp_modelSpaceDiffeomorph_of_hasFDerivAt (hd _),
    neg_zero]
  exact congrArg (fun v : E ↦ ((v, 0) : E × (E →L[ℝ] ℝ)))
    (sharp_eq_inverse_of_forall_apply_eq hg z.proj z.snd).symm

/-- **The Hamiltonian flow of a metric with constant coefficients is by straight lines.** A curve in
`T*E` is an integral curve of the Hamiltonian vector field of `½ g⁻¹(p, p)` exactly when its
momentum is constant and its position moves on the line with velocity the sharp of the momentum. -/
theorem isMIntegralCurve_kineticHamiltonian_iff_of_forall_apply_eq
    (hg : ∀ x v w : E, g x v w = B v w) {δ : ℝ → CotangentBundle 𝓘(ℝ, E) E} :
    IsMIntegralCurve δ ((symplecticForm 𝓘(ℝ, E) E).hamiltonianVectorField g.kineticHamiltonian) ↔
      ∀ t, δ t = TotalSpace.mk' (E →L[ℝ] ℝ)
        ((δ 0).proj + t • (g.sharp (δ 0).proj (δ 0).snd : E)) (δ 0).snd := by
  let S : (E →L[ℝ] ℝ) →L[ℝ] E := B.inverse
  let q : ℝ → E := fun t ↦ (δ t).proj
  let p : ℝ → (E →L[ℝ] ℝ) := fun t ↦ (δ t).snd
  have hS (t : ℝ) : (g.sharp (δ t).proj (δ t).snd : E) = S (p t) :=
    sharp_eq_inverse_of_forall_apply_eq hg (δ t).proj (δ t).snd
  -- In the global coordinates the integral-curve equation is `q' = S p`, `p' = 0`.
  have hode : IsMIntegralCurve δ
      ((symplecticForm 𝓘(ℝ, E) E).hamiltonianVectorField g.kineticHamiltonian) ↔
      ∀ t, HasDerivAt (fun t ↦ (q t, p t)) (S (p t), (0 : E →L[ℝ] ℝ)) t := by
    rw [isMIntegralCurve_iff_isMIntegralCurveOn,
      ← (modelSpaceDiffeomorph E).isMIntegralCurveOn_comp_iff (by simp)
        (Y := fun y ↦ ((S y.2, 0) : E × (E →L[ℝ] ℝ))) fun z ↦ ?_,
      ← isMIntegralCurve_iff_isMIntegralCurveOn]
    · exact forall_congr' fun t ↦ hasMFDerivAt_iff_hasFDerivAt
    · rw [mfderiv_modelSpaceDiffeomorph_apply,
        hamiltonianVectorField_kineticHamiltonian_of_forall_apply_eq hg]
      exact congrArg (fun v : E ↦ ((v, 0) : E × (E →L[ℝ] ℝ)))
        (sharp_eq_inverse_of_forall_apply_eq hg z.proj z.snd)
  have hline : (∀ t, δ t = TotalSpace.mk' (E →L[ℝ] ℝ)
      ((δ 0).proj + t • (g.sharp (δ 0).proj (δ 0).snd : E)) (δ 0).snd) ↔
      ∀ t, q t = q 0 + t • S (p 0) ∧ p t = p 0 := by
    refine forall_congr' fun t ↦ ?_
    rw [hS, ← (modelSpaceDiffeomorph E).injective.eq_iff]
    exact Prod.ext_iff
  rw [hode, hline]
  refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
  · have hp (t : ℝ) : p t = p 0 :=
      is_const_of_deriv_eq_zero (fun t ↦ (h t).snd.differentiableAt) (fun t ↦ (h t).snd.deriv) t 0
    have hq (t : ℝ) : HasDerivAt (fun t ↦ q t - t • S (p 0)) 0 t := by
      have h1 := (h t).fst.sub ((hasDerivAt_id t).smul_const (S (p 0)))
      rwa [hp t, one_smul, sub_self] at h1
    have h0 := is_const_of_deriv_eq_zero (fun t ↦ (hq t).differentiableAt) (fun t ↦ (hq t).deriv) t 0
    rw [zero_smul, sub_zero, sub_eq_iff_eq_add] at h0
    exact ⟨h0, hp t⟩
  · have hqp : (fun t ↦ (q t, p t)) = fun t ↦ (q 0 + t • S (p 0), p 0) :=
      funext fun t ↦ Prod.ext (h t).1 (h t).2
    rw [hqp, (h t).2]
    have h1 := ((hasDerivAt_id t).smul_const (S (p 0))).const_add (q 0)
    rw [one_smul] at h1
    exact h1.prodMk (hasDerivAt_const t (p 0))

end TauCeti.Manifold.ContMDiffNondegenerateMetric
