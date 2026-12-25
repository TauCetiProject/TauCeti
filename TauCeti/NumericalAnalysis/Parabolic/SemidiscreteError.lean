/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Semidiscrete
public import TauCeti.NumericalAnalysis.Parabolic.Projection
import TauCeti.Analysis.ODE.Gronwall.InnerDeriv

/-!
# Error of the spatially semidiscrete Galerkin method

Let `u` be a strong solution of the abstract parabolic problem
`⟪ι u', ι v⟫ + a(u, v) = ⟪f, ι v⟫` on nonnegative time (`TauCeti.PDE.IsStrongSolution`), and `uh`
the semidiscrete solution in a finite-dimensional trial space `S`
(`TauCeti.PDE.IsSemidiscreteSolution`). With `Ru t` and `Rdu t` the Ritz projections of `u t` and
`u'(t)` onto `S`, the error is bounded by the initial error against the Ritz projection, the Ritz
defect at time `t` and the integrated Ritz defect of `u'`:

`‖ι (uh t - u t)‖ ≤ ‖ι (uh 0 - Ru 0)‖ + ‖ι (Ru t - u t)‖ + ∫₀ᵗ ‖ι (Rdu - u')‖`

(`TauCeti.semidiscrete_error_le`). If moreover `λ ‖ι χ‖² ≤ a(χ, χ)` on `S`, the initial term
carries the factor `e^{-λt}` and the integrand `e^{-λ(t - s)}`
(`TauCeti.semidiscrete_error_le_exp`). The form `a` is not assumed symmetric. These bounds
reduce the error of the evolution problem to approximation properties of the Ritz projection.

## Main results

* `TauCeti.PDE.IsStrongSolution.isSemidiscreteSolution_of_isRitzProjection`: the Ritz projection of
  a strong solution solves the semidiscrete problem with forcing `f + ι (Rdu - u')`.
* `TauCeti.eNorm_sub_le_lintegral_of_isRitzProjection`: the increment of the Ritz defect
  `ι (Ru - u)` over `[a, b]` is bounded by `∫ₐᵇ ‖ι (Rdu - u')‖`; the fully discrete error bounds
  use it for each time step.
* `TauCeti.semidiscrete_error_le_exp`, `TauCeti.semidiscrete_error_le`: the error bounds.

## Proof route

The error is split as `uh - u = θ + (Ru - u)` with `θ = uh - Ru`. The Ritz projection is a
continuous linear map (`TauCeti.exists_continuousLinearMap_isRitzProjection`), so `Ru` is
differentiable with derivative `Rdu` (`TauCeti.hasDerivWithinAt_of_isRitzProjection`), and
Galerkin orthogonality `a(Ru - u, χ) = 0` makes `θ` a semidiscrete solution with forcing
`-ι (Rdu - u')`. The stability bound of the semidiscrete problem,
`TauCeti.PDE.IsSemidiscreteSolution.enorm_le_exp_mul_add_lintegral`, bounds `θ`.

All bounds are in `ℝ≥0∞`, with lower Lebesgue integrals, so they need no integrability or
measurability of the Ritz defect.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006:
  the proof of Theorem 1.2, (1.23)–(1.29), pp. 8–9, and (1.30)–(1.31), pp. 9–10, for the decay.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace PDE

variable {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {S : Submodule ℝ V} {f : ℝ → H}

/-- The Ritz projections `Ru` of a strong solution `u` solve the semidiscrete problem with forcing
`f + ι (Rdu - u')`, where `Rdu t` is the Ritz projection of `u'(t)`. -/
theorem IsStrongSolution.isSemidiscreteSolution_of_isRitzProjection [FiniteDimensional ℝ S]
    {u Ru Rdu : ℝ → V} (hu : IsStrongSolution ι A f (Ici 0) u)
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, A r χ = 0) → r = 0)
    (hR : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (u t) (Ru t))
    (hRd : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (derivWithin u (Ici 0) t) (Rdu t)) :
    IsSemidiscreteSolution ι A S (fun t ↦ f t + ι (Rdu t - derivWithin u (Ici 0) t)) Ru := by
  have hd (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt Ru (Rdu t) (Ici 0) t :=
    hasDerivWithinAt_of_isRitzProjection hnd hR (hu.differentiableOn t ht).hasDerivWithinAt
      (hRd t ht) ht
  refine ⟨fun t ht ↦ (hR t ht).mem, fun t ht ↦ (hd t ht).differentiableWithinAt, ?_⟩
  intro t ht v hv
  rw [(hd t ht).derivWithin (uniqueDiffOn_Ici 0 t ht), (hR t ht).apply_eq v hv, map_sub,
    inner_add_left, inner_sub_left, ← hu.equation t ht v]
  ring
end PDE

open PDE

variable {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {S : Submodule ℝ V} {f : ℝ → H}
  {u uh Ru Rdu : ℝ → V}

/-- The increment over `[a, b]` of the Ritz defect `ι (Ru - u)` of a curve `u` with derivative
`u'` is bounded by the integrated Ritz defect `∫ₐᵇ ‖ι (Rdu - u')‖` of `u'`, where `Ru t` and
`Rdu t` are Ritz projections of `u t` and `u' t` onto a finite-dimensional trial space on which
the form is nondegenerate. -/
theorem eNorm_sub_le_lintegral_of_isRitzProjection [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, A r χ = 0) → r = 0) {u' : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hR : ∀ t ∈ Icc a b, IsRitzProjection A S (u t) (Ru t))
    (hRd : ∀ t ∈ Icc a b, IsRitzProjection A S (u' t) (Rdu t)) :
    ‖ι (Ru b - u b) - ι (Ru a - u a)‖ₑ ≤ ∫⁻ t in Icc a b, ‖ι (Rdu t - u' t)‖ₑ := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s ↦ ι (Ru s - u s)) (ι (Rdu t - u' t)) (Icc a b) t :=
    ι.hasFDerivAt.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_of_isRitzProjection hnd hR (hu t ht) (hRd t ht) ht).sub (hu t ht))
  exact enorm_sub_le_lintegral_of_hasDerivWithinAt hab (fun t ht ↦ (hd t ht).continuousWithinAt)
    fun t ht ↦ (hd t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem ⟨ht.1.le, ht.2⟩)

/-- **Semidiscrete error bound with decay.** Let `a` be nondegenerate on the finite-dimensional
trial space `S`, with `λ ‖ι χ‖² ≤ a(χ, χ)` there. For a strong solution `u`, a semidiscrete solution
`uh`, and Ritz projections `Ru t` of `u t` and `Rdu t` of `u'(t)`, the error
`‖ι (uh t - u t)‖` is at most
`e^{-λt} ‖ι (uh 0 - Ru 0)‖ + ‖ι (Ru t - u t)‖ + ∫₀ᵗ e^{-λ(t - s)} ‖ι (Rdu - u')‖`. -/
theorem semidiscrete_error_le_exp [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, A r χ = 0) → r = 0) {lam : ℝ}
    (hlam : ∀ χ ∈ S, lam * ‖ι χ‖ ^ 2 ≤ A χ χ) (hu : IsStrongSolution ι A f (Ici 0) u)
    (huh : IsSemidiscreteSolution ι A S f uh)
    (hR : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (u t) (Ru t))
    (hRd : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (derivWithin u (Ici 0) t) (Rdu t)) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖ι (uh t - u t)‖ₑ ≤ ENNReal.ofReal (Real.exp (-lam * t)) * ‖ι (uh 0 - Ru 0)‖ₑ +
      ‖ι (Ru t - u t)‖ₑ + ∫⁻ s in Icc 0 t,
        ENNReal.ofReal (Real.exp (-lam * (t - s))) * ‖ι (Rdu s - derivWithin u (Ici 0) s)‖ₑ := by
  -- `θ = uh - Ru` solves the semidiscrete problem with forcing `-ι (Rdu - u')`.
  have hθ := huh.sub (hu.isSemidiscreteSolution_of_isRitzProjection hnd hR hRd)
  have h := hθ.enorm_le_exp_mul_add_lintegral hlam ht
  simp only [Pi.sub_apply, sub_add_cancel_left, eNorm_neg] at h
  calc ‖ι (uh t - u t)‖ₑ = ‖ι (uh t - Ru t) + ι (Ru t - u t)‖ₑ := by
        rw [← map_add, sub_add_sub_cancel]
    _ ≤ ‖ι (uh t - Ru t)‖ₑ + ‖ι (Ru t - u t)‖ₑ := eNorm_add_le _ _
    _ ≤ _ := by
        rw [add_right_comm]
        gcongr

/-- **Semidiscrete error bound.** Let `a` be nondegenerate and nonnegative on the
finite-dimensional trial space `S`. For a strong solution `u`, a semidiscrete solution `uh`, and
Ritz projections `Ru t` of `u t` and `Rdu t` of `u'(t)`,
`‖ι (uh t - u t)‖ ≤ ‖ι (uh 0 - Ru 0)‖ + ‖ι (Ru t - u t)‖ + ∫₀ᵗ ‖ι (Rdu - u')‖`. Both hypotheses on
`a` hold when `a(χ, χ) > 0` for `χ ∈ S \ {0}`. -/
theorem semidiscrete_error_le [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, A r χ = 0) → r = 0) (hnn : ∀ χ ∈ S, 0 ≤ A χ χ)
    (hu : IsStrongSolution ι A f (Ici 0) u) (huh : IsSemidiscreteSolution ι A S f uh)
    (hR : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (u t) (Ru t))
    (hRd : ∀ t ∈ Ici (0 : ℝ), IsRitzProjection A S (derivWithin u (Ici 0) t) (Rdu t)) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖ι (uh t - u t)‖ₑ ≤ ‖ι (uh 0 - Ru 0)‖ₑ + ‖ι (Ru t - u t)‖ₑ +
      ∫⁻ s in Icc 0 t, ‖ι (Rdu s - derivWithin u (Ici 0) s)‖ₑ := by
  simpa using semidiscrete_error_le_exp (lam := 0) hnd (by simpa using hnn) hu huh hR hRd ht

end TauCeti
