/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Residual
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.SMulRight

/-!
# The Cauchy jet of the compressible Euler equations

The Euler system in material form is solved for the time derivative. So a state `U` and a spatial
derivative `A'` determine the derivative of a field with value `U` and spatial derivative `A'` which
solves the equations at the point: the linear map on spacetime which agrees with `A'` on spatial
vectors and has zero residual. It is the *Cauchy jet* of `A'` at `U`, and it is linear in `A'`.

## Main declarations

* `TauCeti.CompressibleEuler.EquationOfState.cauchyJet`: the Cauchy jet.
* `TauCeti.CompressibleEuler.EquationOfState.eq_cauchyJet_iff`: its characterisation.
* `TauCeti.CompressibleEuler.EquationOfState.IsSolution.fderivWithin_eq_cauchyJet`: the derivative
  of a classical solution is the Cauchy jet of its spatial derivative.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9, 2014, arXiv:1212.2867: the Euler equations in material form.
-/

public section

namespace TauCeti.CompressibleEuler.EquationOfState

variable {n : ℕ} (e : EquationOfState)

/-- The Cauchy jet at the state `U` of a spatial derivative `A'`, as a linear function of `A'`: the
derivative of a field with value `U` and spatial derivative `A'` which solves the Euler equations at
the point. Its time derivative is the one computed from the equations. -/
noncomputable def cauchyJet (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ :=
  (LinearMap.id - (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).smulRightₗ ∘ₗ
    e.residual U) ∘ₗ (ContinuousLinearMap.precomp (ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))).toLinearMap

/-- The Cauchy jet maps `(a, w)` to `A' w - a R`, with `R` the residual of the time-independent
extension of `A'`. -/
theorem cauchyJet_apply (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (A' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.cauchyJet U A' q = A' q.2 - q.1 •
      e.residual U (A'.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))) := (rfl)

/-- On spatial vectors the Cauchy jet is the given derivative. -/
@[simp]
theorem cauchyJet_zero_mk (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (A' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : e.cauchyJet U A' (0, w) = A' w := by
  rw [cauchyJet_apply, zero_smul, sub_zero]

/-- The Cauchy jet solves the Euler equations. -/
@[simp]
theorem residual_cauchyJet (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (A' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.residual U (e.cauchyJet U A') = 0 := by
  have h : e.cauchyJet U A' = A'.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))) -
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).smulRight
        (e.residual U (A'.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))))) :=
    ContinuousLinearMap.ext (e.cauchyJet_apply U A')
  rw [h, map_sub, residual_fst_smulRight, sub_self]

/-- **The Cauchy jet is the unique solution of the equations** among the derivatives with the given
values on spatial vectors. -/
theorem eq_cauchyJet_iff {U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {A' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ} :
    A = e.cauchyJet U A' ↔ e.residual U A = 0 ∧ ∀ w, A (0, w) = A' w := by
  constructor
  · rintro rfl
    exact ⟨e.residual_cauchyJet U A', e.cauchyJet_zero_mk U A'⟩
  · rintro ⟨hA, h⟩
    -- The difference vanishes on spatial vectors, so it is `dt ⊗ Y`, and `Y` is its residual.
    obtain ⟨Y, hY⟩ := ContinuousLinearMap.exists_eq_smulRight
      (ζ := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n)))
      (A := A - e.cauchyJet U A') (by
        rintro ⟨a, w⟩ rfl
        rw [sub_apply, h, cauchyJet_zero_mk, sub_self])
    have hY₀ := congrArg (e.residual U) hY
    rw [map_sub, hA, residual_cauchyJet, sub_zero, residual_fst_smulRight] at hY₀
    rw [← sub_eq_zero, hY, ← hY₀, ContinuousLinearMap.smulRight_zero]

variable {e}

/-- The derivative of a classical solution is the Cauchy jet of its spatial derivative. -/
theorem IsSolution.fderivWithin_eq_cauchyJet {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ} (h : e.IsSolution D U)
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : q ∈ D) :
    fderivWithin ℝ U D q = e.cauchyJet (U q) ((fderivWithin ℝ U D q).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) :=
  (eq_cauchyJet_iff e).2 ⟨h.residual_eq_zero hq, fun w ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]⟩

end TauCeti.CompressibleEuler.EquationOfState
