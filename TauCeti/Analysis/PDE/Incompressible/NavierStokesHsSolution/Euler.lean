/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.NavierStokesHsSolution.Existence
import TauCeti.Analysis.Calculus.Deriv.OfComp

/-!
# Time regularity of inviscid solutions in `Hˢ`

For `s > d / 2 + 1`, Kato's local existence theorem
(`TauCeti.exists_isNavierStokesHsSolution`) gives a velocity in
`C([0,T]; Hˢ) ∩ C¹([0,T]; H^{s-2})`, uniformly in the choice of viscosity `ν ≥ 0`.
When `ν = 0` the time derivative belongs to `C([0,T]; H^{s-1})`. This makes the solution
an Euler solution in the sense required for the flow and vorticity transport theorems.

The momentum equation gives an `H^{s-1}` representative of the derivative at each time
but only asserts continuity in `H^{s-2}`. On a nondegenerate interval, differentiating
`ℙu = u` there identifies this representative with `-ℙ((u · ∇)u)`. The bilinear map
`BesselPotentialSpace.convectiveCLM` gives continuity in the stronger space. Integration
then recovers the derivative there, with the original pressure.

## Main declarations

* `TauCeti.IsNavierStokesHsSolution.isEulerHsSolution` upgrades any inviscid solution.
* `TauCeti.exists_isEulerHsSolution` gives local existence with the same lifespan and
  norm bounds as in Kato's theorem for Navier–Stokes.

## References

* T. Kato, *Nonstationary flows of viscous and ideal fluids in ℝ³*, J. Funct. Anal.
  **9** (1972), 296–305.
-/

public section

open Module WithLp
open Set hiding inclusion inclusion_injective
open scoped BesselPotentialSpace Gradient

namespace TauCeti

open BesselPotentialSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s a b : ℝ}
  {hs : (finrank ℝ E : ℝ) / 2 + 1 < s} {u : ℝ → E → E} {p : ℝ → E → ℝ}

local notation "E_ℂ" => WithLp 2 (Complexification E)

/-- Differentiating the solenoidal constraint in `H^{s-2}` shows that the lift of the
inviscid time derivative to `H^{s-1}` is fixed by the Leray projection. -/
private theorem lerayProjectionCLM_eq_self_of_inviscid_deriv
    (hu : IsNavierStokesHsSolution hs 0 a b u p) (hab : a < b)
    {w : ℝ → H^{s}(E, E_ℂ)} {n : H^{s - 1}(E, E_ℂ)} {t : ℝ} (ht : t ∈ Icc a b)
    (hw : ∀ r ∈ Icc a b, ∀ x, toZeroAtInfty (by linarith) (w r) x =
      complexificationOfRealₗᵢ E (u r x))
    (hd : HasDerivWithinAt (fun r ↦ inclusion (r := s - 2) (by linarith) (w r))
      (inclusion (by linarith) n) (Icc a b) t) :
    lerayProjectionCLM (s - 1) n = n := by
  have hP (r : ℝ) (hr : r ∈ Icc a b) : lerayProjectionCLM s (w r) = w r :=
    lerayProjectionCLM_eq_self_of_trace_fderiv_eq_zero (by linarith) (hw r hr)
      (hu.trace_fderiv_eq_zero r hr)
  apply inclusion_injective (by linarith : s - 2 ≤ s - 1)
  rw [← lerayProjectionCLM_inclusion]
  refine (uniqueDiffOn_Icc hab t ht).eq_deriv _ ?_ hd
  have h := ((lerayProjectionCLM (E := E) (s - 2)).restrictScalars ℝ).hasFDerivAt
    |>.comp_hasDerivWithinAt t hd
  refine h.congr_of_mem (fun r hr ↦ ?_) ht
  simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    lerayProjectionCLM_inclusion, hP r hr]

/-- In the absence of viscosity the nonlinear term is continuous in `H^{s-1}`, including
at both endpoints. On a singleton no uniqueness of the derivative is needed. -/
private theorem continuousOn_inviscid_deriv
    (hu : IsNavierStokesHsSolution hs 0 a b u p)
    {w : ℝ → H^{s}(E, E_ℂ)} {n : ℝ → H^{s - 1}(E, E_ℂ)}
    (hw : ContinuousOn w (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun r ↦ inclusion (r := s - 2) (by linarith) (w r))
      (inclusion (by linarith) (n t)) (Icc a b) t)
    (hU : ∀ t ∈ Icc a b, ∀ x, toZeroAtInfty (by linarith) (w t) x =
      complexificationOfRealₗᵢ E (u t x))
    (hn : ∀ t ∈ Icc a b, ∀ x, toZeroAtInfty (by linarith) (n t) x =
      complexificationOfRealₗᵢ E (-(fderiv ℝ (u t) x (u t x) + ∇ (p t) x))) :
    ContinuousOn n (Icc a b) := by
  rcases lt_or_ge a b with hab | hab
  · have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
    have hs₁ : (finrank ℝ E : ℝ) < 2 * (s - 1) := by linarith
    let A := fun t ↦ convectiveCLM hs₁ (inclusion (by linarith) (w t))
      (inclusion (by linarith) (w t))
    have hA : ContinuousOn A (Icc a b) := by unfold A; fun_prop
    refine ((lerayProjectionCLM (s - 1)).continuous.comp_continuousOn hA).neg.congr ?_
    intro t ht
    have hAt (x : E) : toZeroAtInfty hs₁ (A t) x =
        complexificationOfRealₗᵢ E (fderiv ℝ (u t) x (u t x)) := by
      apply toZeroAtInfty_convectiveCLM hs₁ <;>
        intro y <;> rw [toZeroAtInfty_inclusion (hs := hs₀), hU t ht]
    have hgrad : lerayProjectionCLM (s - 1) (-n t - A t) = 0 := by
      refine lerayProjectionCLM_eq_zero_of_toZeroAtInfty_eq_gradient hs₁
        (fun x ↦ ?_) (hu.differentiable t ht)
      simp only [map_sub, map_neg, sub_apply, neg_apply, hn t ht, hAt, neg_neg,
        map_add, add_sub_cancel_left]
    rw [map_sub, map_neg, lerayProjectionCLM_eq_self_of_inviscid_deriv hu hab ht hU
      (hd t ht), sub_eq_zero] at hgrad
    exact neg_eq_iff_eq_neg.mp hgrad
  · exact (subsingleton_Icc_of_ge hab).continuousOn _

/-- **Inviscid time regularity.** Every `Hˢ` solution of Navier–Stokes at viscosity zero
is an `Hˢ` solution of Euler with the same velocity and pressure. In particular the velocity
is continuously differentiable in time with values in `H^{s-1}`. The converse is
`TauCeti.IsEulerHsSolution.isNavierStokesHsSolution`. -/
theorem IsNavierStokesHsSolution.isEulerHsSolution (hu : IsNavierStokesHsSolution hs 0 a b u p) :
    IsEulerHsSolution hs a b u p := by
  obtain ⟨w, w', n, hw, -, hd, hU, hn, heq⟩ := hu.exists_hasDerivWithinAt
  have hd' (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt
      (fun r ↦ inclusion (r := s - 2) (by linarith) (w r))
      (inclusion (by linarith) (n t)) (Icc a b) t :=
    (hd t ht).congr_deriv (by simp [heq t ht])
  have hc := continuousOn_inviscid_deriv hu hw hd' hU hn
  refine ⟨⟨w, n, hw, hc, ?_, hU, hn⟩, hu.trace_fderiv_eq_zero, hu.differentiable⟩
  let L := (inclusion (E := E) (G := E_ℂ) (p := 2) (by linarith : s - 2 ≤ s - 1)).restrictScalars ℝ
  intro t ht
  refine L.hasDerivWithinAt_of_comp_of_injective (inclusion_injective _) hc ?_ ht
  intro r hr
  simp only [L, ContinuousLinearMap.coe_restrictScalars']
  exact (hd' r hr).congr_of_mem (fun τ _ ↦ inclusion_inclusion _ _ _) hr

/-- **Local existence for Euler in `Hˢ`.** For `s > d / 2 + 1` there is a constant `C ≥ 0`
depending only on `s` and `E` such that real solenoidal data `w₀` give an Euler solution
on `[0,T]` whenever `2 C T ‖w₀‖ ≤ 1`. Its continuous lift to `Hˢ` satisfies the Riccati bound. -/
theorem exists_isEulerHsSolution (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) :
    ∃ C, 0 ≤ C ∧ ∀ {T : ℝ} {w₀ : H^{s}(E, E_ℂ)}, lerayProjectionCLM s w₀ = w₀ →
      complexConjCLM E s w₀ = w₀ → 2 * C * T * ‖w₀‖ ≤ 1 →
      ∃ (w : ℝ → H^{s}(E, E_ℂ)) (u : ℝ → E → E) (p : ℝ → E → ℝ),
        IsEulerHsSolution hs 0 T u p ∧ w 0 = w₀ ∧ ContinuousOn w (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, ∀ x, toZeroAtInfty (by linarith) (w t) x =
          complexificationOfRealₗᵢ E (u t x)) ∧
        ∀ t ∈ Icc 0 T, ‖w t‖ ≤ ‖w₀‖ / (1 - C * t * ‖w₀‖) ∧ ‖w t‖ ≤ 2 * ‖w₀‖ := by
  obtain ⟨C, hC, h⟩ := exists_isNavierStokesHsSolution hs
  refine ⟨C, hC, fun hP hc hT ↦ ?_⟩
  obtain ⟨w, U, q, hU, hw⟩ := h (ν := 0) le_rfl hP hc hT
  exact ⟨w, U, q, hU.isEulerHsSolution, hw⟩

end TauCeti
