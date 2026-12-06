/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Propagator.Holomorphic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.ODE.Propagator.ParameterContinuity

/-!
# Analytic dependence of the propagator on several complex parameters

Let `V` be a finite-dimensional complex normed space, `U ⊆ V` open, and
`P : V → ℝ → E →L[ℂ] E` a family of coefficients satisfying the hypotheses of
`TauCeti.differentiableOn_propagator` with `V` in place of `ℂ`: integrable on `[a, b]`,
holomorphic in the parameter for almost every time, and dominated on compact sets of parameters by
an integrable function. Then the propagator `z ↦ N_{P z}(t, s)` is jointly analytic on `U`
(`TauCeti.analyticOnNhd_propagator_of_finiteDimensional`).

This is how solutions of linear differential equations with several complex parameters, for
instance the basic solutions of Mathieu's equation `w'' + (a - 2q cos 2z) w = 0` as functions of
`(z, a, q)`, are shown to be jointly analytic.

The propagator is continuous on `U` by `TauCeti.continuousOn_propagator_parameter`, and along each
coordinate line of a basis of `V` it is holomorphic by the one-parameter theorem
`TauCeti.differentiableOn_propagator`, so Osgood's lemma
(`ContinuousOn.analyticAt_of_differentiableAt_update`) makes it analytic.

## References

* R. C. Gunning, H. Rossi, *Analytic Functions of Several Complex Variables*, Prentice-Hall,
  1965, Chapter I, §A (Osgood's lemma).
-/

public section

open MeasureTheory Set Filter Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {P : V → ℝ → E →L[ℂ] E} {U : Set V} {a b s t : ℝ}

/-- **Analytic dependence of the propagator on several parameters.** Let `U` be an open subset of
a finite-dimensional complex normed space `V`, and `P : V → ℝ → E →L[ℂ] E` such that `P z` is
integrable on `[a, b]` for `z ∈ U`, `z ↦ P z r` is holomorphic on `U` for almost every
`r ∈ [a, b]`, and for every compact `K ⊆ U` there is an integrable `m` on `[a, b]` with
`‖P z r‖ ≤ m r` for all `z ∈ K` and almost every `r ∈ [a, b]`. Then for `s, t ∈ [a, b]` the
propagator `z ↦ N_{P z}(t, s)` is analytic on `U`. -/
theorem analyticOnNhd_propagator_of_finiteDimensional (hU : IsOpen U)
    (hP : ∀ z ∈ U, IntegrableOn (P z) (Icc a b))
    (hPd : ∀ᵐ r, r ∈ Icc a b → DifferentiableOn ℂ (P · r) U)
    (hm : ∀ K ⊆ U, IsCompact K → ∃ m : ℝ → ℝ, IntegrableOn m (Icc a b) ∧
      ∀ᵐ r, r ∈ Icc a b → ∀ z ∈ K, ‖P z r‖ ≤ m r)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    AnalyticOnNhd ℂ (fun z ↦ propagator (P z) t s) U := by
  have hc : ContinuousOn (fun z ↦ propagator (P z) t s) U := by
    have h := continuousOn_propagator_parameter (P := fun r z ↦ P z r)
      (fun z hz ↦ (hP z hz).aestronglyMeasurable) (hPd.mono fun r hr hr' ↦ (hr hr').continuousOn)
      fun K hKU hK ↦ by
        obtain ⟨m, hmi, hPm⟩ := hm K hKU hK
        exact ⟨m, hmi, fun z hz ↦ hPm.mono fun r hr hr' ↦ hr hr' z hz⟩
    have hl : Continuous fun z : V ↦ ((t, s), z) := by fun_prop
    exact h.comp hl.continuousOn fun z hz ↦ ⟨⟨ht, hs⟩, hz⟩
  intro x hx
  -- Transport to `Fin n → ℂ` along a basis, where Osgood's lemma applies.
  let e := (Module.finBasis ℂ V).equivFunL
  have hu : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have h : AnalyticAt ℂ (fun y ↦ propagator (P (e.symm y)) t s) (e x) := by
    refine (hc.comp e.symm.continuous.continuousOn fun y hy ↦ hy)
      |>.analyticAt_of_differentiableAt_update (hu.mem_nhds (by simpa using hx)) fun y hy i ↦ ?_
    -- Along the coordinate line `ℓ` through `y`, the propagator is holomorphic in one variable.
    set ℓ : ℂ → V := fun w ↦ e.symm (Function.update y i w)
    have hℓ : Differentiable ℂ ℓ := fun w ↦
      e.symm.differentiableAt.comp w (hasFDerivAt_update (𝕜 := ℂ) y w).differentiableAt
    have hW : IsOpen (ℓ ⁻¹' U) := hU.preimage hℓ.continuous
    refine (differentiableOn_propagator (P := fun w ↦ P (ℓ w)) hW (fun w hw ↦ hP _ hw)
      (hPd.mono fun r hr hr' ↦ (hr hr').comp hℓ.differentiableOn fun w hw ↦ hw)
      (fun K hKW hK ↦ ?_) hs ht).differentiableAt (hW.mem_nhds (by simpa [ℓ] using hy))
    obtain ⟨m, hmi, hPm⟩ := hm (ℓ '' K) (image_subset_iff.2 hKW) (hK.image hℓ.continuous)
    exact ⟨m, hmi, hPm.mono fun r hr hr' w hw ↦ hr hr' (ℓ w) (mem_image_of_mem ℓ hw)⟩
  simpa [Function.comp_def] using h.comp (e.analyticAt x)

end TauCeti
