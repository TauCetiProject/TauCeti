/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.HHalf
public import TauCeti.Analysis.Sobolev.W1p.Harmonic

/-!
# The weak conormal derivative

For an open set `Ω`, the abstract trace space `H^{1/2}(∂Ω)` is `TauCeti.HHalf mu Ω`, the
orthogonal complement of `H¹₀(Ω)` in `H¹(Ω)`. Its dual is `H^{-1/2}(∂Ω)` (`TauCeti.HMinusHalf`).
A lifting of `v` is any `w` with `TauCeti.HHalf.ofW1p w = v`. On a bounded Lipschitz domain,
this means precisely that the boundary trace of `w` equals `TauCeti.HHalf.traceL hΩ hb v`.

For `u ∈ H¹(Ω)` we pair its gradient with that of the minimal-norm lifting of `v`.
This represents the weak normal derivative for weakly harmonic `u`, when any lifting gives
the same value because two liftings differ by an element of `H¹₀(Ω)`. For general `u` the
pairing can depend on the lifting and omits the term `∫_Ω Δu · lift v` in Green's formula
when that term is defined.

## Main declarations

* `TauCeti.conormalDerivative`: the continuous linear map
  `H¹(Ω) → H^{-1/2}(∂Ω)`, with `TauCeti.conormalDerivative_apply` and
  `TauCeti.conormalDerivative_apply_eq_integral`.
* `TauCeti.norm_conormalDerivative_le` and `TauCeti.opNorm_conormalDerivative_le`: the norm of
  the conormal derivative of `u` is at most the norm of `∇u`, and the operator norm at most one.
* `TauCeti.conormalDerivative_apply_ofW1p` and `TauCeti.conormalDerivative_apply_of_trace_eq`:
  for weakly harmonic `u`, the conormal derivative is computed with any lifting.
* `TauCeti.eq_conormalDerivative_of_forall_ofW1p` gives uniqueness for
  `TauCeti.conormalDerivative_apply_ofW1p`. Any functional satisfying that identity for every
  lifting equals `TauCeti.conormalDerivative u`.

## References

* S. A. Sauter and C. Schwab, *Boundary Element Methods*, Springer, 2011, §2.7, Definition 2.7.6.
-/

public section

noncomputable section

open Bornology MeasureTheory Module TopologicalSpace
open scoped InnerProductSpace

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Ω : Opens F}

/-- Pair `∇u` with the gradient of the minimal-norm lifting through `HHalf.ofW1p` using
`ContinuousLinearMap.gelfandDual` of the weak gradient composed with `HHalf.subtypeₗᵢ`.
This gives the weak normal derivative for weakly harmonic `u`. In general the functional
depends on the chosen lifting and omits Green's term `∫_Ω Δu · lift v` when defined. -/
def conormalDerivative : W1p mu Ω 2 →L[ℝ] HMinusHalf mu Ω :=
  (W1p.gradient ∘L HHalf.subtypeₗᵢ.toContinuousLinearMap).gelfandDual ∘L W1p.gradient

/-- The conormal derivative of `u` pairs the weak gradient of `u` with the weak gradient of the
lifting of minimal norm. -/
@[simp]
theorem conormalDerivative_apply (u : W1p mu Ω 2) (v : HHalf mu Ω) :
    conormalDerivative u v = ⟪W1p.gradient u, W1p.gradient (HHalf.subtypeₗᵢ v)⟫_ℝ := by
  simp [conormalDerivative]

/-- The conormal derivative of `u` sends `v` to the integral `∫_Ω ⟪∇u, ∇(lift v)⟫` over `Ω`. -/
theorem conormalDerivative_apply_eq_integral (u : W1p mu Ω 2) (v : HHalf mu Ω) :
    conormalDerivative u v =
      ∫ x in (Ω : Set F), ⟪W1p.gradient u x, W1p.gradient (HHalf.subtypeₗᵢ v) x⟫_ℝ ∂mu := by
  rw [conormalDerivative_apply, L2.inner_def]

/-- The norm of the conormal derivative of `u` is at most the norm of the weak gradient of `u`. -/
theorem norm_conormalDerivative_le (u : W1p mu Ω 2) :
    ‖conormalDerivative u‖ ≤ ‖W1p.gradient u‖ := by
  let ι : HHalf mu Ω →L[ℝ] Lp F 2 (mu.restrict Ω) :=
    W1p.gradient ∘L HHalf.subtypeₗᵢ.toContinuousLinearMap
  have hι : ‖ι‖ ≤ 1 := ι.opNorm_le_bound zero_le_one fun v ↦ by
    rw [one_mul]
    exact (W1p.norm_gradient_le _).trans_eq (HHalf.subtypeₗᵢ.norm_map v)
  simpa only [one_mul, conormalDerivative, ContinuousLinearMap.comp_apply, ι] using
    ι.gelfandDual.le_of_opNorm_le (ι.norm_gelfandDual.trans_le hι) (W1p.gradient u)

/-- The conormal derivative `H¹(Ω) → H^{-1/2}(∂Ω)` has operator norm at most one. -/
theorem opNorm_conormalDerivative_le : ‖conormalDerivative (mu := mu) (Ω := Ω)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]
    exact (norm_conormalDerivative_le u).trans (W1p.norm_gradient_le u)

/-- If `u` is weakly harmonic on `Ω` (`TauCeti.WeaklyHarmonicOn`), then
`conormalDerivative u (HHalf.ofW1p w) = ⟪∇u, ∇w⟫` for every `w ∈ H¹(Ω)`.
By `TauCeti.W1p.weaklyHarmonicOn_value_iff`, weak harmonicity is equivalent to
`∫_Ω ⟪∇u, ∇φ⟫ = 0` for every `φ ∈ H¹₀(Ω)`. -/
theorem conormalDerivative_apply_ofW1p {u : W1p mu Ω 2}
    (hu : WeaklyHarmonicOn mu Ω (W1p.value u))
    (w : W1p mu Ω 2) :
    conormalDerivative u (HHalf.ofW1p w) = ⟪W1p.gradient u, W1p.gradient w⟫_ℝ := by
  -- `w` and the lifting of minimal norm of its projection differ by an element of `H¹₀(Ω)`.
  have hmem : w - HHalf.subtypeₗᵢ (HHalf.ofW1p w) ∈ w1p0Submodule mu Ω 2 := by
    simpa only [HHalf.subtypeₗᵢ_ofW1p, orthogonal_traceSpace, ClosedSubmodule.mem_toSubmodule_iff]
      using (traceSpace mu Ω).sub_starProjection_mem_orthogonal w
  have h := (W1p.weaklyHarmonicOn_value_iff u).mp hu _ hmem
  rw [map_sub, inner_sub_right, sub_eq_zero] at h
  rw [conormalDerivative_apply, h]

/-- If `g ∈ H^{-1/2}(∂Ω)` satisfies `g (HHalf.ofW1p w) = ⟪∇u, ∇w⟫` for every `w ∈ H¹(Ω)`,
then `g = conormalDerivative u`. -/
theorem eq_conormalDerivative_of_forall_ofW1p {u : W1p mu Ω 2} {g : HMinusHalf mu Ω}
    (hg : ∀ w, g (HHalf.ofW1p w) = ⟪W1p.gradient u, W1p.gradient w⟫_ℝ) :
    g = conormalDerivative u := by
  ext v
  simpa only [HHalf.ofW1p_subtypeₗᵢ, conormalDerivative_apply] using hg (HHalf.subtypeₗᵢ v)

variable [Nontrivial F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `u` is weakly harmonic on a bounded Lipschitz domain `Ω` (`TauCeti.WeaklyHarmonicOn`),
then `conormalDerivative u v = ⟪∇u, ∇w⟫` for every `w ∈ H¹(Ω)` with boundary trace
`HHalf.traceL hΩ hb v`. By `TauCeti.W1p.weaklyHarmonicOn_value_iff`, weak harmonicity is
equivalent to `∫_Ω ⟪∇u, ∇φ⟫ = 0` for every `φ ∈ H¹₀(Ω)`. -/
theorem conormalDerivative_apply_of_trace_eq (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) {u : W1p mu Ω 2}
    (hu : WeaklyHarmonicOn mu Ω (W1p.value u))
    {v : HHalf mu Ω} {w : W1p mu Ω 2}
    (hw : W1p.frontierTraceOfIsLipschitzDomain (p := 2) ENNReal.ofNat_ne_top hΩ hb w =
      HHalf.traceL hΩ hb v) :
    conormalDerivative u v = ⟪W1p.gradient u, W1p.gradient w⟫_ℝ := by
  rw [← (HHalf.ofW1p_eq_iff hΩ hb).2 hw.symm, conormalDerivative_apply_ofW1p hu]

end TauCeti
