/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HalfPlane.Reflection
public import TauCeti.Analysis.Sobolev.Local.Trace.OddReflection
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Interior
import TauCeti.Analysis.Complex.Wirtinger.RealBoundary.Reflection

/-!
# Recovery of the real-axis boundary trace from the reflected equation

If the twisted reflection of a map by an involution lies in local `W^{1,r}`, its upper-half
restriction has real-axis trace in every closed subspace containing the fixed vectors of the
involution. A continuous linear functional vanishing on that subspace turns the reflected map
into an odd scalar Sobolev function.

Applied to the reflection of a weak Cauchy–Riemann solution and interior regularity, this
recovers the boundary condition at exponents `1 < r < ∞`, including those for which Sobolev
regularity does not imply continuity.

## Main declarations

* `TauCeti.hasRealAxisTraceIn_of_memWkpLoc_twistedReflection`: trace recovery from local Sobolev
  membership of the twisted reflection.
* `TauCeti.IsWeakCRSolutionHalf.hasRealAxisTraceIn`: trace recovery for weak solutions under the
  hypotheses of `TauCeti.IsWeakCRSolutionHalf.memWkpLoc_one`.
-/

public noncomputable section

open Complex MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexConjugate

namespace TauCeti

/-- If a twisted reflection is locally Sobolev, the trace of the original map lies in any closed
subspace containing the fixed vectors of the involution. The boundary trace depends only on the
almost-everywhere values on the upper half-plane. -/
theorem hasRealAxisTraceIn_of_memWkpLoc_twistedReflection {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr_top : r ≠ ∞) {Ω : Opens ℂ}
    {Λ : ClosedSubmodule ℝ V} {R : V →L[ℝ] V} {ξ : ℂ → V} (hR : Function.Involutive R)
    (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (hΛ : ∀ v, R v = v → v ∈ Λ)
    (hξ : MemWkpLoc r Ω 1 (twistedReflection R ξ)) :
    HasRealAxisTraceIn hr_top ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) Λ ξ := by
  refine (hasRealAxisTraceIn_def _ _ _).2 fun ℓ hℓ => ?_
  have hanti (v : V) : ℓ (R v) = -ℓ v := by
    have hv : v + R v ∈ Λ := hΛ _ (by rw [map_add, hR, add_comm])
    have hz := hℓ _ hv
    rw [map_add] at hz
    linarith
  have hodd (z : ℂ) : ℓ (twistedReflection R ξ (conj z)) = -ℓ (twistedReflection R ξ z) := by
    rw [twistedReflection_conj hR, hanti]
  have htr := (hξ.clm_comp ℓ).hasZeroRealAxisTrace_of_odd hr_top hΩ fun z _ => hodd z
  have hξae : twistedReflection R ξ =ᵐ[volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})] ξ :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right (twistedReflection_ae_eq_restrict R ξ)
  exact htr.congr_ae (hξae.fun_comp ℓ)

/-- **Real-axis trace of a weak solution up to the boundary.** An isometric involution whose fixed
vectors lie in the test subspace gives a twisted reflection. Under the Sobolev-coefficient and
integrability hypotheses for first-order regularity of the reflected equation, the solution has
trace in the test subspace for the finite exponent `r`. -/
theorem IsWeakCRSolutionHalf.hasRealAxisTraceIn {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {p q r : ℝ≥0∞} [Fact (1 ≤ r)]
    {Ω : Opens ℂ} {Λ : ClosedSubmodule ℝ V} {R : V ≃ₗᵢ[ℝ] V}
    {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {ξ η : ℂ → V}
    (h : IsWeakCRSolutionHalf q Ω Λ.toSubmodule J DJ S ξ η)
    (hR : Function.Involutive R) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hΛ : ∀ v, R v = v → v ∈ Λ)
    (hc : IsSobolevCRCoefficients p Ω (crReflectionCoeff R.toContinuousLinearEquiv J)
      (crReflectionDeriv R.toContinuousLinearEquiv DJ)
      (crReflectionZeroth R.toContinuousLinearEquiv S))
    (hp : 2 < p) (hJ2 : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z * J z = -1)
    (hpq : p⁻¹ + q⁻¹ < 1) (hr : 1 < r) (hr_top : r ≠ ⊤) (hrp : r ≤ p)
    (hη : MemLpLoc r ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) η) :
    HasRealAxisTraceIn hr_top ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) Λ ξ := by
  have hw := h.isWeakCRSolution_crReflection hR hΩ hΛ
    ((memLpLoc_crReflectionCoeff_iff hΩ).1 hc.memLpLoc_coeff)
    ((memLpLoc_crReflectionDeriv_iff hΩ).1 hc.memLpLoc_deriv)
    ((memLpLoc_crReflectionZeroth_iff hΩ).1 hc.memLpLoc_zeroth) hpq.le
  have hJJ := ae_crReflectionCoeff_mul_self (R := R.toContinuousLinearEquiv) hΩ hJ2
  exact hasRealAxisTraceIn_of_memWkpLoc_twistedReflection hr_top hR hΩ hΛ
    (hw.memWkpLoc_one_of_le hc hp hJJ hpq hr hr_top hrp (hη.twistedReflection hΩ _))

end TauCeti
