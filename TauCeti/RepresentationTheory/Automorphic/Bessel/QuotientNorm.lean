/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The quotient norm of a Bessel average

A unitary-equivariant orbital average has a squared norm on the orbit space that can be
computed by unfolding one factor of the inner product. For an average of a Hermitian
matrix coefficient fixed by right convolution, this unfolding computes the quotient norm
from the value of the average at its base point.

The Bessel norm identity is the unfolding step of
`New.DiscreteSeries.formalDegree_mul_integral_norm_sq_besselAverage` in
`New/Spanning/Bessel/LargeFunction.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/LargeFunction.lean
-/

public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace TauCeti

section Unfold

variable {H X V : Type*} [Group H] [MeasurableSpace H] [MeasurableInv H]
  [MeasurableSpace X] [MulAction H X] [MeasurableSMul₂ H X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {ν : Measure H} [SFinite ν] [ν.IsInvInvariant] {μ : Measure X} [SFinite μ]
  [SMulInvariantMeasure H X μ] [HasOrbitCutoff ν X]

/-- For an equivariant orbital average `W`, unfold the square of its norm on the orbit space
against the conjugate of the original scalar kernel `k`. Orbital integrability is not needed
as a separate hypothesis: with the Bochner convention, an undefined orbital integral gives
`W = 0` on that orbit and contributes zero to both sides. -/
theorem integrable_norm_sq_and_integral_cutoffMeasure_eq_inner_of_orbital_average
    (ρ : H → V ≃ₗᵢ[ℂ] V) (v : V) {k : X → ℂ} {W : X → V}
    (hW : ∀ y, W y = ∫ h, k (h • y) • (ρ h).symm v ∂ν)
    (hcov : ∀ h y, W (h • y) = ρ h (W y))
    (hint : Integrable (fun y ↦ conj (k y) • W y) μ) :
    Integrable (fun y ↦ ‖W y‖ ^ 2) (ν.cutoffMeasure μ) ∧
      (↑(∫ y, ‖W y‖ ^ 2 ∂ν.cutoffMeasure μ) : ℂ) =
        ⟪v, ∫ y, conj (k y) • W y ∂μ⟫_ℂ := by
  let F : X → ℂ := fun y ↦ ⟪v, conj (k y) • W y⟫_ℂ
  have hF : Integrable F μ := hint.const_inner v
  have horbit (y : X) : (∫ h, F (h • y) ∂ν) = (‖W y‖ ^ 2 : ℝ) := by
    let f : H → V := fun h ↦ k (h • y) • (ρ h).symm v
    by_cases hf : Integrable f ν
    · have hinner (h : H) : F (h • y) = conj ⟪W y, f h⟫_ℂ := by
        simp only [F, f, hcov, inner_smul_right, map_mul, inner_conj_symm,
          LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
      simp only [hinner, integral_conj, integral_inner hf]
      rw [← hW y, inner_self_eq_norm_sq_to_K]
      simp [Complex.ofReal_pow]
    · have hy : W y = 0 := (hW y).trans (integral_undef hf)
      simp [F, hcov, hy]
  obtain ⟨hi, he⟩ := integral_cutoffMeasure_integral (ν := ν) hF
  simp_rw [horbit] at hi he
  refine ⟨?_, ?_⟩
  · exact (RCLike.reCLM (K := ℂ)).integrable_comp hi |>.congr
      (.of_forall fun y ↦ Complex.ofReal_re (‖W y‖ ^ 2))
  · simpa only [integral_complex_ofReal, F, integral_inner hint] using he

end Unfold

section Reproduce

variable {H G V : Type*} [Group H] [MeasurableSpace H] [MeasurableInv H]
  [Group G] [MeasurableSpace G]
  [MulAction H G] [MeasurableSMul₂ H G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] {ν : Measure H} [SFinite ν] [ν.IsInvInvariant]
  {μ : Measure G} [SFinite μ] [SMulInvariantMeasure H G μ] [HasOrbitCutoff ν G]

/-- The Bessel average of a Hermitian coefficient has quotient squared norm determined by its
reproducing value at `x`. The reproduction hypothesis is right convolution at `x` with the
coefficient multiplied by its formal degree `d`. -/
theorem formalDegree_mul_integral_norm_sq_besselAverage
    (ρ : H → V ≃ₗᵢ[ℂ] V) (v : V) (x : G) {c : G → ℂ} {W : G → V} (d : ℝ)
    (hc : ∀ a, c a⁻¹ = conj (c a))
    (hW : ∀ y, W y = ∫ h, c (x⁻¹ * (h • y)) • (ρ h).symm v ∂ν)
    (hcov : ∀ h y, W (h • y) = ρ h (W y))
    (hint : Integrable (fun y ↦ c (y⁻¹ * x) • W y) μ)
    (hrep : (d : ℂ) • (∫ y, c (y⁻¹ * x) • W y ∂μ) = W x) :
    Integrable (fun y ↦ ‖W y‖ ^ 2) (ν.cutoffMeasure μ) ∧
      (d : ℂ) * ↑(∫ y, ‖W y‖ ^ 2 ∂ν.cutoffMeasure μ) = ⟪v, W x⟫_ℂ := by
  have hc' (y : G) : conj (c (x⁻¹ * y)) = c (y⁻¹ * x) := by
    simpa only [mul_inv_rev, inv_inv] using (hc (x⁻¹ * y)).symm
  obtain ⟨hi, he⟩ := integrable_norm_sq_and_integral_cutoffMeasure_eq_inner_of_orbital_average
    (ν := ν) (k := fun y ↦ c (x⁻¹ * y)) ρ v hW hcov (by simpa only [hc'] using hint)
  refine ⟨hi, ?_⟩
  rw [← hrep, inner_smul_right, he]
  simp only [hc']

end Reproduce

end TauCeti
