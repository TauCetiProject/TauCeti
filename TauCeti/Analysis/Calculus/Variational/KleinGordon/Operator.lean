/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.BilinearPairing
import Mathlib.Algebra.CharP.Algebra

/-!
# Klein–Gordon and the operator of the quadratic action

For a time direction `τ`, spatial directions `vᵢ` and a mass `m`, write
`P = ∂²_τ - ∑ᵢ ∂²_{vᵢ} + m²`. On smooth compactly supported functions the operator
of the quadratic form is `A = -P/2`. The two operators have the same kernel. The
coefficient in the Euler expression is `2 A`.

The pairing uses a measure finite on compact sets that makes open sets measurable.
For a translation-invariant measure, integration by parts in the constant directions gives
formal symmetry. The directions may be dependent and the mass can vanish. Compact support
eliminates boundary terms.

## References

* R. E. Borcherds, *Quantum Field Theory* (handwritten lecture notes, 2001), physical p. 52
  of the 121-page scan in the LocalVariationalFieldTheory inventory, flat scalar example
  with quadratic form `(φ, Aφ)`. See also §3.9, `LVF3.Borcherds52Quadratic`, of that roadmap.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace TestFunction LineDeriv
open scoped Distributions

namespace TauCeti.KleinGordon

variable {E ι 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] {Ω : Opens E}
  (τ : E) (v : ι → E) (m : 𝕜)

/-- The massive wave operator `P` on test functions, with a positive time sign. -/
def massiveWaveOperator : 𝓓(Ω, 𝕜) →L[𝕜] 𝓓(Ω, 𝕜) :=
  let D := lineDerivOpCLM 𝕜 𝓓(Ω, 𝕜)
  D τ ∘L D τ - (∑ i, D (v i) ∘L D (v i)) + m ^ 2 • ContinuousLinearMap.id 𝕜 _

theorem massiveWaveOperator_apply (φ : 𝓓(Ω, 𝕜)) :
    massiveWaveOperator τ v m φ =
      ∂_{τ} (∂_{τ} φ) - (∑ i, ∂_{v i} (∂_{v i} φ)) + m ^ 2 • φ := by
  simp [massiveWaveOperator]

/-- The operator `A` representing the quadratic action with no prefactor in the pairing. -/
def quadraticOperator : 𝓓(Ω, 𝕜) →L[𝕜] 𝓓(Ω, 𝕜) :=
  -(2 : 𝕜)⁻¹ • massiveWaveOperator τ v m

theorem quadraticOperator_apply (φ : 𝓓(Ω, 𝕜)) :
    quadraticOperator τ v m φ = -(2 : 𝕜)⁻¹ • massiveWaveOperator τ v m φ :=
  (rfl)

/-- The operator in the first and second variations carries a factor of two. -/
theorem two_smul_quadraticOperator (φ : 𝓓(Ω, 𝕜)) :
    (2 : 𝕜) • quadraticOperator τ v m φ = -massiveWaveOperator τ v m φ := by
  have : CharZero 𝕜 := charZero_of_injective_algebraMap (algebraMap ℝ 𝕜).injective
  rw [quadraticOperator_apply, smul_smul, mul_neg, mul_inv_cancel₀ two_ne_zero, neg_one_smul]

@[simp]
theorem quadraticOperator_eq_zero_iff (φ : 𝓓(Ω, 𝕜)) :
    quadraticOperator τ v m φ = 0 ↔ massiveWaveOperator τ v m φ = 0 := by
  have : CharZero 𝕜 := charZero_of_injective_algebraMap (algebraMap ℝ 𝕜).injective
  simp [quadraticOperator_apply]

variable [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E)
  [IsFiniteMeasureOnCompacts μ] [μ.IsAddLeftInvariant]

/-- Green's formula for the massive wave operator on compactly supported test functions. -/
theorem bilinearPairing_massiveWaveOperator (φ ψ : 𝓓(Ω, 𝕜)) :
    bilinearPairing μ φ (massiveWaveOperator τ v m ψ) =
      -bilinearPairing μ (∂_{τ} φ) (∂_{τ} ψ) +
        (∑ i, bilinearPairing μ (∂_{v i} φ) (∂_{v i} ψ)) +
        m ^ 2 * bilinearPairing μ φ ψ := by
  simp only [massiveWaveOperator_apply, map_add, map_sub, map_sum, map_smul, smul_eq_mul,
    bilinearPairing_lineDerivOp_right, Finset.sum_neg_distrib, sub_neg_eq_add]

/-- Formal symmetry of `P` for the bilinear pairing. -/
theorem massiveWaveOperator_symm (φ ψ : 𝓓(Ω, 𝕜)) :
    bilinearPairing μ φ (massiveWaveOperator τ v m ψ) =
      bilinearPairing μ (massiveWaveOperator τ v m φ) ψ := by
  simp only [massiveWaveOperator_apply, map_add, map_sub, map_sum, map_smul, add_apply,
    sub_apply, sum_apply, smul_apply, bilinearPairing_lineDerivOp_twice]

/-- Formal symmetry of `A`, also for complex fields where the pairing is bilinear. -/
theorem quadraticOperator_symm (φ ψ : 𝓓(Ω, 𝕜)) :
    bilinearPairing μ φ (quadraticOperator τ v m ψ) =
      bilinearPairing μ (quadraticOperator τ v m φ) ψ := by
  rw [quadraticOperator_apply, quadraticOperator_apply, map_smul, map_smul, smul_apply,
    massiveWaveOperator_symm]

end TauCeti.KleinGordon
