/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.ContinuousMap
public import TauCeti.Analysis.Normed.Order.Lattice.Complexification.Space
import TauCeti.Analysis.Normed.Order.Lattice.Complexification.PrincipalIdeal
import TauCeti.Analysis.Normed.Order.Lattice.Power.ContinuousMap

/-!
# Synthesis bounds in Banach lattices of finite cotype

Let `φᵢ` be scalar functions with `‖∑ i, φᵢ cᵢ‖_{Lʳ} ≤ B ‖c‖_{ℓˢ}` for all finite scalar families
`c`. In a Banach lattice of cotype `q < r` with constant `C` the same estimate holds with the
lattice power sum on the right:
`‖∑ i, φᵢ xᵢ‖_{Lʳ} ≤ q^(1/q) C lorentzEmbeddingConstant q r B ‖(∑ i, |xᵢ|ˢ)^(1/s)‖`.
It is proved for real Banach lattices (`TauCeti.LatticePower.eLpNorm_sum_smul_le_of_cot_le`) and
for complex ones, with the lattice modulus in place of the absolute value
(`TauCeti.LatticeComplexification.eLpNorm_sum_smul_le_of_cot_le`).

The functions `φᵢ` need not be independent, so the estimate applies to the products `εᵢ ε'ⱼ` of
the entries of two independent families of signs. The corresponding lower bounds hold without a
cotype assumption, see `TauCeti.Analysis.Normed.Order.Lattice.Power.Synthesis`.

Both cases follow from an estimate for bounded operators on `C(K, 𝕜)`
(`ContinuousLinearMap.eLpNorm_sum_smul_apply_le_of_cot_le`): by Pisier's theorem such an operator
into a space of cotype `q` is dominated by the `Lʳ` norm of a probability measure on `K`, and
Fubini's theorem reduces the claim to the scalar estimate at each point of `K`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Corollary 7.2.13 and Theorem 7.2.15, pp. 86–88.
-/

public section

open MeasureTheory TauCeti TauCeti.TypeCotype
open scoped ENNReal NNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] [Fintype ι]
  {q r : ℝ} {C : ℝ≥0} {B : ℝ≥0∞}

namespace TauCeti

variable {E Z : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Z] [NormedSpace ℂ Z] {s : ℝ≥0∞} {u : E}

/-- **Synthesis bounds in real Banach lattices of finite cotype.** Suppose that
`‖∑ i, φᵢ cᵢ‖_{Lʳ} ≤ B ‖c‖_{ℓˢ}` for all real families `c`, and that the real Banach lattice `E` has
cotype `q < r` with constant `C`, for a probability law supported in `[-1, 1]`. Then
`‖∑ i, φᵢ xᵢ‖_{Lʳ}` is at most `q^(1/q) C lorentzEmbeddingConstant q r B` times the norm of the
lattice power sum `u` of the vectors `xᵢ`. -/
theorem LatticePower.eLpNorm_sum_smul_le_of_cot_le [PosSMulMono ℝ E] {x : ι → E}
    (h : LatticePower s x u) (hs : 1 ≤ s) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (hq : 1 ≤ q) (hqr : q < r)
    (hC : cot E ν (.ofReal q) (.ofReal q) ≤ C) {φ : ι → Ω → ℝ}
    (hφ : ∀ i, AEStronglyMeasurable (φ i) P)
    (hB : ∀ c : ι → ℝ, eLpNorm (fun ω ↦ ∑ i, φ i ω • c i) (.ofReal r) P ≤
      B * ENNReal.ofReal ‖WithLp.toLp s c‖) :
    eLpNorm (fun ω ↦ ∑ i, φ i ω • x i) (.ofReal r) P ≤
      ENNReal.ofReal (q ^ (1 / q) * lorentzEmbeddingConstant q r) * C * ‖u‖ₑ * B := by
  rcases eq_or_ne u 0 with rfl | hu
  · have hx (i : ι) : x i = 0 := by
      have hi := h.abs_le i
      rw [TauCeti.abs_le, neg_zero] at hi
      exact le_antisymm hi.2 hi.1
    simp [hx]
  obtain ⟨K, _, _, _, _, J, f, -, -, -, hJ, hf, hfnorm⟩ :=
    h.exists_continuousMap_norm_toLp_eq_one hs hu
  have hJ' : ‖J‖ₑ = ‖u‖ₑ := by simp only [← ofReal_norm, hJ]
  simpa only [hf, hJ'] using J.eLpNorm_sum_smul_apply_le_of_cot_le hν hq hqr hC hφ f fun t ↦
    (hB fun i ↦ f i t).trans_eq (by rw [hfnorm t, ENNReal.ofReal_one, mul_one])

/-- **Synthesis bounds in complex Banach lattices of finite cotype.** Suppose that
`‖∑ i, φᵢ cᵢ‖_{Lʳ} ≤ B ‖c‖_{ℓˢ}` for all complex families `c`, and that the complex Banach lattice
`Z` has cotype `q < r` with constant `C`, for a probability law supported in the closed unit disc.
Then `‖∑ i, φᵢ xᵢ‖_{Lʳ}` is at most `q^(1/q) C lorentzEmbeddingConstant q r B` times the norm of
the lattice power sum `u` of the moduli of the vectors `xᵢ`. -/
theorem LatticeComplexification.eLpNorm_sum_smul_le_of_cot_le [IsOrderedModule ℝ E]
    (L : LatticeComplexification E Z) {x : ι → Z}
    (h : LatticePower s (fun i ↦ L.modulus (x i)) u) (hs : 1 ≤ s) {ν : Measure ℂ}
    [IsProbabilityMeasure ν] (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (hq : 1 ≤ q) (hqr : q < r)
    (hC : cot Z ν (.ofReal q) (.ofReal q) ≤ C) {φ : ι → Ω → ℂ}
    (hφ : ∀ i, AEStronglyMeasurable (φ i) P)
    (hB : ∀ c : ι → ℂ, eLpNorm (fun ω ↦ ∑ i, φ i ω • c i) (.ofReal r) P ≤
      B * ENNReal.ofReal ‖WithLp.toLp s c‖) :
    eLpNorm (fun ω ↦ ∑ i, φ i ω • x i) (.ofReal r) P ≤
      ENNReal.ofReal (q ^ (1 / q) * lorentzEmbeddingConstant q r) * C * ‖u‖ₑ * B := by
  rcases eq_or_ne u 0 with rfl | hu
  · have hx (i : ι) : x i = 0 := L.modulus_eq_zero_iff.mp <|
      le_antisymm ((le_abs_self _).trans (h.abs_le i)) (L.modulus_nonneg _)
    simp [hx]
  obtain ⟨K, _, _, _, _, T, f, -, hT, -, -, hf, hfnorm⟩ :=
    L.exists_continuousMap_norm_toLp_eq_one hs h hu
  have hT' : ‖T‖ₑ = ‖u‖ₑ := by simp only [← ofReal_norm, hT]
  simpa only [hf, hT'] using T.eLpNorm_sum_smul_apply_le_of_cot_le hν hq hqr hC hφ f fun t ↦
    (hB fun i ↦ f i t).trans_eq (by rw [hfnorm t, ENNReal.ofReal_one, mul_one])

end TauCeti
