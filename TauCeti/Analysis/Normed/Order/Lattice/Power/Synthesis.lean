/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import TauCeti.Analysis.Normed.Order.Lattice.Complexification.Space
import TauCeti.Analysis.Normed.Order.ContinuousMap.Integral
import TauCeti.Analysis.Normed.Order.Lattice.Complexification.PrincipalIdeal
import TauCeti.Analysis.Normed.Order.Lattice.Power.ContinuousMap

/-!
# Lower synthesis bounds for lattice power sums

Let `φᵢ` be integrable scalar functions for which
`‖c‖_{ℓˢ} ≤ B ‖∑ i, φᵢ cᵢ‖_{L¹}` for all finite scalar families `c`. The same estimate, with the
same constant, holds in every Banach lattice, with the lattice power sum on the left:
`‖(∑ i, |xᵢ|ˢ)^(1/s)‖ ≤ B ‖∑ i, φᵢ xᵢ‖_{L¹}`. No geometric assumption on the lattice is needed.
The estimate is proved for real Banach lattices
(`TauCeti.LatticePower.eNorm_le_mul_eLpNorm_one_sum_smul`) and for complex ones, with the lattice
modulus in place of the absolute value
(`TauCeti.LatticeComplexification.eNorm_le_mul_eLpNorm_one_sum_smul`).

For `s = 2` and independent signs `φᵢ` this is the lower half of Khintchine's inequality in a
Banach lattice. The functions need not be independent, so the products `εᵢ ε'ⱼ` of the entries of
two independent families of signs are covered as well.

The proof represents the vectors by continuous functions on a compact space `K`, where the scalar
estimate applies at every point. The representing operator on `C(K, ℝ)` is positive, so it
preserves the resulting inequality between functions and commutes with the integral
(`ContinuousLinearMap.eNorm_apply_le_mul_lintegral_of_monotone`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.2.14, pp. 86–87.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

variable {Ω ι E Z : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]
  [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {s : ℝ≥0∞} {u : E} {B : ℝ≥0}

namespace TauCeti

variable [IsOrderedAddMonoid E]

private theorem eNorm_le_mul_eLpNorm_one_of_normalized {𝕜 X K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [TopologicalSpace K] [CompactSpace K]
    {J : C(K, ℝ) →L[ℝ] E} (hJ : ∀ g, J |g| = |J g|) (h₁ : J 1 = u)
    {T : C(K, 𝕜) →L[𝕜] X} (hT : ∀ g : C(K, 𝕜),
      ‖J ⟨fun t ↦ ‖g t‖, g.continuous.norm⟩‖ = ‖T g‖)
    {x : ι → X} {f : ι → C(K, 𝕜)} (hf : ∀ i, T (f i) = x i)
    (hfnorm : ∀ t, ‖WithLp.toLp s (fun i ↦ f i t)‖ = 1)
    {φ : ι → Ω → 𝕜} (hφ : ∀ i, Integrable (φ i) P)
    (hB : ∀ c : ι → 𝕜,
      ENNReal.ofReal ‖WithLp.toLp s c‖ ≤ B * eLpNorm (fun ω ↦ ∑ i, φ i ω • c i) 1 P) :
    ‖u‖ₑ ≤ B * eLpNorm (fun ω ↦ ∑ i, φ i ω • x i) 1 P := by
  have hmono : Monotone J := (monotone_iff_map_nonneg J).mpr fun g hg ↦ by
    simpa only [← hJ, abs_of_nonneg hg] using abs_nonneg (J g)
  have hF : Integrable (fun ω ↦ ∑ i, φ i ω • f i) P :=
    integrable_finsetSum _ fun i _ ↦ (hφ i).smul_const _
  have hb := J.eNorm_apply_le_mul_lintegral_of_monotone hmono hF (g := 1) (B := B) fun t ↦ by
    simpa [hfnorm t] using hB fun i ↦ f i t
  rw [h₁] at hb
  refine hb.trans_eq ?_
  rw [eLpNorm_one_eq_lintegral_eNorm
    (integrable_finsetSum _ fun i _ ↦ (hφ i).smul_const _).aestronglyMeasurable]
  congr 2 with ω
  rw [eNorm_eq_iff_norm_eq, hT]
  simp [hf]

/-- **Lower synthesis bounds in real Banach lattices.** If the integrable functions `φᵢ` satisfy
`‖c‖_{ℓˢ} ≤ B ‖∑ i, φᵢ cᵢ‖_{L¹}` for all real families `c`, then the norm of the lattice power sum
`u` of vectors `xᵢ` in a real Banach lattice is at most `B ‖∑ i, φᵢ xᵢ‖_{L¹}`. -/
theorem LatticePower.eNorm_le_mul_eLpNorm_one_sum_smul [PosSMulMono ℝ E] {x : ι → E}
    (h : LatticePower s x u) (hs : 1 ≤ s) {φ : ι → Ω → ℝ} (hφ : ∀ i, Integrable (φ i) P)
    (hB : ∀ c : ι → ℝ,
      ENNReal.ofReal ‖WithLp.toLp s c‖ ≤ B * eLpNorm (fun ω ↦ ∑ i, φ i ω • c i) 1 P) :
    ‖u‖ₑ ≤ B * eLpNorm (fun ω ↦ ∑ i, φ i ω • x i) 1 P := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  obtain ⟨K, _, _, _, _, J, f, -, hJ, h₁, -, hf, hfnorm⟩ :=
    h.exists_continuousMap_norm_toLp_eq_one hs hu
  refine eNorm_le_mul_eLpNorm_one_of_normalized hJ h₁ (fun g ↦ ?_) hf hfnorm hφ hB
  have habs : (⟨fun t ↦ ‖g t‖, g.continuous.norm⟩ : C(K, ℝ)) = |g| := by
    ext t
    simp
  rw [habs, hJ, norm_abs_eq_norm]

/-- **Lower synthesis bounds in complex Banach lattices.** If the integrable functions `φᵢ`
satisfy `‖c‖_{ℓˢ} ≤ B ‖∑ i, φᵢ cᵢ‖_{L¹}` for all complex families `c`, then the norm of the lattice
power sum `u` of the moduli of vectors `xᵢ` in a complex Banach lattice is at most
`B ‖∑ i, φᵢ xᵢ‖_{L¹}`. -/
theorem LatticeComplexification.eNorm_le_mul_eLpNorm_one_sum_smul [IsOrderedModule ℝ E]
    (L : LatticeComplexification E Z) {x : ι → Z}
    (h : LatticePower s (fun i ↦ L.modulus (x i)) u) (hs : 1 ≤ s) {φ : ι → Ω → ℂ}
    (hφ : ∀ i, Integrable (φ i) P)
    (hB : ∀ c : ι → ℂ,
      ENNReal.ofReal ‖WithLp.toLp s c‖ ≤ B * eLpNorm (fun ω ↦ ∑ i, φ i ω • c i) 1 P) :
    ‖u‖ₑ ≤ B * eLpNorm (fun ω ↦ ∑ i, φ i ω • x i) 1 P := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have : Fact (0 ≤ u) := ⟨h.nonneg⟩
  obtain ⟨K, _, _, _, _, J, hi, hJ, h₁, -, hr⟩ :=
    exists_continuousMap_principalOrderIdeal hu
  obtain ⟨f, hf, hfnorm⟩ :=
    (L.latticePower_modulus_iff_exists_norm_toLp_eq_one hi hJ h₁ hr hs).mp h
  refine eNorm_le_mul_eLpNorm_one_of_normalized hJ h₁ (fun g ↦ ?_) hf hfnorm hφ hB
  rw [← L.modulus_complexifyContinuousMap hJ, L.norm_modulus]

end TauCeti
