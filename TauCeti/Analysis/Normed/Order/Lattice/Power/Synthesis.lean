/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Normed.Order.Lattice.Complexification.Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Normed.Order.Lattice.Basic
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

/-- **Lower synthesis bounds for positive operators.** Let `F` be an integrable function with
values in `C(K, G)`. If `|g t|` is at most `B` times the `L¹` norm of `ω ↦ F ω t` at every point
`t`, then for a positive operator `J` from `C(K, ℝ)` into a Banach lattice, `‖J g‖` is at most
`B ∫ ω, ‖J |F ω|‖`, where `|F ω|` is the function `t ↦ ‖F ω t‖`. -/
theorem ContinuousLinearMap.eNorm_apply_le_mul_lintegral_of_monotone {K G : Type*}
    [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : C(K, ℝ) →L[ℝ] E) (hJ : Monotone J) {F : Ω → C(K, G)} (hF : Integrable F P)
    {g : C(K, ℝ)} (hg : ∀ t, ‖g t‖ₑ ≤ B * eLpNorm (fun ω ↦ F ω t) 1 P) :
    ‖J g‖ₑ ≤ B * ∫⁻ ω, ‖J ⟨fun t ↦ ‖F ω t‖, (F ω).continuous.norm⟩‖ₑ ∂P := by
  let N : C(K, G) → C(K, ℝ) := (⟨norm, continuous_norm⟩ : C(G, ℝ)).comp
  have hN : Integrable (fun ω ↦ N (F ω)) P := by
    refine hF.mono ((ContinuousMap.continuous_postcomp _).comp_aestronglyMeasurable
      hF.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ by
      simpa [N] using (F ω).norm_coe_le_norm t
  have hle : |g| ≤ (B : ℝ) • ∫ ω, N (F ω) ∂P := ContinuousMap.le_def.2 fun t ↦ by
    have hev : Integrable (fun ω ↦ F ω t) P :=
      (ContinuousMap.evalCLM ℝ t : C(K, G) →L[ℝ] G).integrable_comp hF
    have h := hg t
    rw [eLpNorm_one_eq_lintegral_eNorm hev.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hev, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul B.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    simpa [ContinuousMap.integral_apply hN, N] using h
  calc ‖J g‖ₑ ≤ ‖(B : ℝ) • J (∫ ω, N (F ω) ∂P)‖ₑ := by
        rw [eNorm_le_iff_norm_le, ← map_smul]
        exact norm_le_norm_of_abs_le_abs
          (((TauCeti.abs_apply_le_apply_abs J hJ g).trans (hJ hle)).trans (le_abs_self _))
    _ = B * ‖∫ ω, J (N (F ω)) ∂P‖ₑ := by
        rw [J.integral_comp_comm hN, eNorm_smul]
        simp
    _ ≤ B * ∫⁻ ω, ‖J (N (F ω))‖ₑ ∂P := by
        gcongr
        exact eNorm_integral_le_lintegral_eNorm _

namespace TauCeti

variable [IsOrderedAddMonoid E]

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
  have habs : (⟨fun t ↦ ‖(∑ i, φ i ω • f i) t‖, (∑ i, φ i ω • f i).continuous.norm⟩ : C(K, ℝ)) =
      |∑ i, φ i ω • f i| := by
    ext t
    simp
  rw [habs, hJ, eNorm_eq_iff_norm_eq, norm_abs_eq_norm]
  simp [hf]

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
  obtain ⟨K, _, _, _, _, J, hi, hJ, h₁, -, hr⟩ := exists_continuousMap_principalOrderIdeal hu
  choose f hf using fun i ↦ (L.mem_range_complexifyContinuousMap_iff hr (z := x i)).mpr
    ⟨1, zero_le_one, by rw [one_smul]; exact (le_abs_self _).trans (h.abs_le i)⟩
  have hfnorm := (L.latticePower_modulus_complexifyContinuousMap_iff hi hJ hs f 1).mp
    (by simpa only [hf, h₁] using h)
  have hmono : Monotone J := (monotone_iff_map_nonneg J).mpr fun g hg ↦ by
    simpa only [← hJ, abs_of_nonneg hg] using abs_nonneg (J g)
  have hF : Integrable (fun ω ↦ ∑ i, φ i ω • f i) P :=
    integrable_finsetSum _ fun i _ ↦ (hφ i).smul_const _
  have hb := J.eNorm_apply_le_mul_lintegral_of_monotone hmono hF (g := 1) (B := B) fun t ↦ by
    simpa [← hfnorm t] using hB fun i ↦ f i t
  rw [h₁] at hb
  refine hb.trans_eq ?_
  rw [eLpNorm_one_eq_lintegral_eNorm
    (integrable_finsetSum _ fun i _ ↦ (hφ i).smul_const _).aestronglyMeasurable]
  congr 2 with ω
  rw [← L.modulus_complexifyContinuousMap hJ, eNorm_eq_iff_norm_eq, L.norm_modulus]
  simp [hf]

end TauCeti
