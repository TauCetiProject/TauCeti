/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex
import TauCeti.Analysis.Real.Sqrt
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Matrix
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.QuadraticForm.Continuity

/-!
# The Weil index under scaling of the form and of the character

Let `K` be a nonarchimedean local field, `ψ` a nontrivial continuous additive character of `K`
and `Q` a quadratic form in finitely many variables. Replacing `ψ` by the character
`ψ_b(x) = ψ(b x)` has the same effect on the Weil index as scaling the form by `b`:
`γ_{ψ_b}(Q) = γ_ψ(b Q)`. When the polar form of `Q` is nondegenerate, the Gauss integrals of the
unit multiples `t Q` reach their stable values at a common level.

## Main results

* `AddChar.weilIndex_mulShift`: `γ_{ψ_b}(Q) = γ_ψ(b Q)`.
* `AddChar.exists_forall_quadraticGaussIntegral_smul_eq`: the Gauss integrals of the unit multiples
  `t Q` stabilize at a common level.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), I.4, pp. 17–18.
-/

public section

open MeasureTheory Measure Filter Topology ValuativeRel TauCeti
open scoped NNReal

namespace AddChar

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace K] [BorelSpace K] {ψ : AddChar K Circle}

/-- **Shifting the character scales the form.** For `b ≠ 0`, the Weil index of `Q` for the
character `x ↦ ψ (b x)` is the Weil index of `b Q` for `ψ`. -/
theorem weilIndex_mulShift (hψ : Continuous ψ) (h1 : ψ ≠ 1) (b : Kˣ)
    (Q : QuadraticForm K (ι → K)) :
    (ψ.mulShift (b : K)).weilIndex Q = ψ.weilIndex ((b : K) • Q) := by
  have hdet := QuadraticMap.det_toMatrix'_polarBilin_smul (b : K) Q
  have hG (m : ℤ) : (ψ.mulShift (b : K)).quadraticGaussIntegral Q m =
      (√(normalizedAbsoluteValue K (b : K) : ℝ) : ℂ) ^ Fintype.card ι *
        ψ.quadraticGaussIntegral ((b : K) • Q) m := by
    have hμ : (Measure.pi fun _ : ι ↦ (ψ.mulShift (b : K)).selfDualMeasure) =
        (NNReal.sqrt (normalizedAbsoluteValue K (b : K)) ^ Fintype.card ι) •
          Measure.pi fun _ : ι ↦ ψ.selfDualMeasure := by
      simp_rw [selfDualMeasure_mulShift_eq_sqrt_smul (setOf_eq_one_mem_nhds_zero hψ) h1 b]
      rw [Measure.pi_smul, Finset.prod_const, Finset.card_univ]
    rw [quadraticGaussIntegral_def, quadraticGaussIntegral_def, hμ, Measure.restrict_smul,
      integral_smul_nnreal_measure]
    simp [NNReal.smul_def]
  have hiff : (QuadraticMap.polarBilin ((b : K) • Q)).Nondegenerate ↔
      (QuadraticMap.polarBilin Q).Nondegenerate := by
    rw [QuadraticMap.polarBilin_smul]
    exact BilinForm.nondegenerate_smul_iff b.isUnit.isRegular
  by_cases hQ : (QuadraticMap.polarBilin Q).Nondegenerate
  swap
  · rw [weilIndex_eq_zero_of_not_nondegenerate hQ,
      weilIndex_eq_zero_of_not_nondegenerate (mt hiff.mp hQ)]
  have hψb : Continuous (ψ.mulShift (b : K)) := hψ.comp (continuous_const_mul (b : K))
  obtain ⟨m₀, hm₀⟩ := exists_weilIndex_eq hψb
    ((mulShift_unit_eq_one_iff ψ b.isUnit).not.mpr h1) hQ
  obtain ⟨m₁, hm₁⟩ := exists_weilIndex_eq hψ h1 (hiff.mpr hQ)
  rw [hm₀ (min m₀ m₁) (min_le_left _ _), hm₁ (min m₀ m₁) (min_le_right _ _), hG, hdet]
  simp only [map_mul, map_pow, NNRat.cast_mul, NNRat.cast_pow]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_pow (by positivity)]
  push_cast
  ring

/-- **Uniform stabilization over unit multiples.** For a continuous nontrivial `ψ` and a quadratic
form with nondegenerate polar form `B_Q`, there is a level below which the Gauss integrals of all
the unit multiples `t Q`, `|t| = 1`, have their stable values `γ_ψ(t Q) |det B_Q|^{-1/2}`. -/
theorem exists_forall_quadraticGaussIntegral_smul_eq {Q : QuadraticForm K (ι → K)}
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    ∃ m₀ : ℤ, ∀ t : K, valuation K t = 1 → ∀ m ≤ m₀, ψ.quadraticGaussIntegral (t • Q) m =
      ψ.weilIndex (t • Q) * ((√(normalizedAbsoluteValue K
        (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det : ℝ) : ℂ))⁻¹ := by
  -- `Q` maps a small box `M = (P ^ k)^ι` into the conductor ideal of `ψ`.
  obtain ⟨k, -, hk⟩ := (hasBasis_nhds_zero_valuationBox K ι).mem_iff.mp
    ((QuadraticMap.continuous Q).continuousAt.preimage_mem_nhds
      (by rw [QuadraticMap.map_zero]
          exact (hasBasis_nhds_zero_valuation_le_uniformizer_zpow K).mem_of_mem
            (i := -ψ.conductorExponent) trivial))
  obtain ⟨n, hn⟩ := (isCompact_characterAnnihilator_polarBilin hψ h1 hQ
    (isOpen_valuationBox k)).exists_subset_valuationBox
  refine ⟨min n k, fun t ht m hm ↦ ?_⟩
  have ht0 : t ≠ 0 := (valuation K).ne_zero_iff.mp (ht ▸ one_ne_zero)
  have hdet := QuadraticMap.det_toMatrix'_polarBilin_smul t Q
  have habs : normalizedAbsoluteValue K t = 1 := (normalizedAbsoluteValue_eq_one_iff t).mpr ht
  have hQt : (QuadraticMap.polarBilin (t • Q)).Nondegenerate := by
    rw [QuadraticMap.polarBilin_smul]
    exact (BilinForm.nondegenerate_smul_iff (IsRegular.of_ne_zero ht0)).mpr hQ
  have htriv : ∀ x ∈ valuationBox K ι k, ψ ((t • Q) x) = 1 := fun x hx ↦ by
    refine eq_one_of_valuation_le (setOf_eq_one_mem_nhds_zero hψ) h1 ?_
    simpa [ht] using hk hx
  -- `M` is stable under units, so its annihilator is the same for `t Q` as for `Q`.
  have hann : (valuationBox K ι k).characterAnnihilator ψ (QuadraticMap.polarBilin (t • Q)) ≤
      valuationBox K ι m := fun x hx ↦ by
    refine valuationBox_anti (hm.trans (min_le_left _ _)) (hn ?_)
    refine AddSubgroup.mem_characterAnnihilator.mpr fun u hu ↦ ?_
    have hu' : t⁻¹ • u ∈ valuationBox K ι k := by
      simpa [mem_valuationBox, ht] using hu
    simpa [QuadraticMap.polarBilin_smul, ht0] using
      AddSubgroup.mem_characterAnnihilator.mp hx _ hu'
  obtain ⟨m₁, hm₁⟩ := exists_quadraticGaussIntegral_eq_weilIndex_mul hψ h1 hQt
  have h := hm₁ (min m m₁) (min_le_right _ _)
  rw [hdet, map_mul, map_pow, habs, one_pow, one_mul] at h
  rw [← h, quadraticGaussIntegral_def, quadraticGaussIntegral_def, ← coe_valuationBox,
    ← coe_valuationBox]
  exact (QuadraticMap.setIntegral_char_eq_of_le ψ (t • Q) _ (isOpen_valuationBox k).measurableSet
    (isOpen_valuationBox m).measurableSet (isOpen_valuationBox _).measurableSet
    (valuationBox_anti (hm.trans (min_le_right _ _))) (valuationBox_anti (min_le_left _ _)) htriv
    hann ((isOpen_valuationBox k).measure_ne_zero _ ⟨0, zero_mem _⟩)
    (isCompact_valuationBox _).measure_ne_top
    (continuous_subtypeVal.comp (hψ.comp (QuadraticMap.continuous _))).measurable).symm

end AddChar
