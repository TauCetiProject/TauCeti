/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Norm
public import TauCeti.Analysis.Fourier.Multiplier.Extension
public import TauCeti.MeasureTheory.Function.L1Space.TensorExtension
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Scalar Fourier multipliers on Bochner L¹

A scalar symbol has the same L¹ multiplier norm on every nonzero complex Banach fibre
as on the scalars. The upper bound uses the projective tensor extension of scalar L¹
operators; scalar tests identify its action on the full inverse Fourier core. Testing
on one fixed nonzero vector gives the reverse bound, at every exponent.

This reduction allows scalar representation theorems for translation-invariant L¹
operators to be used for scalar-symbol multipliers on arbitrary Banach spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 2.1.3 and Sections 5.2–5.3.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {m : V → ℂ}

namespace ContinuousLinearMap

/-- The projective tensor extension of a scalar L¹ multiplier acts on every integrable
frequency datum by the same scalar symbol. -/
theorem lpOneTensorExtension_fourierInv
    (T : Lp ℂ 1 (volume : Measure V) →L[ℂ] Lp ℂ 1 (volume : Measure V))
    (hT : ∀ (a : V → ℂ) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) 1 volume),
      (T (hap.toLp (𝓕⁻ a)) : V → ℂ) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ * a ξ))
    {a : V → X} (ha : Integrable a) (hap : MemLp (𝓕⁻ a) 1 volume)
    (hma : Integrable (fun ξ ↦ m ξ • a ξ)) :
    (T.lpOneTensorExtension X (hap.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ m ξ • a ξ) := by
  let F := T.lpOneTensorExtension X (hap.toLp (𝓕⁻ a))
  have hscalar (l : StrongDual ℂ X) :
      (fun x ↦ l (F x)) =ᵐ[volume] fun x ↦ l (𝓕⁻ (fun ξ ↦ m ξ • a ξ) x) := by
    have hinv := funext (l.fourierInv_comp ha)
    have hmem : MemLp (𝓕⁻ (fun ξ ↦ l (a ξ))) 1 volume := by
      rw [hinv]
      exact l.comp_memLp' hap
    have hinput : l.compLp (hap.toLp (𝓕⁻ a)) =
        hmem.toLp (𝓕⁻ (fun ξ ↦ l (a ξ))) := by
      apply Lp.ext
      filter_upwards [l.coeFn_compLp (hap.toLp (𝓕⁻ a)), hap.coeFn_toLp,
        hmem.coeFn_toLp] with x hx hy hz
      rw [hx, hy, hz, l.fourierInv_comp ha]
    have hscalarT : T.lpOneTensorExtension ℂ = T := by
      symm
      apply (T.eq_lpOneTensorExtension_iff T).2
      intro f z
      have hspan : toSpanSingleton ℂ z = z • ContinuousLinearMap.id ℂ ℂ := by
        ext
        simp [mul_comm]
      simp [hspan, smul_compLp]
    have hcomm : l.compLp F = T (hmem.toLp (𝓕⁻ (fun ξ ↦ l (a ξ)))) := by
      simpa only [comp_apply, compLpL_apply, hscalarT, hinput] using
        congrArg (fun U : Lp X 1 (volume : Measure V) →L[ℂ]
          Lp ℂ 1 (volume : Measure V) ↦ U (hap.toLp (𝓕⁻ a)))
          (T.compLpL_comp_lpOneTensorExtension l)
    have hcore := hT (fun ξ ↦ l (a ξ)) (l.integrable_comp ha) hmem
    filter_upwards [l.coeFn_compLp F, hcore] with x hx hy
    rw [← hx, hcomm, hy, ← l.fourierInv_comp hma]
    simp only [map_smul, smul_eq_mul]
  obtain ⟨s, hs, hFs⟩ :=
    ((Lp.aestronglyMeasurable F).sub
      hma.continuous_fourierInv.aestronglyMeasurable).isSeparable_ae_range
  have hz := ae_eq_zero_of_forall_dual_of_isSeparable ℂ hs (fun l ↦ ?_) hFs
  · filter_upwards [hz] with x hx
    exact sub_eq_zero.mp hx
  · filter_upwards [hscalar l] with x hx
    simp only [Pi.sub_apply, map_sub, hx, sub_self, Pi.zero_apply]

end ContinuousLinearMap

namespace TauCeti

variable {p : ℝ≥0∞} {C : ℝ≥0}

/-- A scalar L¹ Fourier multiplier extends to every complex Banach fibre without
increasing its bound, including the zero fibre. -/
theorem FourierMultiplierBound.bochner_one
    (h : FourierMultiplierBound 1 (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ ℂ) C) :
    FourierMultiplierBound 1 (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) C := by
  obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp h.isFourierSymbol).1
  have hm : AEStronglyMeasurable m volume := by
    simpa using (isFourierSymbol_iff.mp h.isFourierSymbol).2 1
  have hb : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ B := by
    simpa only [norm_smul, ContinuousLinearMap.norm_id, mul_one] using hB
  have hsym : IsFourierSymbol volume (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) := by
    refine isFourierSymbol_iff.mpr ⟨⟨max B 0, ?_⟩, fun x ↦ ?_⟩
    · filter_upwards [hb] with ξ hξ
      calc
        ‖m ξ • ContinuousLinearMap.id ℂ X‖ ≤ ‖m ξ‖ * 1 := by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
        _ ≤ max B 0 := by simpa only [mul_one] using hξ.trans (le_max_left B 0)
    · simpa using hm.smul_const x
  obtain ⟨T, hnorm, hT, _⟩ := exists_fourierMultiplier_extension ENNReal.one_ne_top
    (fun _ ha _ ↦ h.isFourierSymbol.integrable_apply ha)
    (fun _ ha hap ↦ (h.memLp_and_eLpNorm_le ha hap).2)
  refine ⟨hsym, fun {a} ha hap ↦ ?_⟩
  have hma := hsym.integrable_apply ha
  have heq := T.lpOneTensorExtension_fourierInv (by simpa using hT) ha hap (by simpa using hma)
  have hmem := (memLp_congr_ae heq).mp
    (Lp.memLp (T.lpOneTensorExtension X (hap.toLp (𝓕⁻ a))))
  refine ⟨by simpa using hmem, ?_⟩
  have hle : ‖T.lpOneTensorExtension X (hap.toLp (𝓕⁻ a))‖ₑ ≤
      (C : ℝ≥0∞) * ‖hap.toLp (𝓕⁻ a)‖ₑ := by
    exact ((T.lpOneTensorExtension X).le_opENorm _).trans (by
      gcongr
      exact_mod_cast (T.norm_lpOneTensorExtension_le (X := X)).trans hnorm)
  simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
    Lp.eNorm_def, eLpNorm_congr_ae heq, eLpNorm_congr_ae hap.coeFn_toLp] using hle

/-- Testing a scalar-symbol multiplier on a fixed unit vector gives the scalar
multiplier bound, at every exponent, provided the Banach fibre is nonzero. -/
theorem FourierMultiplierBound.scalar_of_bochner [Nontrivial X]
    (h : FourierMultiplierBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) C) :
    FourierMultiplierBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ ℂ) C := by
  obtain ⟨x, hx⟩ := exists_norm_eq X (zero_le_one : (0 : ℝ) ≤ 1)
  have hx0 : x ≠ 0 := by intro hzero; simp [hzero] at hx
  have hm : AEStronglyMeasurable m volume := by
    apply (aestronglyMeasurable_smul_const_iff hx0).mp
    simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] using
      (isFourierSymbol_iff.mp h.isFourierSymbol).2 x
  have hsym : IsFourierSymbol volume (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ ℂ) := by
    obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp h.isFourierSymbol).1
    refine isFourierSymbol_iff.mpr ⟨⟨B, ?_⟩, fun z ↦ ?_⟩
    · simpa only [norm_smul, ContinuousLinearMap.norm_id, mul_one] using hB
    · simpa using hm.smul_const z
  have hinv (a : V → ℂ) (ha : Integrable a) :
      𝓕⁻ (fun ξ ↦ a ξ • x) = fun z ↦ 𝓕⁻ a z • x :=
    funext ((ContinuousLinearMap.toSpanSingleton ℂ x).fourierInv_comp ha)
  have hxn : ‖x‖ₑ = 1 := by
    rw [← ofReal_norm, hx, ENNReal.ofReal_one]
  refine ⟨hsym, fun {a} ha hap ↦ ?_⟩
  have hma := hsym.integrable_apply ha
  have hamp : MemLp (𝓕⁻ (fun ξ ↦ a ξ • x)) p volume := by
    rw [hinv a ha]
    exact (ContinuousLinearMap.toSpanSingleton ℂ x).comp_memLp' hap
  obtain ⟨hout, hle⟩ := h.memLp_and_eLpNorm_le (ha.smul_const x) hamp
  have heq : (fun ξ ↦ (m ξ • ContinuousLinearMap.id ℂ X) (a ξ • x)) =
      fun ξ ↦ ((m ξ • ContinuousLinearMap.id ℂ ℂ) (a ξ)) • x := by
    ext ξ
    simp [smul_smul, mul_comm]
  rw [heq, hinv _ hma] at hout hle
  rw [hinv a ha, eLpNorm_smul_const, eLpNorm_smul_const, hxn, mul_one, mul_one] at hle
  exact ⟨hout.congr_norm hma.continuous_fourierInv.aestronglyMeasurable
    (.of_forall fun z ↦ by simp [norm_smul, hx]), hle⟩

/-- A scalar symbol has exactly the same admissible L¹ multiplier bounds on every
nonzero complex Banach fibre as on the scalars. -/
theorem fourierMultiplierBound_one_scalar_iff [Nontrivial X] :
    FourierMultiplierBound 1 (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) C ↔
      FourierMultiplierBound 1 (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ ℂ) C :=
  ⟨FourierMultiplierBound.scalar_of_bochner, FourierMultiplierBound.bochner_one⟩

/-- The L¹ multiplier norm of a scalar symbol is independent of the nonzero complex
Banach fibre. This includes symbols admitting no finite multiplier bound. -/
theorem fourierMultiplierNorm_one_scalar [Nontrivial X] :
    fourierMultiplierNorm 1 (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) =
      fourierMultiplierNorm 1 (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ ℂ) := by
  apply le_antisymm
  · exact le_fourierMultiplierNorm_iff.mpr fun C h ↦ h.bochner_one.norm_le
  · exact le_fourierMultiplierNorm_iff.mpr fun C h ↦ h.scalar_of_bochner.norm_le

end TauCeti
