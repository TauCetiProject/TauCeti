/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals over disjoint cells and the dual ball

Let `p, q` be conjugate exponents with `p` finite. Integrating over disjoint cells maps the
closed unit ball of `L^q` onto the closed unit ball of `ℓ^q` weighted by the `p`-th roots of
the cell masses. The cells may be null and need not cover the space.

This identifies tests of an `L^p` simple function against scalar functions with finite
coefficient tests, independently of the chosen partition. The two inclusions use
`TauCeti.norm_toLp_smul_setIntegral_le` and `TauCeti.norm_sum_indicatorConstLp_smul_le`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {α ι E : Type*} [MeasurableSpace α] [Fintype ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure α} {A : ι → Set α} {p q : ℝ≥0∞}

/-- Integrating a sum of indicator classes on one of its disjoint cells recovers the
corresponding value multiplied by the mass of that cell. -/
theorem setIntegral_sum_indicatorConstLp (hA : ∀ i, MeasurableSet (A i))
    (hμ : ∀ i, μ (A i) ≠ ∞) (hd : Pairwise (Function.onFun Disjoint A)) (x : ι → E) (i : ι) :
    ∫ a in A i, (∑ j, indicatorConstLp q (hA j) (hμ j) (x j)) a ∂μ = μ.real (A i) • x i := by
  rw [← setIntegral_const]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (hA i), ae_restrict_of_ae (Lp.coeFn_finsetSum_toLp
    (s := Finset.univ) fun j ↦ memLp_indicator_const q (hA j).nullMeasurableSet (x j)
      (.inr (hμ j)))] with a ha hs
  simp only [indicatorConstLp, hs]
  exact Finset.sum_indicator_apply_of_mem (hd.set_pairwise _) (Finset.mem_univ i) ha
    (fun j _ ↦ x j)

/-- The image of the `L^q` closed unit ball under integration over disjoint cells of finite measure
is the `ℓ^q` closed unit ball scaled coordinatewise by `μ(A i) ^ (1 / p)`, where `p` is the finite
conjugate exponent. This includes `q = ∞`. -/
theorem image_setIntegral_setOf_norm_le_one [ENNReal.HolderConjugate p q] (hp : p ≠ ∞)
    (hA : ∀ i, MeasurableSet (A i)) (hμ : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) :
    (fun f : Lp E q μ ↦ fun i ↦ ∫ a in A i, f a ∂μ) '' {f | ‖f‖ ≤ 1} =
      (fun b : ι → E ↦ fun i ↦ μ.real (A i) ^ p.toReal⁻¹ • b i) ''
        {b | ‖WithLp.toLp q b‖ ≤ 1} := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hp₀ := ENNReal.HolderConjugate.ne_zero p q
  have hpq := ENNReal.inv_toReal_conjExponent (ENNReal.HolderConjugate.one_le q p)
  rw [ENNReal.HolderConjugate.conjExponent_eq (p := q) (q := p)] at hpq
  have hweight (t : ℝ) (i : ι) :
      μ.real (A i) ^ t * ‖(μ.real (A i) ^ t)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Real.norm_of_nonneg (Real.rpow_nonneg measureReal_nonneg _)]
    exact mul_inv_le_one_of_le₀ le_rfl (by positivity)
  apply Set.Subset.antisymm
  · rintro _ ⟨f, hf, rfl⟩
    refine ⟨fun i ↦ (μ.real (A i) ^ p.toReal⁻¹)⁻¹ • ∫ a in A i, f a ∂μ,
      (norm_toLp_smul_setIntegral_le hA hμ hd (c := fun i ↦ (μ.real (A i) ^ p.toReal⁻¹)⁻¹)
        (fun i ↦ by rw [← hpq]; exact hweight _ i) f).trans hf, ?_⟩
    funext i
    by_cases hi : μ (A i) = 0
    · simp [Measure.restrict_eq_zero.mpr hi]
    have hi' := ENNReal.toReal_pos hi (hμ i)
    exact smul_inv_smul₀ (Real.rpow_pos_of_pos hi' _).ne' _
  · rintro _ ⟨b, hb, rfl⟩
    refine ⟨∑ i, indicatorConstLp q (hA i) (hμ i) ((μ.real (A i) ^ q.toReal⁻¹)⁻¹ • b i),
      (norm_sum_indicatorConstLp_smul_le hA hμ hd (hweight q.toReal⁻¹)
        (WithLp.toLp q b)).trans hb, ?_⟩
    funext i
    dsimp only
    rw [setIntegral_sum_indicatorConstLp hA hμ hd, smul_smul]
    by_cases hi : μ.real (A i) = 0
    · simp [hi, (ENNReal.toReal_pos hp₀ hp).ne']
    have hi' : 0 < μ.real (A i) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hi)
    rw [hpq, Real.rpow_sub hi', Real.rpow_one, div_eq_mul_inv]

/-- Pairing a scalar function with a sum of vector-valued indicator classes amounts to
taking the cell integrals as coefficients. Integrability on each cell suffices, even if
the cells overlap. -/
theorem integral_smul_sum_indicatorConstLp {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    (hA : ∀ i, MeasurableSet (A i)) (hμ : ∀ i, μ (A i) ≠ ∞)
    (x : ι → E) {g : α → 𝕜} (hg : ∀ i, IntegrableOn g (A i) μ) :
    ∫ a, g a • (∑ i, indicatorConstLp p (hA i) (hμ i) (x i)) a ∂μ =
      ∑ i, (∫ a in A i, g a ∂μ) • x i := by
  have he : (fun a ↦ g a • (∑ i, indicatorConstLp p (hA i) (hμ i) (x i)) a) =ᵐ[μ]
      fun a ↦ ∑ i, (A i).indicator (fun z ↦ g z • x i) a := by
    filter_upwards [Lp.coeFn_finsetSum_toLp (s := Finset.univ) fun i ↦
      memLp_indicator_const p (hA i).nullMeasurableSet (x i) (.inr (hμ i))] with a hs
    simp only [indicatorConstLp, hs, Finset.smul_sum, Set.indicator_smul_apply]
  rw [integral_congr_ae he, integral_finsetSum _ (fun i _ ↦
    (integrable_indicator_iff (hA i)).mpr ((hg i).smul_const (x i)))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_indicator (hA i), integral_smul_const]

end TauCeti
