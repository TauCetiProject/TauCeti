/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous

/-!
# The Fourier transform of a finite sum

Mathlib's `VectorFourier.fourierIntegral_add` splits the transform over a sum of two integrable
functions. This file extends it to finite sums: for a continuous character `e` and a continuous
pairing `L`, the transform of `∑ i ∈ s, g i` is `∑ i ∈ s, 𝓕 (g i)` when every `g i` is integrable.

## Main results

* `VectorFourier.fourierIntegral_finsetSum`: the transform of a finite sum of integrable functions
  is the sum of their transforms.
* `Real.fourierInv_finsetSum`: the inverse transform of a finite sum of
  integrable functions is the sum of their inverse transforms.
* `Finset.fourier_sum_smul_comp_sub_const`: the transform of a finite weighted sum of
  translates factors into a character sum acting on the transform of the original function.
* `Finset.fourierInv_sum_comp_sub_smul_const`: the inverse transform of a finite sum of
  translates times constant vectors is the inverse transform of the original function times a
  trigonometric sum.
-/

public section

open MeasureTheory

namespace VectorFourier

variable {𝕜 V W E : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V] [MeasurableSpace V]
  [AddCommGroup W] [Module 𝕜 W] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [TopologicalSpace V] [BorelSpace V]
  [TopologicalSpace W] {e : AddChar 𝕜 Circle} {μ : Measure V} {L : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜}

/-- The Fourier transform of a finite sum of integrable functions is the sum of their
transforms. -/
theorem fourierIntegral_finsetSum (he : Continuous e)
    (hL : Continuous fun p : V × W ↦ L p.1 p.2) {ι : Type*} (s : Finset ι) {g : ι → V → E}
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    fourierIntegral e μ L (∑ i ∈ s, g i) = ∑ i ∈ s, fourierIntegral e μ L (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext w; simp [fourierIntegral]
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, Integrable (g j) μ := fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, fourierIntegral_add he hL
      (hg i (Finset.mem_insert_self i s)) (integrable_finsetSum' s hs), ih hs]

end VectorFourier

open scoped FourierTransform RealInnerProductSpace

namespace Real

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The inverse Fourier integral of a finite sum of integrable functions is the sum of their
inverse Fourier integrals. -/
theorem fourierInv_finsetSum {ι : Type*} (s : Finset ι) {g : ι → V → E}
    (hg : ∀ i ∈ s, Integrable (g i)) :
    𝓕⁻ (∑ i ∈ s, g i) = ∑ i ∈ s, 𝓕⁻ (g i) :=
  VectorFourier.fourierIntegral_finsetSum (L := -innerₗ V) Real.continuous_fourierChar
    continuous_inner.neg s hg

open Function Set in
/-- For finitely many frequency sets with pairwise null intersections, the inverse transform
of the restriction to their union is the sum of the inverse transforms of the restrictions.
Only the individual restrictions need be integrable. -/
theorem fourierInv_indicator_biUnion {ι : Type*} (s : Finset ι) (S : ι → Set V)
    {g : V → E} (hd : (s : Set ι).Pairwise (AEDisjoint volume on S))
    (hi : ∀ i ∈ s, Integrable ((S i).indicator g)) :
    𝓕⁻ ((⋃ i ∈ s, S i).indicator g) = ∑ i ∈ s, 𝓕⁻ ((S i).indicator g) := by
  rw [← fourierInv_finsetSum s hi]
  refine funext (fourierInv_congr_ae ?_)
  have h : ∀ᵐ ξ, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ξ ∉ S i ∩ S j :=
    (Filter.eventually_all_finset s).2 fun i hi ↦
      (Filter.eventually_all_finset s).2 fun j hj ↦
        ae_all_iff.2 fun hij ↦ measure_eq_zero_iff_ae_notMem.1 (hd hi hj hij).eq
  filter_upwards [h] with ξ hξ
  rw [Finset.sum_apply]
  by_cases hx : ξ ∈ ⋃ i ∈ s, S i
  · rw [indicator_of_mem hx]
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    rw [Finset.sum_eq_single_of_mem i hi, indicator_of_mem hxi]
    exact fun j hj hji ↦ indicator_of_notMem (fun hxj ↦ hξ j hj i hi hji ⟨hxj, hxi⟩) _
  · rw [indicator_of_notMem hx]
    exact (Finset.sum_eq_zero fun i hi ↦
      indicator_of_notMem (fun hxi ↦ hx (mem_iUnion₂.mpr ⟨i, hi, hxi⟩)) _).symm

open Function in
/-- For data supported almost everywhere in pairwise disjoint sets, restricting their sum
to any one set recovers the inverse Fourier transform of the corresponding summand. -/
theorem fourierInv_indicator_sum_of_pairwise_disjoint {ι : Type*} [Fintype ι]
    {B : ι → Set V} (hB : Pairwise (Disjoint on B)) {a : ι → V → E}
    (hs : ∀ i, ∀ᵐ ξ, ξ ∉ B i → a i ξ = 0) (i : ι) (x : V) :
    𝓕⁻ ((B i).indicator (∑ j, a j)) x = 𝓕⁻ (a i) x := by
  refine fourierInv_congr_ae ?_ x
  filter_upwards [ae_all_iff.mpr hs] with ξ hξ
  by_cases hi : ξ ∈ B i
  · rw [Set.indicator_of_mem hi, Finset.sum_apply]
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hji ↦
      hξ j (Set.disjoint_left.mp (hB hji.symm) hi)
  · rw [Set.indicator_of_notMem hi, hξ i hi]

end Real

namespace Finset

/-- The Fourier transform of a finite weighted sum of translates of an integrable function
is the transform of the original function multiplied by the corresponding character sum. -/
theorem fourier_sum_smul_comp_sub_const {ι D F : Type*} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (s : Finset ι) (a : ι → ℂ) (freq : ι → D)
    {g : D → F} (hg : Integrable g) (t : D) :
    𝓕 (∑ j ∈ s, fun x ↦ a j • g (x - freq j)) t =
      (∑ j ∈ s, a j * (Real.fourierChar (-⟪freq j, t⟫) : ℂ)) • 𝓕 g t := by
  have hsum : 𝓕 (∑ j ∈ s, fun x ↦ a j • g (x - freq j)) t =
      ∑ j ∈ s, 𝓕 (fun x ↦ a j • g (x - freq j)) t := by
    have h := VectorFourier.fourierIntegral_finsetSum (μ := volume) (L := innerₗ D)
      Real.continuous_fourierChar
      (by simpa only [innerₗ_apply_apply] using continuous_inner (𝕜 := ℝ)) s
      fun j _ ↦ (hg.smul (a j)).comp_sub_right (freq j)
    -- The function-space instance `Real.instFourierTransform` is the inner-product specialization.
    have hfourier (k : D → F) :
        𝓕 k t = VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ D) k t := rfl
    simpa only [hfourier, Finset.sum_apply, Pi.smul_apply] using congrFun h t
  rw [hsum, Finset.sum_smul]
  refine sum_congr rfl fun j _ ↦ ?_
  calc
    _ = Real.fourierChar (-⟪freq j, t⟫) • 𝓕 (a j • g) t :=
      TauCeti.fourier_comp_sub_const (a j • g) (freq j) t
    _ = _ := by
      rw [Real.fourier_const_smul]
      simp only [Pi.smul_apply, Circle.smul_def, smul_smul, mul_comm]

/-- The inverse Fourier transform of a finite sum of translates of an integrable scalar function
times constant vectors is the inverse transform of the original function times the corresponding
trigonometric sum: `𝓕⁻ (∑ k ∈ s, g (· - b k) • c k) x = 𝓕⁻ g x • ∑ k ∈ s, 𝐞 ⟪b k, x⟫ • c k`. -/
theorem fourierInv_sum_comp_sub_smul_const {ι D F : Type*} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {g : D → ℂ} (hg : Integrable g)
    (s : Finset ι) (b : ι → D) (c : ι → F) :
    𝓕⁻ (∑ k ∈ s, fun ξ ↦ g (ξ - b k) • c k) =
      fun x ↦ 𝓕⁻ g x • ∑ k ∈ s, (Real.fourierChar ⟪b k, x⟫ : ℂ) • c k := by
  rw [Real.fourierInv_finsetSum s fun k _ ↦ (hg.comp_sub_right (b k)).smul_const (c k)]
  ext x
  rw [Finset.sum_apply, Finset.smul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.fourierInv_comp_sub_const (fun ξ ↦ g ξ • c k), TauCeti.fourierInv_smul_const,
    Circle.smul_def, smul_comm]

end Finset
