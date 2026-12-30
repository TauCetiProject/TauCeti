/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Shift
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Subfamily
import TauCeti.Data.Fin.ValComp
import TauCeti.MeasureTheory.Constructions.UnitInterval.Affine
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Measure.Lebesgue.AffineLine

/-!
# Lower randomization bound for Haar shifts on the line

For every realization of the grid digits, the norm of a sum of distinct shift generations
is bounded by the lower randomized martingale constant times the norm of the same sum
randomized by independent real signs. The input may vary with the generation. The
generator must have a common Haar depth, but its coefficients need no size bound.

The single-cell identity from `TauCeti.Analysis.Fourier.Haar.Grid.Shift` identifies the
outputs with selected martingale differences on the unit interval. Taking the sign norm
first lets us combine the resulting comparisons on all cells with the same constant.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (randomized Haar shifts).
-/

public noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace TauCeti

open _root_.TauCeti.unitInterval

variable {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X] {p : ℝ≥0∞} {A : ℝ≥0} {d : ℕ} {c : ℕ → ℝ} {k : ℝ → ℝ}
  {f : ι → ℝ → X}
  (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
  (hA : UMD.RandomBound X false p A) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
  (hf : ∀ i, LocallyIntegrable (f i) volume)

include hk hA hp hp_top hf

private theorem haarShiftGeneration_lower_on_cell
    {L : ℝ} (hL : 0 < L) (a : ℝ) (q : ℤ) {ℓ : ι → ℕ} (hℓ : Function.Injective ℓ) :
    let G := fun i (t : I) ↦ haarShiftGeneration k (fun y ↦ f i (L / 2 ^ ℓ i * y))
      (a / (L / 2 ^ ℓ i)) ((a + q • L + L * t) / (L / 2 ^ ℓ i))
    eLpNorm (fun t ↦ ∑ i, G i t) p volume ≤ A * eLpNorm (fun t ↦
      eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • G i t) p (uniformOn univ)) p volume := by
  obtain ⟨N, e, rfl⟩ := hℓ.exists_embedding_val_comp_eq
  intro G
  let φ : I → ℝ := fun s ↦ a + q • L + L * (s : ℝ)
  have hg (i) : Integrable (f i ∘ φ) volume := by
    unfold φ
    rw [← memLp_one_iff_integrable, memLp_comp_unitInterval_add_mul_iff hL,
      memLp_one_iff_integrable]
    exact ((hf i).integrableOn_isCompact isCompact_Icc).mono_set Ico_subset_Icc_self
  let v := Function.extend e (fun i ↦ haarCoeff (f i ∘ φ)) 0
  let D := fun j : Fin N ↦ fun t : I ↦ ∑ n ∈ Finset.Ico (2 ^ j.val) (2 ^ (j.val + 1)),
    haarBlockGenerator d (fun m ↦ c (m % 2 ^ d)) (n - 1) t • v j n
  have hd := lpDifferences_sum_Ico_haarBlockGenerator_smul (τ := fun j ↦ 2 ^ j)
    (pow_right_monotone one_le_two) (by positivity) d (fun m ↦ c (m % 2 ^ d)) v p
  have he : ∀ᵐ t : I, ∀ i, G i t = D (e i) t := by
    filter_upwards [unitInterval.ae_coe_lt_one] with t ht i
    simp only [G, D, v, e.injective.extend_apply, Function.comp_apply]
    exact haarShiftGeneration_eq_sum_haarBlockGenerator_smul_haarCoeff_on_cell
      hk hL a q (e i) ht (hg i)
  have h : eLpNorm (fun t ↦ ∑ i, D (e i) t) p volume ≤
      A * rademacherELpNorm (D ∘ e) p volume :=
    hA.le_of_lpDifferences_comp_embedding hd hp hp_top e
  have hm (i) : AEStronglyMeasurable ((D ∘ e) i) volume :=
    ((lpDifferences_iff.mp hd (e i)).2.1).aestronglyMeasurable
  rw [rademacherELpNorm_eq_eLpNorm_eLpNorm _ p volume hm] at h
  refine (eLpNorm_congr_ae ?_).trans_le (h.trans_eq (congrArg ((A : ℝ≥0∞) * ·)
    (eLpNorm_congr_ae ?_)))
  · filter_upwards [he] with t ht
    simp only [ht]
  · filter_upwards [he] with t ht
    simp only [Function.comp_apply, ht]

/-- On any translated grid with a fixed top scale, the lower martingale bound controls the
sum of distinct generations by its independent real-sign randomization. The scale selection
can have gaps and may be listed in any order. -/
theorem eLpNorm_sum_haarShiftGeneration_le_mul_rademacherELpNorm
    {L : ℝ} (hL : 0 < L) (a : ℝ) {ℓ : ι → ℕ} (hℓ : Function.Injective ℓ) :
    let G := fun i x ↦ haarShiftGeneration k (fun y ↦ f i (L / 2 ^ ℓ i * y))
      (a / (L / 2 ^ ℓ i)) (x / (L / 2 ^ ℓ i))
    eLpNorm (fun x ↦ ∑ i, G i x) p volume ≤ A * rademacherELpNorm G p volume := by
  intro G
  have hm (i) : AEStronglyMeasurable (G i) volume := by
    have hg : AEStronglyMeasurable (fun y ↦ f i (L / 2 ^ ℓ i * y)) volume :=
      (hf i).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul volume (by positivity : L / 2 ^ ℓ i ≠ 0))
    have hmap : Measurable (fun x : ℝ ↦ (a / (L / 2 ^ ℓ i), x / (L / 2 ^ ℓ i))) := by
      fun_prop
    have hG := stronglyMeasurable_haarShiftGeneration (measurable_of_eq_sum_haarStep hk) hg
    exact (hG.comp_measurable hmap).aestronglyMeasurable
  rw [rademacherELpNorm_eq_eLpNorm_eLpNorm _ p volume hm, volume_eq_sum_restrict_Ico_add_zsmul a hL]
  refine eLpNorm_sum_measure_le_mul_of_forall_le _ fun q ↦ ?_
  rw [← eLpNorm_comp_unitInterval_add_mul_le_mul_iff hL]
  exact haarShiftGeneration_lower_on_cell hk hA hp hp_top hf hL a q hℓ

/-- On every binary grid at every positive dilation, the deterministic sum of distinct
Haar shift generations costs at most the lower real-sign randomized martingale constant
times its randomized norm. Only local integrability is required of the inputs. -/
theorem eLpNorm_sum_randomHaarShiftGeneration_le_mul_rademacherELpNorm
    {r : ℝ} (hr : 0 < r) (ω : ℤ → Fin 2) {j : ι → ℤ} (hj : Function.Injective j) :
    eLpNorm (fun x ↦ ∑ i, randomHaarShiftGeneration k (f i) r (j i) ω x) p volume ≤
      A * rademacherELpNorm (fun i ↦ randomHaarShiftGeneration k (f i) r (j i) ω) p volume := by
  obtain ⟨T, hT⟩ := (Set.finite_range j).bddAbove
  let ℓ (i : ι) := (T - j i).toNat
  have he (i) : j i = T - ℓ i := by
    have := hT (Set.mem_range_self i)
    unfold ℓ
    omega
  have hℓ : Function.Injective ℓ := fun i l h ↦ hj (by rw [he i, he l, h])
  have heq (i) : randomHaarShiftGeneration k (f i) r (j i) ω =
      fun x ↦ haarShiftGeneration k (fun y ↦ f i ((2 : ℝ) ^ T * r / 2 ^ ℓ i * y))
        (r * randomDyadicOffset ω T / ((2 : ℝ) ^ T * r / 2 ^ ℓ i))
        (x / ((2 : ℝ) ^ T * r / 2 ^ ℓ i)) := by
    rw [he i]
    exact funext (randomHaarShiftGeneration_eq_haarShiftGeneration k (f i) hr ω T (ℓ i))
  simp_rw [heq]
  exact eLpNorm_sum_haarShiftGeneration_le_mul_rademacherELpNorm hk hA hp hp_top hf
    (by positivity) _ hℓ

end TauCeti
