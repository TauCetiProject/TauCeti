/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.StrongLaw
public import TauCeti.Probability.Process.BlockAverage.Basic
import TauCeti.Probability.Moments.Sample.Studentized

/-!
# Limit laws for prefix averages

Prefix averages of an integrable observable converge almost surely under pairwise
independence and a common law. Independence and a finite second moment give the
Gaussian limit for the centered averages at square-root scale.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology ENNReal

namespace TauCeti.Probability

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
  {Q : Measure α} {P : Measure Ω} {X : ℕ → Ω → α} {f : α → ℝ}

private theorem aemeasurable_map_of_hasLaw {Y : Ω → α} (hY : HasLaw Y Q P)
    (hf : AEMeasurable f Q) : AEMeasurable f (P.map Y) :=
  hY.map_eq.symm ▸ hf

/-- Prefix averages of an integrable observable of pairwise independent observations
with common law Q converge almost surely to its Q-integral. -/
theorem prefixAverage_strongLaw
    (hX : ∀ i, HasLaw (X i) Q P) (hind : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hf : Integrable f Q) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ prefixAverage (fun i ↦ f ∘ X i) n ω) atTop (𝓝 (∫ x, f x ∂Q)) := by
  have hm (i : ℕ) := aemeasurable_map_of_hasLaw (hX i) hf.aemeasurable
  have ht := strong_law_ae_real (fun i ↦ f ∘ X i) ((hX 0).integrable_comp hf)
    (fun i j hij ↦ (hind hij).comp₀ (hX i).aemeasurable (hX j).aemeasurable (hm i) (hm j))
    (fun i ↦ ((hX i).identDistrib (hX 0)).comp_of_aemeasurable (hm i))
  rw [(hX 0).integral_comp hf.aestronglyMeasurable] at ht
  simpa only [prefixAverage_comp_apply, Function.comp_apply] using ht

/-- For independent observations of common law Q, the centered prefix averages
of a square-integrable observable converge at square-root scale to the centered Gaussian
with its population variance. -/
theorem prefixAverage_clt [IsProbabilityMeasure P]
    (hf : MemLp f 2 Q) (hX : ∀ i, HasLaw (X i) Q P) (hind : iIndepFun X P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √n * (prefixAverage (fun i ↦ f ∘ X i) n ω - ∫ x, f x ∂Q))
      atTop id (fun _ ↦ P) (gaussianReal 0 (variance f Q).toNNReal) := by
  have hm (i : ℕ) := aemeasurable_map_of_hasLaw (hX i) hf.aemeasurable
  have hy : HasLaw id (gaussianReal 0 (variance (f ∘ X 0) P).toNNReal)
      (gaussianReal 0 (variance f Q).toNNReal) := by
    rw [← variance_map (hm 0) (hX 0).aemeasurable, (hX 0).map_eq]
    exact HasLaw.id
  have ht := tendstoInDistribution_sqrt_mul_finiteMean_sub (Z := fun i ↦ f ∘ X i) hy
    ((hX 0).memLp_comp hf) (hind.comp₀ (fun _ ↦ f) (fun i ↦ (hX i).aemeasurable) hm)
    (fun i ↦ ((hX i).identDistrib (hX 0)).comp_of_aemeasurable (hm i))
  rw [(hX 0).integral_comp hf.aestronglyMeasurable] at ht
  simpa only [prefixAverage_apply, Fintype.expect_eq_sum_div_card, finiteMean_eq_inv_smul_sum,
    Fintype.card_fin, smul_eq_mul, div_eq_inv_mul] using ht

end TauCeti.Probability
