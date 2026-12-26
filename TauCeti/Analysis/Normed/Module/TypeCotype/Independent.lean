/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Length
public import TauCeti.Probability.RandomSums.UnitRandomization
public import TauCeti.MeasureTheory.Function.Lp.PiLp

import TauCeti.Analysis.Normed.Module.TypeCotype.Endpoints
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.FiniteSum

/-!
# Optimal type and cotype bounds for independent symmetric summands

The optimal unit-law constants control sums of independent field-symmetric random vectors
at the matching moment, with no change of multiplier. The summands need not have the same
law or finite moments, and one reference summand may have an arbitrary law. The estimates
include the essential-supremum endpoint and empty families, and require no completeness of
the vector space.

The fixed-length estimates use only the number of summands. Taking the uniform constants
gives bounds independent of that number. On the cotype side the optimal constant is assumed
finite, so it is an admissible multiplier in the deterministic test.

The blocks of a random sum cut out by a map `σ` are independent field-symmetric summands. For a
sign-symmetric unimodular law the optimal cotype constant recombines them without a finiteness
assumption: the `ℓ^q` norm of the random norms of the blocks is at most the cotype constant
times the random norm of the whole tuple
(`TauCeti.TypeCotype.eLpNorm_lawNorm_ite_le_cot_mul`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Propositions 7.1.16–7.1.17, pp. 66–68.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

open TauCeti.TypeCotype

variable {𝕜 Ω E ι : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {μ : Measure Ω} {Z : ι → Ω → E} {u : Measure 𝕜} [IsProbabilityMeasure u]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The optimal type constant at the number of summands bounds their sum at the matching
moment. The summand at `j` may have an arbitrary law; the others are field-symmetric.
Individual moments may be infinite. -/
theorem eLpNorm_sum_le_typeAt_mul_of_ne (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (j : ι)
    (hs : ∀ i, i ≠ j → TauCeti.SymmetricLaw 𝕜 (Z i) μ) (hu : ∀ᵐ a ∂u, ‖a‖ = 1) :
    eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ ≤
      typeAt E u p p (Fintype.card ι) *
        eLpNorm (fun i ↦ eLpNorm (Z i) p μ) p Measure.count := by
  have := hi.isProbabilityMeasure
  have hF := TauCeti.aestronglyMeasurable_sum_smul_prod
    (fun i (a : ι → 𝕜) ↦ a i) Z
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable) hZ
    (μ := Measure.pi fun _ : ι ↦ u)
  rw [← hi.eLpNorm_lawNorm_eq_eLpNorm_sum_of_ne hZ j hs hu]
  simp_rw [lawNorm_def]
  rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hF,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF]
  apply TauCeti.eLpNorm_eLpNorm_sum_smul_le_of_type_bound
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable) _ hZ le_rfl le_rfl
  intro x
  simpa only [eLpNorm_count_eq_enorm_toLp, ← ofReal_norm, lawNorm_def] using
    (typeAt_card_le_iff (E := E) (ν := u) (p := p) (s := p)).mp le_rfl x

/-- The uniform type constant bounds sums of independent field-symmetric vectors at the
matching moment, including infinity. The summand at `j` need not be symmetric. -/
theorem eLpNorm_sum_le_tau_mul_of_ne (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (j : ι)
    (hs : ∀ i, i ≠ j → TauCeti.SymmetricLaw 𝕜 (Z i) μ) (hu : ∀ᵐ a ∂u, ‖a‖ = 1) :
    eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ ≤
      tau E u p p * eLpNorm (fun i ↦ eLpNorm (Z i) p μ) p Measure.count :=
  (hi.eLpNorm_sum_le_typeAt_mul_of_ne hZ j hs hu).trans
    (mul_le_mul' (typeAt_le_tau (Fintype.card ι)) le_rfl)

/-- A finite optimal cotype constant at the number of summands bounds their individual
moments by the moment of their sum, including at the essential supremum.
The summand at `j` need not be symmetric. -/
theorem eLpNorm_count_eLpNorm_le_cotypeAt_mul_of_ne (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (j : ι)
    (hs : ∀ i, i ≠ j → TauCeti.SymmetricLaw 𝕜 (Z i) μ) (hu : ∀ᵐ a ∂u, ‖a‖ = 1)
    (hC : cotypeAt E u p p (Fintype.card ι) ≠ ∞) :
    eLpNorm (fun i ↦ eLpNorm (Z i) p μ) p Measure.count ≤
      cotypeAt E u p p (Fintype.card ι) * eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ := by
  have := hi.isProbabilityMeasure
  have hF := TauCeti.aestronglyMeasurable_sum_smul_prod
    (fun i (a : ι → 𝕜) ↦ a i) Z
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable) hZ
    (μ := Measure.pi fun _ : ι ↦ u)
  rw [← hi.eLpNorm_lawNorm_eq_eLpNorm_sum_of_ne hZ j hs hu]
  simp_rw [lawNorm_def]
  rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hF,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF]
  have hm : MemLp id p u :=
    (memLp_top_of_bound aestronglyMeasurable_id 1 (hu.mono fun _ ha ↦ ha.le)).mono_exponent le_top
  apply TauCeti.eLpNorm_count_eLpNorm_le_of_cotype_bound
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable) _ hZ le_rfl le_rfl
  intro x
  simpa only [eLpNorm_count_eq_enorm_toLp, ← ofReal_norm, lawNorm_def] using
    (hm.cotypeAt_card_le_iff hC).mp le_rfl x

/-- A finite uniform cotype constant bounds the individual moments of independent
summands, field-symmetric except possibly at `j`, by the moment of their sum, including infinity. -/
theorem eLpNorm_count_eLpNorm_le_cot_mul_of_ne (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (j : ι)
    (hs : ∀ i, i ≠ j → TauCeti.SymmetricLaw 𝕜 (Z i) μ) (hu : ∀ᵐ a ∂u, ‖a‖ = 1)
    (hC : cot E u p p ≠ ∞) :
    eLpNorm (fun i ↦ eLpNorm (Z i) p μ) p Measure.count ≤
      cot E u p p * eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ :=
  (hi.eLpNorm_count_eLpNorm_le_cotypeAt_mul_of_ne hZ j hs hu
    (ne_top_of_le_ne_top hC (cotypeAt_le_cot (Fintype.card ι)))).trans
      (mul_le_mul' (cotypeAt_le_cot (Fintype.card ι)) le_rfl)

/-- The optimal type constant at the number of summands bounds their sum at the matching
moment. Field symmetry and independence suffice; individual moments may be infinite. -/
theorem eLpNorm_sum_le_typeAt_mul (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, TauCeti.SymmetricLaw 𝕜 (Z i) μ) (hu : ∀ᵐ a ∂u, ‖a‖ = 1) :
    eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ ≤
      typeAt E u p p (Fintype.card ι) *
        eLpNorm (fun i ↦ eLpNorm (Z i) p μ) p Measure.count := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · obtain ⟨j⟩ := hι
    exact hi.eLpNorm_sum_le_typeAt_mul_of_ne hZ j (fun i _ ↦ hs i) hu

/-- The uniform type constant bounds sums of independent field-symmetric vectors at the
matching moment, including infinity. -/
theorem eLpNorm_sum_le_tau_mul (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, TauCeti.SymmetricLaw 𝕜 (Z i) μ) (hu : ∀ᵐ a ∂u, ‖a‖ = 1) :
    eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ ≤
      tau E u p p * eLpNorm (fun i ↦ eLpNorm (Z i) p μ) p Measure.count := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · obtain ⟨j⟩ := hι
    exact hi.eLpNorm_sum_le_tau_mul_of_ne hZ j (fun i _ ↦ hs i) hu

/-- A finite optimal cotype constant at the number of summands bounds their individual
moments by the moment of their sum, including at the essential supremum. -/
theorem eLpNorm_count_eLpNorm_le_cotypeAt_mul (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, TauCeti.SymmetricLaw 𝕜 (Z i) μ) (hu : ∀ᵐ a ∂u, ‖a‖ = 1)
    (hC : cotypeAt E u p p (Fintype.card ι) ≠ ∞) :
    eLpNorm (fun i ↦ eLpNorm (Z i) p μ) p Measure.count ≤
      cotypeAt E u p p (Fintype.card ι) * eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · obtain ⟨j⟩ := hι
    exact hi.eLpNorm_count_eLpNorm_le_cotypeAt_mul_of_ne hZ j (fun i _ ↦ hs i) hu hC

/-- A finite uniform cotype constant bounds the individual moments of independent
field-symmetric summands by the moment of their sum, including infinity. -/
theorem eLpNorm_count_eLpNorm_le_cot_mul (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, TauCeti.SymmetricLaw 𝕜 (Z i) μ) (hu : ∀ᵐ a ∂u, ‖a‖ = 1)
    (hC : cot E u p p ≠ ∞) :
    eLpNorm (fun i ↦ eLpNorm (Z i) p μ) p Measure.count ≤
      cot E u p p * eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · obtain ⟨j⟩ := hι
    exact hi.eLpNorm_count_eLpNorm_le_cot_mul_of_ne hZ j (fun i _ ↦ hs i) hu hC

end ProbabilityTheory.iIndepFun

namespace TauCeti.TypeCotype

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {g u : Measure 𝕜} [IsProbabilityMeasure g] [IsProbabilityMeasure u] [u.IsNegInvariant]
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- Cotype `q` recombines the blocks of a random sum with a field-symmetric coefficient law
`g`. For a sign-symmetric unimodular law `u`, the `ℓ^q` norm of the random norms at moment `q`
of the blocks cut out by `σ` is at most the cotype constant for `u` times the random norm of
the whole tuple. The cotype constant may be infinite. -/
theorem eLpNorm_lawNorm_ite_le_cot_mul (hg : SymmetricLaw 𝕜 id g) (hu : ∀ᵐ z ∂u, ‖z‖ = 1)
    {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (σ : ι → κ) (x : ι → X) :
    eLpNorm (fun j ↦ lawNorm g q (fun i ↦ if σ i = j then x i else 0)) q Measure.count ≤
      cot X u q q * lawNorm g q x := by
  have := Fintype.ofFinite κ
  simp only [lawNorm_ite_eq_eLpNorm_sum_fiber]
  have hpi := eLpNorm_count_eLpNorm_eval_piLp (μ := Measure.pi fun _ : ι ↦ g) (p := q)
    (fun z : ι → 𝕜 ↦ WithLp.toLp q (fun j ↦ ∑ i with σ i = j, z i • x i))
  simp only at hpi
  rw [hpi, lawNorm_eq_eLpNorm_lawNorm_sum_fiber hg hu σ x]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q
    ((PiLp.continuous_toLp q _).comp (by fun_prop)).aestronglyMeasurable
    (.of_forall fun z ↦ by
      rw [eNorm_eq_self, ← ofReal_norm]
      exact ofReal_norm_toLp_le_cot_mul_of_ae_norm_eq_one hu
        (zero_lt_one.trans_le Fact.out).ne' _)

end TauCeti.TypeCotype
