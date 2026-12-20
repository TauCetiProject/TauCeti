/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.Independence.Biorthogonal
import TauCeti.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Pairing finite random sums

Biorthogonal scalar coordinates recover the diagonal pairing of vector and dual-vector
tuples. Hölder's inequality bounds this pairing by the two conjugate random moments,
including the exponents one and infinity. For independent centered coefficients with
second absolute moment one, the dual sum uses conjugated coefficients. Its coefficient
law is the conjugate pushforward of the primal law.

These estimates give dual cotype from primal type without assuming completeness or
norm attainment by the dual functionals.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, p. 56, dual cotype inequality.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexConjugate

namespace TauCeti.BiorthogonalAt

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [Fintype ι] [RCLike 𝕜]
  {μ : Measure Ω} {a b : ι → Ω → 𝕜} {r : ℝ≥0∞} [Fact (1 ≤ r)]

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Integrating two finite sums against biorthogonal scalar coordinates recovers their
diagonal dual pairing. The dual sum uses conjugated tests. -/
theorem integral_sum_apply (h : BiorthogonalAt a b r μ)
    (f : ι → StrongDual 𝕜 E) (x : ι → E) :
    (∫ ω, (∑ j, conj (b j ω) • f j) (∑ i, a i ω • x i) ∂μ) = ∑ i, f i (x i) := by
  classical
  have hint (j i : ι) : Integrable
      (fun ω ↦ (a i ω * conj (b j ω)) * f j (x i)) μ :=
    ((h.memLp_left i).integrable_mul (h.memLp_right j).star).mul_const _
  have hexpand (ω : Ω) :
      (∑ j, conj (b j ω) • f j) (∑ i, a i ω • x i) =
        ∑ j, ∑ i, (a i ω * conj (b j ω)) * f j (x i) := by
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [integral_congr_ae (.of_forall hexpand),
    integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hint j i]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun i _ ↦ hint j i]
  simp_rw [integral_mul_const, h.integral_mul_conj]
  simp

end Seminormed

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Hölder's inequality for the diagonal pairing of tuples with biorthogonal random
coordinates, including the moment exponents one and infinity. -/
theorem enorm_sum_apply_le (h : BiorthogonalAt a b r μ)
    (f : ι → StrongDual 𝕜 E) (x : ι → E) :
    ‖∑ i, f i (x i)‖ₑ ≤
      eLpNorm (fun ω ↦ ∑ i, conj (b i ω) • f i) r.conjExponent μ *
        eLpNorm (fun ω ↦ ∑ i, a i ω • x i) r μ := by
  rw [← h.integral_sum_apply f x]
  exact TauCeti.enorm_integral_clm_apply_le

end TauCeti.BiorthogonalAt

namespace MeasureTheory.Measure

variable {ι 𝕜 E : Type*} [Fintype ι] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {r s : ℝ≥0∞}

variable (ν) in
/-- A random sum with the conjugate pushforward law is a sum of conjugated independent
coefficients with the original law, at every moment. -/
theorem lawNorm_map_star (x : ι → E) :
    lawNorm (ν.map star) s x =
      eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, conj (z i) • x i) s (Measure.pi fun _ : ι ↦ ν) := by
  have hm : Measurable (fun z : ι → 𝕜 ↦ fun i ↦ star (z i)) := by fun_prop
  have hsum : Continuous (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) := by fun_prop
  rw [lawNorm_def, ← Measure.pi_map_pi
    (fun _ : ι ↦ (continuous_star.measurable : Measurable (star : 𝕜 → 𝕜)).aemeasurable)]
  simpa only [Function.comp_def, RCLike.star_def] using
    eLpNorm_map_measure hsum.aestronglyMeasurable hm.aemeasurable

/-- Centered independent coefficients of second absolute moment one give a dual pairing
bound with conjugate moments. Conjugation of the coefficient law is required on the dual
side unless the law is conjugation invariant. -/
theorem _root_.MeasureTheory.MemLp.enorm_sum_apply_le_lawNorm_mul [r.HolderConjugate s]
    (hr : MemLp id r ν) (hs : MemLp id s ν)
    (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (f : ι → StrongDual 𝕜 E) (x : ι → E) :
    ‖∑ i, f i (x i)‖ₑ ≤ lawNorm (ν.map star) s f * lawNorm ν r x := by
  classical
  have : Fact (1 ≤ r) := ⟨ENNReal.HolderConjugate.one_le r s⟩
  have hind : iIndepFun (fun i (z : ι → 𝕜) ↦ z i) (Measure.pi fun _ : ι ↦ ν) :=
    iIndepFun_pi (X := fun _ (z : 𝕜) ↦ z) fun _ ↦ aemeasurable_id
  have horth (i j : ι) := TauCeti.integral_mul_star_eq_ite_of_pairwise_indepFun
    (fun _ _ hij ↦ hind.indepFun hij) (fun i ↦ (measurable_pi_apply i).aemeasurable)
    (fun i ↦ (integral_comp_eval (μ := fun _ : ι ↦ ν) (i := i)
      (f := id) aestronglyMeasurable_id).trans hmean)
    (fun i ↦ (integral_comp_eval (μ := fun _ : ι ↦ ν) (i := i)
      (f := fun z : 𝕜 ↦ ‖z‖ ^ 2) (by fun_prop)).trans hsecond) i j
  have hb : TauCeti.BiorthogonalAt (fun i (z : ι → 𝕜) ↦ z i)
      (fun i (z : ι → 𝕜) ↦ z i) r (Measure.pi fun _ : ι ↦ ν) := by
    refine ⟨fun i ↦ hr.comp_measurePreserving (measurePreserving_eval _ i), ?_, ?_, ?_⟩
    · rw [ENNReal.HolderConjugate.conjExponent_eq (p := r) (q := s)]
      exact fun i ↦ hs.comp_measurePreserving (measurePreserving_eval _ i)
    · intro i
      simpa only [RCLike.star_def, ite_true] using horth i i
    · intro i j hij
      simpa only [RCLike.star_def, ite_eq_right hij] using horth i j
  rw [lawNorm_map_star ν, lawNorm_def]
  simpa only [ENNReal.HolderConjugate.conjExponent_eq (p := r) (q := s)] using
    hb.enorm_sum_apply_le f x

end MeasureTheory.Measure
