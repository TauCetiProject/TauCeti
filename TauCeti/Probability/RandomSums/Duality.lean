/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.Independence.Biorthogonal
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Probability.RandomSums.Norm.Orthogonal

/-!
# Pairing finite random sums

Biorthogonal scalar coordinates recover the diagonal pairing of vector and dual-vector
tuples. Hölder's inequality bounds this pairing by the two conjugate random moments,
including the exponents one and infinity. For independent centered coefficients with
second absolute moment one, the dual sum uses conjugated coefficients. Its coefficient
law is the conjugate pushforward of the primal law. In an inner product space the
conjugate-linear Riesz embedding into the dual exchanges the two laws
(`MeasureTheory.Measure.lawNorm_toDualMap`), and at moment two the two laws give the same
random norm for a centred law with finite second moment
(`MeasureTheory.Measure.lawNorm_map_star_two`).

Independent coordinates with a common unit probability law, such as real signs or uniform
complex phases, are their own biorthogonal tests at every exponent, including both endpoints
(`MeasureTheory.Measure.IsUnitLaw.biorthogonalAt_self`). Independent coordinates with a common
standard Gaussian law are their own tests for `1 < p < ∞`
(`MeasureTheory.Measure.IsStandardGaussianLaw.biorthogonalAt_self`); at either endpoint one of
the two exponents is infinite, and a Gaussian coordinate is not essentially bounded.

In particular, for `1 ≤ p` and a Banach target, the finite coordinate operator
`TauCeti.finiteBiorthogonalProjection` with such unit probability law coordinates as their own
tests is a bounded projection onto the finite coefficient sums, the Rademacher projection over
the reals; `TauCeti.BiorthogonalAt.integral_toLp_mul_conj` supplies its biorthogonality
hypothesis.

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

variable (ν) in
/-- The conjugate-linear Riesz embedding of an inner product space into its dual turns a random
sum with coefficient law `ν` into a random sum with the conjugate law, at every moment. -/
theorem lawNorm_toDualMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (x : ι → H) :
    lawNorm ν s (fun i ↦ InnerProductSpace.toDualMap 𝕜 H (x i)) = lawNorm (ν.map star) s x := by
  rw [lawNorm_map_star ν, lawNorm_def]
  have hconj : Continuous (fun z : ι → 𝕜 ↦ ∑ i, conj (z i) • x i) :=
    continuous_finsetSum _ fun i _ ↦
      (RCLike.continuous_conj.comp (continuous_apply i)).smul continuous_const
  have hdual : Continuous
      (fun z : ι → 𝕜 ↦ ∑ i, z i • InnerProductSpace.toDualMap 𝕜 H (x i)) := by fun_prop
  refine eLpNorm_congr_norm_ae hdual.aestronglyMeasurable hconj.aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  have hsum : ∑ i, z i • InnerProductSpace.toDualMap 𝕜 H (x i) =
      InnerProductSpace.toDualMap 𝕜 H (∑ i, conj (z i) • x i) := by
    simp [LinearIsometry.map_smulₛₗ]
  rw [hsum, LinearIsometry.norm_map]

/-- At moment two, a random sum in an inner product space has the same random norm for a
centred coefficient law with finite second moment and for its conjugate pushforward. -/
theorem lawNorm_map_star_two {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (h2 : MemLp id 2 ν) (hmean : ∫ z, z ∂ν = 0) (x : ι → H) :
    lawNorm (ν.map star) 2 x = lawNorm ν 2 x := by
  have hstar : Measurable (star : 𝕜 → 𝕜) := continuous_star.measurable
  have h2' : MemLp id 2 (ν.map star) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hstar.aemeasurable).2 h2.star
  have hmean' : ∫ z, z ∂(ν.map star) = 0 := by
    rw [show (fun z : 𝕜 ↦ z) = id from rfl,
      integral_map hstar.aemeasurable aestronglyMeasurable_id]
    simp only [id_eq, RCLike.star_def]
    rw [integral_conj (f := fun z : 𝕜 ↦ z), hmean, map_zero]
  rw [lawNorm_two_eq h2' hmean', lawNorm_two_eq h2 hmean,
    eLpNorm_map_measure aestronglyMeasurable_id hstar.aemeasurable]
  exact congrArg (· * _) (eLpNorm_star (f := id))

/-- Centered independent coefficients of second absolute moment one give a dual pairing
bound with conjugate moments. Conjugation of the coefficient law is required on the dual
side unless the law is conjugation invariant. -/
theorem _root_.MeasureTheory.MemLp.enorm_sum_apply_le_lawNorm_mul [r.HolderConjugate s]
    (hr : MemLp id r ν) (hs : MemLp id s ν)
    (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (f : ι → StrongDual 𝕜 E) (x : ι → E) :
    ‖∑ i, f i (x i)‖ₑ ≤ lawNorm (ν.map star) s f * lawNorm ν r x := by
  have : Fact (1 ≤ r) := ⟨ENNReal.HolderConjugate.one_le r s⟩
  have hind : iIndepFun (fun i (z : ι → 𝕜) ↦ z i) (Measure.pi fun _ : ι ↦ ν) :=
    iIndepFun_pi (X := fun _ (z : 𝕜) ↦ z) fun _ ↦ aemeasurable_id
  have hb : TauCeti.BiorthogonalAt (fun i (z : ι → 𝕜) ↦ z i)
      (fun i (z : ι → 𝕜) ↦ z i) r (Measure.pi fun _ : ι ↦ ν) :=
    Pairwise.biorthogonalAt_self_of_hasLaw (fun _ _ hij ↦ hind.indepFun hij)
      (fun i ↦ (measurePreserving_eval _ i).hasLaw) hr
      (by rwa [ENNReal.HolderConjugate.conjExponent_eq (p := r) (q := s)]) hmean hsecond
  rw [lawNorm_map_star ν, lawNorm_def]
  simpa only [ENNReal.HolderConjugate.conjExponent_eq (p := r) (q := s)] using
    hb.enorm_sum_apply_le f x

end MeasureTheory.Measure

namespace MeasureTheory.Measure

/-! ### Standard coefficient laws -/

variable {Ω ι 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  {μ : Measure Ω} {ν : Measure 𝕜} {ξ : ι → Ω → 𝕜}

/-- Pairwise independent coordinates with a common unit probability law, such as independent
real signs or uniform complex phases, are their own biorthogonal tests at every exponent,
including both endpoints. -/
theorem IsUnitLaw.biorthogonalAt_self [IsProbabilityMeasure ν] (hν : IsUnitLaw ν)
    (hi : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) μ) (hξ : ∀ i, HasLaw (ξ i) ν μ) (p : ℝ≥0∞) :
    TauCeti.BiorthogonalAt ξ ξ p μ :=
  hi.biorthogonalAt_self_of_hasLaw hξ (hν.memLp_id p) (hν.memLp_id _) hν.integral_id
    hν.integral_norm_sq

/-- Pairwise independent coordinates with a common standard Gaussian law are their own
biorthogonal tests at every exponent strictly between one and infinity. At either endpoint one
of the two exponents is infinite, and a Gaussian coordinate is not essentially bounded. -/
theorem IsStandardGaussianLaw.biorthogonalAt_self (hν : IsStandardGaussianLaw ν)
    (hi : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) μ) (hξ : ∀ i, HasLaw (ξ i) ν μ)
    {p : ℝ≥0∞} (hp₁ : 1 < p) (hp : p ≠ ∞) :
    TauCeti.BiorthogonalAt ξ ξ p μ :=
  hi.biorthogonalAt_self_of_hasLaw hξ (hν.memLp_id hp)
    (hν.memLp_id (ENNReal.conjExponent_ne_top hp₁)) hν.integral_id hν.integral_norm_sq

end MeasureTheory.Measure
