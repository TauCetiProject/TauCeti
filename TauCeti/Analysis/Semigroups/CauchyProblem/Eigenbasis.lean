/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
public import TauCeti.Analysis.Semigroups.Multiplication.Lp.Basic
public import TauCeti.Analysis.Semigroups.Similarity
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Semigroups.Generator.Similarity

/-!
# Semigroup evolution in a basis of generator eigenvectors

A strongly continuous semigroup multiplies each Hilbert basis coefficient by the
exponential of its generator eigenvalue times the elapsed time.
For nonpositive eigenvalues this identifies the semigroup with a multiplication
semigroup and gives its generator domain and positive-time smoothing.
-/

public section

open scoped NNReal

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S : StronglyContinuousSemigroup X} {b : HilbertBasis ι ℝ X} {μ : ι → ℝ}

/-- The semigroup orbit is the sum of the exponentially weighted Hilbert basis components
when the basis vectors are generator eigenvectors. -/
theorem hasSum_apply_of_generator_eq_smul
    (hb : ∀ i, ∃ hi : b i ∈ S.generator.domain, S.generator ⟨b i, hi⟩ = μ i • b i)
    (t : ℝ≥0) (f : X) :
    HasSum (fun i ↦ (Real.exp (μ i * t) * b.repr f i) • b i) (S t f) := by
  let : CompleteSpace X := b.completeSpace
  refine ((S t).hasSum_smul_repr_of_apply_eq_smul b (fun i ↦ Real.exp (μ i * t)) ?_ f).congr ?_
  · intro i
    obtain ⟨hi, hei⟩ := hb i
    exact S.apply_eq_exp_smul_of_generator_eq_smul ⟨b i, hi⟩ hei t
  · intro i
    simp only [smul_smul]

/-- Each Hilbert basis coefficient of a semigroup orbit is multiplied by its
generator eigenvalue exponential. -/
theorem repr_apply_of_generator_eq_smul
    (hb : ∀ i, ∃ hi : b i ∈ S.generator.domain, S.generator ⟨b i, hi⟩ = μ i • b i)
    (t : ℝ≥0) (f : X) (i : ι) :
    b.repr (S t f) i = Real.exp (μ i * t) * b.repr f i := by
  simpa only [HilbertBasis.repr_apply_apply] using
    b.orthonormal.inner_eq_of_hasSum (hasSum_apply_of_generator_eq_smul hb t f) i

section Nonpositive

variable {m : ι → ℝ≥0}

/-- A Hilbert basis of generator eigenvectors with eigenvalues `-m` identifies the
semigroup with multiplication on its square-summable coefficients. -/
theorem eq_similar_ofLpMultiplication_of_generator_eq_smul
    (hb : ∀ i, ∃ hi : b i ∈ S.generator.domain, S.generator ⟨b i, hi⟩ = (-(m i : ℝ)) • b i) :
    S = (ContractionSemigroup.toStronglyContinuousSemigroup
      (ContractionSemigroup.ofLpMultiplication (p := 2) (by norm_num) m)).similar
        b.repr.symm.toContinuousLinearEquiv := by
  apply StronglyContinuousSemigroup.ext
  intro t
  apply ContinuousLinearMap.ext
  intro f
  apply b.repr.injective
  ext i
  rw [repr_apply_of_generator_eq_smul hb, similar_apply_apply]
  simp [neg_mul, mul_comm (m i : ℝ)]

/-- Membership in the generator domain is square summability of the weighted coefficients. -/
theorem mem_domain_iff_memℓp_of_generator_eq_smul
    (hb : ∀ i, ∃ hi : b i ∈ S.generator.domain, S.generator ⟨b i, hi⟩ = (-(m i : ℝ)) • b i)
    (f : X) : f ∈ S.domain ↔ Memℓp (fun i ↦ (m i : ℝ) * b.repr f i) 2 := by
  rw [eq_similar_ofLpMultiplication_of_generator_eq_smul hb, mem_similar_domain_iff]
  simp only [LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_symm]
  exact ContractionSemigroup.ofLpMultiplication_mem_domain_iff (by norm_num) m (b.repr f)

/-- At positive time the semigroup sends every vector into the generator domain. -/
theorem apply_mem_domain_of_generator_eq_smul
    (hb : ∀ i, ∃ hi : b i ∈ S.generator.domain, S.generator ⟨b i, hi⟩ = (-(m i : ℝ)) • b i)
    {t : ℝ≥0} (ht : 0 < t) (f : X) : S t f ∈ S.domain := by
  rw [eq_similar_ofLpMultiplication_of_generator_eq_smul hb, mem_similar_domain_iff,
    similar_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  simp only [LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_symm, ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  exact ContractionSemigroup.ofLpMultiplication_apply_mem_domain (by norm_num) m ht (b.repr f)

end Nonpositive

end TauCeti.Semigroups.StronglyContinuousSemigroup
