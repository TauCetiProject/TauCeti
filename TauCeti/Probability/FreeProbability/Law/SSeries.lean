/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic
public import TauCeti.Probability.FreeProbability.Cumulant.S.Free
public import TauCeti.Probability.FreeProbability.Cumulant.S.Series
public import TauCeti.Probability.FreeProbability.Law.Cumulant
import TauCeti.Probability.Distributions.MarchenkoPastur.Moments
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# The formal S-series of a measure

For a measure `μ` on `ℝ` with nonzero mean, the **formal S-series** `S_μ` is the formal S-series
`TauCeti.sSeries` of the variable `x` for the moment functional `p ↦ ∫ p dμ` on real polynomials.
Writing `ψ_μ(z) = ∑_{n ≥ 1} m_n(μ) zⁿ` for the reduced moment series, where `m_n(μ) = ∫ xⁿ dμ`,

`S_μ(z) = (1 + z) ψ_μ⁻¹(z) / z`,

where `ψ_μ⁻¹` is the compositional inverse of `ψ_μ`. When `μ` is compactly supported, `ψ_μ` is the
Taylor series at `0` of `z ↦ ∫ z x / (1 - z x) dμ(x)`, and `S_μ` is the Taylor series at `0` of the
S-transform of `μ`. This file treats the formal series only: no convergence is asserted.

For a selfadjoint element `a` of a C⋆-algebra with a state `φ`, the S-series of the law `μ_a` is the
S-series of `a` for `φ`. So, by multiplicativity of S-series on free variables, the S-series of a
product `a b` of free selfadjoint elements with nonzero means is the product `S_{μ_a} S_{μ_b}`.
Freeness also makes the moments of `a b a` those of `a² b`, so the law of `a b a` has S-series
`S_{μ_{a²}} S_{μ_b}`: for `a = p^(1/2)` with `p ≥ 0` this is the multiplicativity
`S_{μ ⊠ ν} = S_μ S_ν` of S-series under free multiplicative convolution.
Among compactly supported probability measures with nonzero mean the S-series determines the
measure. It is computed for point masses, `S_{δ_c} = c⁻¹`, for dilations,
`S_{μ ∘ (c ·)⁻¹} = c⁻¹ S_μ`, and for the Marchenko–Pastur laws, `S_{MP_y}(z) = 1 / (1 + y z)`.

## Main definitions

* `MeasureTheory.Measure.sSeries μ hμ`: the formal S-series `S_μ` of a measure `μ` on `ℝ` with
  nonzero mean.

## Main results

* `MeasureTheory.Measure.sSeries_eq_one_add_X_mul_boxedSSeries`: the moment expression
  `S_μ = (1 + X) · M_μ.boxedSSeries` for the moment series `M_μ = ∑ m_n(μ) Xⁿ`.
* `MeasureTheory.Measure.eq_sSeries_iff`: `X S_μ` is the compositional inverse of the reduced free
  cumulant series `∑_{n ≥ 1} κ_n(μ) Xⁿ`.
* `MeasureTheory.Measure.ext_of_sSeries_eq`: compactly supported probability measures with
  nonzero means and equal S-series are equal.
* `PositiveLinearMap.map_ofReal_sSeries_law`: the S-series of the law `μ_a` is that of `a`.
* `TauCeti.IsFreelyIndependentElements.sSeries_mul_eq_map_sSeries_law_mul`: for free selfadjoint
  `a` and `b`, `S_{ab} = S_{μ_a} S_{μ_b}`.
* `TauCeti.IsFreelyIndependentElements.apply_pow_mul_mul_eq`: for free `a` and `b`,
  `φ ((a b a)ⁿ) = φ ((a² b)ⁿ)`.
* `TauCeti.IsFreelyIndependentElements.sSeries_law_mul_mul`: for free selfadjoint `a` and `b`,
  `S_{μ_{a b a}} = S_{μ_{a²}} S_{μ_b}`.
* `MeasureTheory.Measure.sSeries_dirac`, `MeasureTheory.Measure.sSeries_map_const_mul` and
  `MeasureTheory.Measure.sSeries_marchenkoPastur`: `S_{δ_c} = c⁻¹`,
  `S_{μ ∘ (c ·)⁻¹} = c⁻¹ S_μ` and `S_{MP_y} = (1 + y X)⁻¹`; by
  `TauCeti.Probability.eq_marchenkoPastur_of_sSeries_eq` the last identity characterizes `MP_y`.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 18.
* D. V. Voiculescu, K. J. Dykema, A. Nica, *Free Random Variables*, §3.6.
-/

public section

noncomputable section

open MeasureTheory PowerSeries PositiveLinearMap
open scoped NNReal Polynomial ComplexOrder

namespace MeasureTheory.Measure

variable (μ : Measure ℝ)

/-- The **formal S-series** `S_μ` of a measure `μ` on `ℝ` with nonzero mean: the formal S-series
`TauCeti.sSeries` of the variable `x` for the moment functional `p ↦ ∫ p dμ` on real polynomials,
that is `S_μ(z) = (1 + z) ψ_μ⁻¹(z) / z` for the reduced moment series
`ψ_μ(z) = ∑_{n ≥ 1} (∫ xⁿ dμ) zⁿ` and its compositional inverse `ψ_μ⁻¹`. -/
def sSeries (hμ : ∫ x, x ∂μ ≠ 0) : ℝ⟦X⟧ :=
  TauCeti.sSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) Polynomial.X (by simpa using hμ.isUnit)

theorem sSeries_def (hμ : ∫ x, x ∂μ ≠ 0) :
    μ.sSeries hμ = TauCeti.sSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) Polynomial.X
      (by simpa using hμ.isUnit) := (rfl)

/-- The moment series of `x` for the moment functional of `μ` has the moments of `μ` as
coefficients. -/
private theorem momentSeries_eq_mk :
    TauCeti.momentSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) Polynomial.X =
      PowerSeries.mk fun n => ∫ x, x ^ n ∂μ := by
  ext n
  simp [TauCeti.coeff_momentSeries]

/-- The constant coefficient of the S-series is the inverse of the mean. -/
@[simp]
theorem constantCoeff_sSeries (hμ : ∫ x, x ∂μ ≠ 0) :
    constantCoeff (μ.sSeries hμ) = (∫ x, x ∂μ)⁻¹ := by
  simp [sSeries_def, Ring.inverse_eq_inv']

/-- The S-series of a measure with nonzero mean is a unit of `ℝ⟦X⟧`. -/
theorem isUnit_sSeries (hμ : ∫ x, x ∂μ ≠ 0) : IsUnit (μ.sSeries hμ) :=
  TauCeti.isUnit_sSeries _ _ _

/-- **Moment expression of the S-series.** For a probability measure `μ` with nonzero mean,
`S_μ = (1 + X) · M_μ.boxedSSeries`, where `M_μ = ∑_n m_n(μ) Xⁿ` is the moment series of `μ` and
`X · M_μ.boxedSSeries` is the compositional inverse of `M_μ - 1`. -/
theorem sSeries_eq_one_add_X_mul_boxedSSeries [IsProbabilityMeasure μ] (hμ : ∫ x, x ∂μ ≠ 0) :
    μ.sSeries hμ =
      (1 + X) * (PowerSeries.mk fun n => ∫ x, x ^ n ∂μ).boxedSSeries
        (by simpa using hμ.isUnit) := by
  rw [sSeries_def, TauCeti.sSeries_eq_one_add_X_mul_boxedSSeries_momentSeries (by simp)]
  congr 1
  exact boxedSSeries_congr _ _ fun k _ => by rw [momentSeries_eq_mk]

/-- **Free cumulant characterization of the S-series.** For a probability measure `μ` with nonzero
mean, a series `S` is the S-series of `μ` exactly when `X S` is a right compositional inverse of
the reduced free cumulant series `∑_{n ≥ 1} κ_n(μ) Xⁿ`. -/
theorem eq_sSeries_iff [IsProbabilityMeasure μ] (hμ : ∫ x, x ∂μ ≠ 0) {S : ℝ⟦X⟧} :
    S = μ.sSeries hμ ↔ (PowerSeries.mk (μ.freeCumulant ·) - 1).subst (X * S) = X := by
  have hC : TauCeti.freeCumulantSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) Polynomial.X =
      PowerSeries.mk (μ.freeCumulant ·) := by
    ext n
    rw [coeff_freeCumulantSeries_eq_freeCumulant, coeff_mk]
  rw [sSeries_def, TauCeti.eq_sSeries_iff _ (by simp), hC]

/-- **The S-series determines compactly supported laws.** Two compactly supported probability
measures on `ℝ` with nonzero means and the same S-series are equal. -/
theorem ext_of_sSeries_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support) (hμ₀ : ∫ x, x ∂μ ≠ 0)
    (hν₀ : ∫ x, x ∂ν ≠ 0) (h : μ.sSeries hμ₀ = ν.sSeries hν₀) : μ = ν := by
  rw [sSeries_eq_one_add_X_mul_boxedSSeries, sSeries_eq_one_add_X_mul_boxedSSeries] at h
  -- Cancel the unit `1 + X`, then compare the moment series coefficientwise.
  have hM := eq_of_constantCoeff_eq_of_boxedSSeries_eq _ _ (by simp)
    ((PowerSeries.isUnit_iff_constantCoeff.2 (by simp)).mul_left_cancel h)
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support (hμ.union hν)
    (measure_mono_null (Set.compl_subset_compl.2 Set.subset_union_left) measure_compl_support)
    (measure_mono_null (Set.compl_subset_compl.2 Set.subset_union_right) measure_compl_support)
    fun n => by simpa using congrArg (coeff n) hM

/-- **The S-series of a point mass.** For `c ≠ 0`, `S_{δ_c} = c⁻¹`. -/
@[simp]
theorem sSeries_dirac {c : ℝ} (hc : ∫ x, x ∂(dirac c) ≠ 0) : (dirac c).sSeries hc = C c⁻¹ := by
  have hc' : c ≠ 0 := by simpa using hc
  refine ((eq_sSeries_iff _ hc).2 ?_).symm
  have hC : (PowerSeries.mk ((dirac c).freeCumulant ·) - 1 : ℝ⟦X⟧) = c • X := by
    ext n
    rcases n with _ | _ | n <;> simp [coeff_X]
  have hS : HasSubst (X * C c⁻¹ : ℝ⟦X⟧) := .of_constantCoeff_zero' (by simp)
  rw [hC, subst_smul hS, subst_X hS, smul_eq_C_mul, mul_left_comm, ← map_mul,
    mul_inv_cancel₀ hc', map_one, mul_one]

/-- **The S-series of a dilation.** Dilating a probability measure of nonzero mean by a scalar `c`
for which the dilated measure still has nonzero mean, that is by `c ≠ 0`, divides its S-series by
`c`: `S_{μ ∘ (c ·)⁻¹} = c⁻¹ S_μ`. -/
theorem sSeries_map_const_mul [IsProbabilityMeasure μ] (hμ : ∫ x, x ∂μ ≠ 0) {c : ℝ}
    (hcμ : ∫ x, x ∂(μ.map (c * ·)) ≠ 0) :
    (μ.map (c * ·)).sSeries hcμ = C c⁻¹ * μ.sSeries hμ := by
  have hpow (n : ℕ) : ∫ x, x ^ n ∂(μ.map (c * ·)) = c ^ n * ∫ x, x ^ n ∂μ := by
    rw [integral_map (measurable_const_mul c).aemeasurable (by fun_prop)]
    simp [mul_pow, integral_const_mul]
  have hc : c ≠ 0 := by
    have h1 := hpow 1
    simp only [pow_one] at h1
    exact left_ne_zero_of_mul (h1 ▸ hcμ)
  have hM : (PowerSeries.mk fun n => ∫ x, x ^ n ∂(μ.map (c * ·))) =
      rescale c (PowerSeries.mk fun n => ∫ x, x ^ n ∂μ) := by
    ext n
    simp [hpow, coeff_rescale]
  rw [sSeries_eq_one_add_X_mul_boxedSSeries, sSeries_eq_one_add_X_mul_boxedSSeries,
    boxedSSeries_congr _ (by simpa [coeff_rescale] using hc.isUnit.mul hμ.isUnit)
      fun k _ => congrArg (coeff k) hM,
    boxedSSeries_rescale hc.isUnit, Ring.inverse_eq_inv', smul_eq_C_mul, mul_left_comm]

end MeasureTheory.Measure

namespace PositiveLinearMap

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (φ : A →ₚ[ℂ] ℂ)
  {a : A}

/-- **The S-series of a law is the S-series of its realizations.** For a selfadjoint element `a`
of a C⋆-algebra with a state `φ`, whose law `μ_a` has nonzero mean, the S-series of `μ_a`, with
coefficients taken in `ℂ`, is the S-series of `a` for `φ`. -/
theorem map_ofReal_sSeries_law (hφ : φ 1 = 1) (ha : IsSelfAdjoint a)
    (h : ∫ x, x ∂(law φ a) ≠ 0) :
    ((law φ a).sSeries h).map Complex.ofRealHom = TauCeti.sSeries φ.toLinearMap a
      (by rw [coe_toLinearMap, ← ofReal_integral_id_law φ ha]; exact (by simpa using h)) := by
  have := isProbabilityMeasure_law φ hφ ha
  rw [Measure.sSeries_eq_one_add_X_mul_boxedSSeries, map_mul, map_boxedSSeries,
    TauCeti.sSeries_eq_one_add_X_mul_boxedSSeries_momentSeries (by simpa using hφ)]
  congr 1
  · simp
  · exact boxedSSeries_congr _ _ fun k _ => by
      simp [TauCeti.coeff_momentSeries, ofReal_integral_pow_law φ ha]

end PositiveLinearMap

namespace TauCeti.IsFreelyIndependentElements

/-- **The S-series of a product of free elements.** If `c i` and `c j`, for `i ≠ j`, are
selfadjoint members of a freely independent family for a state `φ` on a C⋆-algebra, and their laws
have nonzero means, then the S-series of `c i * c j` is the product `S_{μ_{c i}} S_{μ_{c j}}` of
the S-series of their laws. -/
theorem sSeries_mul_eq_map_sSeries_law_mul {ι A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A →ₚ[ℂ] ℂ} {c : ι → A}
    (h : IsFreelyIndependentElements φ.toLinearMap c) (hφ : φ 1 = 1) {i j : ι} (hij : i ≠ j)
    (hi : IsSelfAdjoint (c i)) (hj : IsSelfAdjoint (c j)) (hmi : ∫ x, x ∂(law φ (c i)) ≠ 0)
    (hmj : ∫ x, x ∂(law φ (c j)) ≠ 0) :
    sSeries φ.toLinearMap (c i * c j) (h.isUnit_apply_mul_of_ne (by simpa using hφ) hij
      (by rw [coe_toLinearMap, ← ofReal_integral_id_law φ hi]; exact (by simpa using hmi))
      (by rw [coe_toLinearMap, ← ofReal_integral_id_law φ hj]; exact (by simpa using hmj))) =
      ((law φ (c i)).sSeries hmi * (law φ (c j)).sSeries hmj).map Complex.ofRealHom := by
  rw [map_mul, map_ofReal_sSeries_law φ hφ hi hmi, map_ofReal_sSeries_law φ hφ hj hmj]
  exact h.sSeries_mul (by simpa using hφ) hij _ _

/-- **Moments of `a b a` for free `a` and `b`.** If `c` is a freely independent family for a
normalised `φ`, then `φ ((c i * c j * c i) ^ n) = φ ((c i ^ 2 * c j) ^ n)`. No traciality of `φ`
is assumed: freeness makes `φ` tracial on the algebra generated by the family, since it is tracial
on each commutative algebra generated by a single `c k`. -/
theorem apply_pow_mul_mul_eq {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
    {φ : A →ₗ[R] R} {c : ι → A} (h : IsFreelyIndependentElements φ c) (hφ : φ 1 = 1) (i j : ι)
    (n : ℕ) : φ ((c i * c j * c i) ^ n) = φ ((c i ^ 2 * c j) ^ n) := by
  have hmem (k : ι) : c k ∈ ⨆ k, Algebra.adjoin R {c k} :=
    le_iSup (fun k => Algebra.adjoin R {c k}) k (Algebra.self_mem_adjoin_singleton R (c k))
  have htr {x y : A} (hx : x ∈ ⨆ k, Algebra.adjoin R {c k})
      (hy : y ∈ ⨆ k, Algebra.adjoin R {c k}) : φ (x * y) = φ (y * x) :=
    (isFreelyIndependentElements_iff.mp h).apply_mul_comm_of_mem_iSup hφ
      (fun _ _ ha _ hb => congrArg φ (Algebra.commute_of_mem_adjoin_singleton_of_commute hb
        (Algebra.commute_of_mem_adjoin_self ha).symm).eq) hx hy
  -- Cyclic invariance of the moments of a product: `φ ((x y) ^ n) = φ ((y x) ^ n)`.
  have hcyc {x y : A} (hx : x ∈ ⨆ k, Algebra.adjoin R {c k})
      (hy : y ∈ ⨆ k, Algebra.adjoin R {c k}) (n : ℕ) : φ ((x * y) ^ n) = φ ((y * x) ^ n) := by
    rcases n with _ | n
    · simp
    · have hs : SemiconjBy x (y * x) (x * y) := (mul_assoc x y x).symm
      have e : (x * y) ^ (n + 1) = x * ((y * x) ^ n * y) := by
        rw [pow_succ, ← mul_assoc, ← (hs.pow_right n).eq]
        exact mul_assoc _ _ _
      rw [e, htr hx (mul_mem (pow_mem (mul_mem hy hx) n) hy), mul_assoc, ← pow_succ]
  rw [hcyc (mul_mem (hmem i) (hmem j)) (hmem i), ← mul_assoc, sq]

/-- **The mean of `a b a` for free selfadjoint `a` and `b`.** If `c i` and `c j`, for `i ≠ j`, are
selfadjoint members of a freely independent family for a state `φ` on a C⋆-algebra, then the law
of `c i * c j * c i` has mean `∫ x dμ_{c i ^ 2} · ∫ x dμ_{c j}`. -/
theorem integral_id_law_mul_mul {ι A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A →ₚ[ℂ] ℂ} {c : ι → A}
    (h : IsFreelyIndependentElements φ.toLinearMap c) (hφ : φ 1 = 1) {i j : ι} (hij : i ≠ j)
    (hi : IsSelfAdjoint (c i)) (hj : IsSelfAdjoint (c j)) :
    ∫ x, x ∂(law φ (c i * c j * c i)) = (∫ x, x ∂(law φ (c i ^ 2))) * ∫ x, x ∂(law φ (c j)) := by
  have hφ' : φ.toLinearMap 1 = 1 := by simpa using hφ
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_integral_id_law φ (hj.conjugate_self hi), ofReal_integral_id_law φ (hi.pow 2),
    ofReal_integral_id_law φ hj, ← pow_one (c i * c j * c i), ← coe_toLinearMap,
    h.apply_pow_mul_mul_eq hφ' i j 1, pow_one,
    (isFreelyIndependentElements_iff.mp h).apply_mul_of_ne hφ' hij
      (pow_mem (Algebra.self_mem_adjoin_singleton ℂ _) 2) (Algebra.self_mem_adjoin_singleton ℂ _)]

/-- **The S-series of a free multiplicative convolution.** If `c i` and `c j`, for `i ≠ j`, are
selfadjoint members of a freely independent family for a state `φ` on a C⋆-algebra, and the laws
of `c i ^ 2` and `c j` have nonzero means, then
`S_{μ_{c i * c j * c i}} = S_{μ_{c i ^ 2}} S_{μ_{c j}}`. When `c i = a ^ (1 / 2)` for some `a ≥ 0`,
the law of `c i * c j * c i` is the free multiplicative convolution `μ_a ⊠ μ_{c j}`, so this is
the multiplicativity `S_{μ ⊠ ν} = S_μ S_ν` of S-series. -/
theorem sSeries_law_mul_mul {ι A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A →ₚ[ℂ] ℂ} {c : ι → A}
    (h : IsFreelyIndependentElements φ.toLinearMap c) (hφ : φ 1 = 1) {i j : ι} (hij : i ≠ j)
    (hi : IsSelfAdjoint (c i)) (hj : IsSelfAdjoint (c j)) (hmi : ∫ x, x ∂(law φ (c i ^ 2)) ≠ 0)
    (hmj : ∫ x, x ∂(law φ (c j)) ≠ 0) :
    (law φ (c i * c j * c i)).sSeries
        (by rw [h.integral_id_law_mul_mul hφ hij hi hj]; exact mul_ne_zero hmi hmj) =
      (law φ (c i ^ 2)).sSeries hmi * (law φ (c j)).sSeries hmj := by
  have hφ' : φ.toLinearMap 1 = 1 := by simpa using hφ
  apply PowerSeries.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [map_mul, map_ofReal_sSeries_law φ hφ (hj.conjugate_self hi),
    map_ofReal_sSeries_law φ hφ (hi.pow 2), map_ofReal_sSeries_law φ hφ hj,
    ← (isFreelyIndependentElements_iff.mp h).sSeries_mul hφ' hij
      (pow_mem (Algebra.self_mem_adjoin_singleton ℂ _) 2) (Algebra.self_mem_adjoin_singleton ℂ _)]
  exact TauCeti.sSeries_congr _ _ _ (by
    ext n
    simp only [TauCeti.coeff_momentSeries, h.apply_pow_mul_mul_eq hφ' i j n])

end TauCeti.IsFreelyIndependentElements

namespace TauCeti.Probability

/-- **The S-series of the Marchenko–Pastur law.** The law `MP_y`, of mean `1`, has S-series
`S_{MP_y}(z) = 1 / (1 + y z)`. -/
@[simp]
theorem sSeries_marchenkoPastur (y : ℝ≥0) :
    (marchenkoPastur y).sSeries (by simp) = (1 + C (y : ℝ) * X)⁻¹ := by
  rw [Measure.sSeries_eq_one_add_X_mul_boxedSSeries,
    PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  set M : ℝ⟦X⟧ := PowerSeries.mk fun n => ∫ x, x ^ n ∂marchenkoPastur y
  have hM₁ : IsUnit (coeff 1 M) := by simp [M]
  have hM₀ : constantCoeff M = 1 := by simp [M]
  -- The moment recursion `m_{n+1} = y ∑_{i+j=n} m_i m_j + (1 - y) m_n` states that the reduced
  -- moment series `ψ = M - 1` satisfies `ψ = X (1 + ψ) (1 + y ψ)`.
  have hrec : M - C (constantCoeff M) =
      X * ((1 + (M - C (constantCoeff M))) * (1 + (y : ℝ) • (M - C (constantCoeff M)))) := by
    have e : (1 + (M - 1)) * (1 + (y : ℝ) • (M - 1)) =
        M - C (y : ℝ) * M + C (y : ℝ) * (M * M) := by
      rw [smul_eq_C_mul]
      ring
    rw [hM₀, map_one, e]
    ext n
    rcases n with _ | n
    · simp [M]
    · rw [coeff_succ_X_mul]
      simp only [map_sub, map_add, coeff_C_mul]
      simp only [M, coeff_mul, coeff_mk, coeff_one, Nat.succ_ne_zero, ↓reduceIte, sub_zero,
        integral_pow_succ_marchenkoPastur_eq_add y n]
      ring
  -- Substituting the right compositional inverse `X B` of `ψ`, with `B = M.boxedSSeries`, gives
  -- `X = X B (1 + X) (1 + y X)`.
  have hXB : HasSubst (X * M.boxedSSeries hM₁) := .of_constantCoeff_zero' (by simp)
  have key := congrArg (substAlgHom hXB) hrec
  simp only [map_mul, map_add, map_one, map_smul, substAlgHom_X, coe_substAlgHom,
    sub_C_constantCoeff_subst_X_mul_boxedSSeries] at key
  have hB : M.boxedSSeries hM₁ * ((1 + X) * (1 + C (y : ℝ) * X)) = 1 :=
    X_mul_cancel (by rw [mul_one, ← smul_eq_C_mul, ← mul_assoc]; exact key.symm)
  linear_combination hB

/-- **The S-series characterizes the Marchenko–Pastur laws.** A compactly supported probability
measure on `ℝ` with nonzero mean and S-series `1 / (1 + y X)` is `MP_y`. -/
theorem eq_marchenkoPastur_of_sSeries_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (hμ₀ : ∫ x, x ∂μ ≠ 0) {y : ℝ≥0}
    (h : μ.sSeries hμ₀ = (1 + C (y : ℝ) * X)⁻¹) : μ = marchenkoPastur y :=
  Measure.ext_of_sSeries_eq hμ (isCompact_support_marchenkoPastur y) hμ₀ (by simp)
    (h.trans (sSeries_marchenkoPastur y).symm)

end TauCeti.Probability
