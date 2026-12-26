/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.Probability.FreeProbability.Cumulant.S.Series
public import TauCeti.Probability.FreeProbability.Law.Cumulant
public import TauCeti.Probability.Moments.Determinacy
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import TauCeti.Probability.Moments.Basic

/-!
# The formal S-series of a measure

For a measure `μ` on `ℝ` with nonzero mean, the **formal S-series** `S_μ` is the formal S-series
`TauCeti.sSeries` of the variable `x` for the moment functional `p ↦ ∫ p dμ` on real polynomials.
Writing `ψ_μ(z) = ∑_{n ≥ 1} m_n(μ) zⁿ` for the reduced moment series, where `m_n(μ) = ∫ xⁿ dμ`,

`S_μ(z) = (1 + z) ψ_μ⁻¹(z) / z`,

where `ψ_μ⁻¹` is the compositional inverse of `ψ_μ`. The definition only uses the Bochner integrals
`∫ xⁿ dμ`, which are `0` for nonintegrable powers, so `S_μ` has this moment interpretation only when
`μ` has finite moments of all orders. When `μ` is compactly supported, `ψ_μ` is the Taylor series
at `0` of `z ↦ ∫ z x / (1 - z x) dμ(x)`, and `S_μ` is the Taylor series at `0` of the S-transform
of `μ`. This file treats the formal series only: no convergence is asserted. The S-transform, the
value of the S-series, is in `TauCeti.Probability.FreeProbability.Law.S.Transform`.

For an element `a` of a C⋆-algebra with a positive functional `φ`, whose law `μ_a` has nonzero
mean, the S-series of `μ_a` is the S-series of `a` for `φ`. So, when `φ` is a state (`φ 1 = 1`),
multiplicativity of S-series on free variables shows that the S-series of a product `a b` of free
elements whose laws have nonzero means is the product `S_{μ_a} S_{μ_b}`.
For a state, freeness also makes the moments of `a b a` those of `a² b`, so the law of `a b a` has
S-series `S_{μ_{a²}} S_{μ_b}`: for `a = p^(1/2)` with `p ≥ 0` this is the multiplicativity
`S_{μ ⊠ ν} = S_μ S_ν` of S-series under free multiplicative convolution.
Among probability measures with nonzero mean the S-series determines every moment-determinate
measure, for instance every compactly supported one. It is
computed for point masses, `S_{δ_c} = c⁻¹`, and for dilations, `S_{μ ∘ (c ·)⁻¹} = c⁻¹ S_μ`. The
S-series of the Marchenko–Pastur laws is computed in
`TauCeti.Probability.Distributions.MarchenkoPastur.SSeries`.

## Main definitions

* `MeasureTheory.Measure.sSeries μ hμ`: the formal S-series `S_μ` of a measure `μ` on `ℝ` with
  nonzero mean.

## Main results

* `MeasureTheory.Measure.sSeries_eq_one_add_X_mul_boxedSSeries`: the moment expression
  `S_μ = (1 + X) · M_μ.boxedSSeries` for the moment series `M_μ = ∑ m_n(μ) Xⁿ`.
* `MeasureTheory.Measure.eq_sSeries_iff`: `X S_μ` is the compositional inverse of the reduced free
  cumulant series `∑_{n ≥ 1} κ_n(μ) Xⁿ`.
* `MeasureTheory.Measure.ext_of_sSeries_eq`: a measure with nonzero mean, the same total mass
  and the same S-series as a moment-determinate measure `ν` is `ν`.
* `PositiveLinearMap.map_ofReal_sSeries_law`: the S-series of the law `μ_a` is that of `a`.
* `TauCeti.IsFreelyIndependentElements.sSeries_mul_eq_map_sSeries_law_mul`: for `a` and `b` free
  for a state `φ` (`φ 1 = 1`), whose laws have nonzero means, `S_{ab} = S_{μ_a} S_{μ_b}`.
* `TauCeti.IsFreelyIndependentElements.sSeries_law_mul_mul`: for `a` and `b` free for a state `φ`,
  with `a` selfadjoint, `S_{μ_{a b a}} = S_{μ_{a²}} S_{μ_b}`.
* `MeasureTheory.Measure.sSeries_dirac` and `MeasureTheory.Measure.sSeries_map_const_mul`:
  `S_{δ_c} = c⁻¹` and `S_{μ ∘ (c ·)⁻¹} = c⁻¹ S_μ`.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 18.
* D. V. Voiculescu, K. J. Dykema, A. Nica, *Free Random Variables*, §3.6.
-/

public section

noncomputable section

open MeasureTheory PowerSeries PositiveLinearMap
open scoped Polynomial ComplexOrder

namespace MeasureTheory.Measure

variable (μ : Measure ℝ)

/-- The **formal S-series** `S_μ` of a measure `μ` on `ℝ` with nonzero mean: the formal S-series
`TauCeti.sSeries` of the variable `x` for the moment functional `p ↦ ∫ p dμ` on real polynomials,
that is `S_μ(z) = (1 + z) ψ_μ⁻¹(z) / z` for the reduced moment series
`ψ_μ(z) = ∑_{n ≥ 1} (∫ xⁿ dμ) zⁿ` and its compositional inverse `ψ_μ⁻¹`. A nonintegrable power
`xⁿ` contributes the Bochner integral `0`, so this is the S-series of the moments of `μ` only when
`μ` has finite moments of all orders. -/
def sSeries (hμ : ∫ x, x ∂μ ≠ 0) : ℝ⟦X⟧ :=
  TauCeti.sSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) Polynomial.X (by simpa using hμ.isUnit)

theorem sSeries_def (hμ : ∫ x, x ∂μ ≠ 0) :
    μ.sSeries hμ = TauCeti.sSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) Polynomial.X
      (by simpa using hμ.isUnit) := (rfl)

/-- The constant coefficient of the S-series is the inverse of the mean. -/
@[simp]
theorem constantCoeff_sSeries (hμ : ∫ x, x ∂μ ≠ 0) :
    constantCoeff (μ.sSeries hμ) = (∫ x, x ∂μ)⁻¹ := by
  simp [sSeries_def, Ring.inverse_eq_inv']

/-- The S-series of a measure with nonzero mean is a unit of `ℝ⟦X⟧`. -/
@[simp]
theorem isUnit_sSeries (hμ : ∫ x, x ∂μ ≠ 0) : IsUnit (μ.sSeries hμ) :=
  TauCeti.isUnit_sSeries _ _ _

/-- **Moment expression of the S-series.** For a measure `μ` with nonzero mean,
`S_μ = (1 + X) · M_μ.boxedSSeries`, where `M_μ = ∑_n m_n(μ) Xⁿ` is the moment series of `μ` and
`X · M_μ.boxedSSeries` is the compositional inverse of `M_μ - m_0(μ)`. -/
theorem sSeries_eq_one_add_X_mul_boxedSSeries (hμ : ∫ x, x ∂μ ≠ 0) :
    μ.sSeries hμ =
      (1 + X) * (PowerSeries.mk fun n => ∫ x, x ^ n ∂μ).boxedSSeries
        (by simpa using hμ.isUnit) := by
  rw [sSeries_def, TauCeti.sSeries_eq_one_add_X_mul_boxedSSeries_momentSeries]
  congr 1
  exact boxedSSeries_congr _ _ fun k _ => by rw [momentSeries_eq_mk]

/-- **Free cumulant characterization of the S-series.** For a measure `μ` with nonzero mean, a
series `S` is the S-series of `μ` exactly when `X S` is a right compositional inverse of the
reduced free cumulant series `∑_{n ≥ 1} κ_n(μ) Xⁿ`. -/
theorem eq_sSeries_iff (hμ : ∫ x, x ∂μ ≠ 0) {S : ℝ⟦X⟧} :
    S = μ.sSeries hμ ↔ (PowerSeries.mk (μ.freeCumulant ·) - 1).subst (X * S) = X := by
  -- Both sides only involve the moments of positive degree, so we may pass to the moment
  -- functional normalised at degree `0`.
  let φ : ℝ[X] → ℝ := fun p => if p.natDegree = 0 then 1 else ∫ x, p.eval x ∂μ
  have hφ (n : ℕ) (hn : n ≠ 0) : φ (Polynomial.X ^ n) = ∫ x, x ^ n ∂μ := by simp [φ, hn]
  have h1 : IsUnit (φ Polynomial.X) := by simpa [φ] using hμ.isUnit
  have hS : μ.sSeries hμ = TauCeti.sSeries φ Polynomial.X h1 := by
    rw [sSeries_eq_one_add_X_mul_boxedSSeries,
      TauCeti.sSeries_eq_one_add_X_mul_boxedSSeries_momentSeries]
    congr 1
    exact boxedSSeries_congr _ _ fun k hk => by simp [TauCeti.coeff_momentSeries, hφ k hk]
  -- Free cumulants also ignore the moment of degree `0`.
  have hC : TauCeti.freeCumulantSeries φ Polynomial.X = PowerSeries.mk (μ.freeCumulant ·) := by
    rw [TauCeti.freeCumulantSeries_congr _ _ (ψ := fun p : ℝ[X] => ∫ x, p.eval x ∂μ)
      (b := Polynomial.X) fun k hk => by simp [TauCeti.coeff_momentSeries, hφ k hk]]
    ext n
    rw [coeff_mk, coeff_freeCumulantSeries_eq_freeCumulant]
  rw [hS, TauCeti.eq_sSeries_iff _ (by simp [φ]), hC]

/-- **The S-series determines moment-determinate laws.** A measure on `ℝ` with nonzero mean, the
same total mass as a moment-determinate measure `ν`, for instance a compactly supported probability
measure, and the same S-series as `ν`, is `ν`. The S-series only sees the moments of positive
degree, and the total mass supplies the moment of degree `0`. The moments are then those of `ν`,
and in particular finite: a nonintegrable even power would have Bochner integral `0`, whereas the
even moments of `ν` are positive. -/
theorem ext_of_sSeries_eq {μ ν : Measure ℝ} (hν : ν.IsMomentDeterminate)
    (hmass : μ Set.univ = ν Set.univ) (hμ₀ : ∫ x, x ∂μ ≠ 0) (hν₀ : ∫ x, x ∂ν ≠ 0)
    (h : μ.sSeries hμ₀ = ν.sSeries hν₀) : μ = ν := by
  rw [sSeries_eq_one_add_X_mul_boxedSSeries, sSeries_eq_one_add_X_mul_boxedSSeries] at h
  -- Cancel the unit `1 + X`, then compare the moment series coefficientwise.
  have hM := eq_of_constantCoeff_eq_of_boxedSSeries_eq _ _ (by simp [measureReal_def, hmass])
    ((PowerSeries.isUnit_iff_constantCoeff.2 (by simp)).mul_left_cancel h)
  have hmom (n : ℕ) : ∫ x, x ^ n ∂μ = ∫ x, x ^ n ∂ν := by simpa using congrArg (coeff n) hM
  exact hν.eq_of_forall_integral_pow_eq (TauCeti.integrable_pow_of_forall_integral_pow_eq
    hν.integrable_pow (fun h0 => hν₀ (integral_eq_zero_of_ae h0)) hmom) hmom

/-- **The S-series of a point mass.** For `c ≠ 0`, `S_{δ_c} = c⁻¹`. -/
@[simp]
theorem sSeries_dirac {c : ℝ} (hc : ∫ x, x ∂(dirac c) ≠ 0) : (dirac c).sSeries hc = C c⁻¹ := by
  have hc' : IsUnit c := by simpa using hc
  rw [sSeries_def, TauCeti.sSeries_congr _ _ (by simpa using hc') (momentSeries_dirac c),
    TauCeti.sSeries_algebraMap (by simp) c hc', Ring.inverse_eq_inv']

/-- **The S-series of a dilation.** Dilating a measure of nonzero mean by a scalar `c ≠ 0`
divides its S-series by `c`: `S_{μ ∘ (c ·)⁻¹} = c⁻¹ S_μ`. -/
theorem sSeries_map_const_mul (hμ : ∫ x, x ∂μ ≠ 0) {c : ℝ}
    (hc : c ≠ 0) :
    (μ.map (c * ·)).sSeries (by
      simpa using (integral_pow_map_const_mul μ c 1).trans_ne (by simpa using mul_ne_zero hc hμ)) =
      C c⁻¹ * μ.sSeries hμ := by
  have hM : (PowerSeries.mk fun n => ∫ x, x ^ n ∂(μ.map (c * ·))) =
      rescale c (PowerSeries.mk fun n => ∫ x, x ^ n ∂μ) := by
    simp_rw [integral_pow_map_const_mul, rescale_mk]
  rw [sSeries_eq_one_add_X_mul_boxedSSeries, sSeries_eq_one_add_X_mul_boxedSSeries,
    boxedSSeries_congr _ (by simpa [coeff_rescale] using hc.isUnit.mul hμ.isUnit)
      fun k _ => congrArg (coeff k) hM,
    boxedSSeries_rescale hc.isUnit, Ring.inverse_eq_inv', smul_eq_C_mul, mul_left_comm]

end MeasureTheory.Measure

namespace PositiveLinearMap

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (φ : A →ₚ[ℂ] ℂ)
  {a : A}

/-- **The S-series of a law is the S-series of its realizations.** For an element `a` of a
C⋆-algebra with a positive functional `φ`, whose law `μ_a` has nonzero mean (so that `a` is
selfadjoint), the S-series of `μ_a`, with coefficients taken in `ℂ`, is the S-series of `a` for
`φ`. -/
theorem map_ofReal_sSeries_law (h : ∫ x, x ∂(law φ a) ≠ 0) :
    ((law φ a).sSeries h).map Complex.ofRealHom = TauCeti.sSeries φ.toLinearMap a
      (by simpa using isUnit_apply_of_integral_id_law_ne_zero φ h) := by
  rw [Measure.sSeries_eq_one_add_X_mul_boxedSSeries,
    TauCeti.sSeries_eq_one_add_X_mul_boxedSSeries_momentSeries, map_mul, map_boxedSSeries]
  congr 1
  · simp
  · exact boxedSSeries_congr _ _ fun k _ => by
      simp [TauCeti.coeff_momentSeries,
        ofReal_integral_pow_law φ (isSelfAdjoint_of_integral_id_law_ne_zero φ h)]

end PositiveLinearMap

namespace TauCeti.IsFreelyIndependentElements

/-- **The S-series of a product of free elements.** If `c i` and `c j`, for `i ≠ j`, are members
of a freely independent family for a state `φ` on a C⋆-algebra, and their laws have nonzero means
(so that they are selfadjoint), then the S-series of `c i * c j` is the product
`S_{μ_{c i}} S_{μ_{c j}}` of the S-series of their laws. -/
theorem sSeries_mul_eq_map_sSeries_law_mul {ι A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A →ₚ[ℂ] ℂ} {c : ι → A}
    (h : IsFreelyIndependentElements φ.toLinearMap c) (hφ : φ 1 = 1) {i j : ι} (hij : i ≠ j)
    (hmi : ∫ x, x ∂(law φ (c i)) ≠ 0) (hmj : ∫ x, x ∂(law φ (c j)) ≠ 0) :
    sSeries φ.toLinearMap (c i * c j) (h.isUnit_apply_mul_of_ne (by simpa using hφ) hij
      (by simpa using isUnit_apply_of_integral_id_law_ne_zero φ hmi)
      (by simpa using isUnit_apply_of_integral_id_law_ne_zero φ hmj)) =
      ((law φ (c i)).sSeries hmi * (law φ (c j)).sSeries hmj).map Complex.ofRealHom := by
  rw [map_mul, map_ofReal_sSeries_law φ hmi, map_ofReal_sSeries_law φ hmj]
  exact h.sSeries_mul (by simpa using hφ) hij _ _

/-- **The S-series of a free multiplicative convolution.** If `c i` and `c j`, for `i ≠ j`, are
members of a freely independent family for a state `φ` on a C⋆-algebra, `c i` is selfadjoint, and
the laws of `c i ^ 2` and `c j` have nonzero means, then
`S_{μ_{c i * c j * c i}} = S_{μ_{c i ^ 2}} S_{μ_{c j}}`. When `c i = a ^ (1 / 2)` for some `a ≥ 0`,
the law of `c i * c j * c i` is the free multiplicative convolution `μ_a ⊠ μ_{c j}`, so this is
the multiplicativity `S_{μ ⊠ ν} = S_μ S_ν` of S-series. -/
theorem sSeries_law_mul_mul {ι A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A →ₚ[ℂ] ℂ} {c : ι → A}
    (h : IsFreelyIndependentElements φ.toLinearMap c) (hφ : φ 1 = 1) {i j : ι} (hij : i ≠ j)
    (hi : IsSelfAdjoint (c i)) (hmi : ∫ x, x ∂(law φ (c i ^ 2)) ≠ 0)
    (hmj : ∫ x, x ∂(law φ (c j)) ≠ 0) :
    (law φ (c i * c j * c i)).sSeries (by
        rw [h.integral_id_law_mul_mul hφ hij hi (isSelfAdjoint_of_integral_id_law_ne_zero φ hmj)]
        exact mul_ne_zero hmi hmj) =
      (law φ (c i ^ 2)).sSeries hmi * (law φ (c j)).sSeries hmj := by
  have hφ' : φ.toLinearMap 1 = 1 := by simpa using hφ
  apply PowerSeries.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [map_mul, map_ofReal_sSeries_law φ, map_ofReal_sSeries_law φ, map_ofReal_sSeries_law φ,
    ← (isFreelyIndependentElements_iff.mp h).sSeries_mul hφ' hij
      (pow_mem (Algebra.self_mem_adjoin_singleton ℂ _) 2) (Algebra.self_mem_adjoin_singleton ℂ _)]
  exact TauCeti.sSeries_congr _ _ _ (by
    ext n
    simp only [TauCeti.coeff_momentSeries, h.apply_pow_mul_mul_eq hφ' i j n])

end TauCeti.IsFreelyIndependentElements
