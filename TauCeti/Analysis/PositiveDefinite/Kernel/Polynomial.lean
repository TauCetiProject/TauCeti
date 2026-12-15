/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.PositiveDefinite.Kernel.MaximumMeanDiscrepancy

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Polynomial kernels and their maximum mean discrepancy

The *polynomial kernel* of degree `p` and offset `c` on a real inner product space `E` is
`k(x, y) = (c + ⟪x, y⟫) ^ p`. For `c ≥ 0` it is positive semidefinite: `c + ⟪x, y⟫` is the sum
of a constant kernel and the Gram kernel of the identity, and positive semidefinite kernels are
closed under entrywise products (the Schur product theorem).

The quadratic kernel `(c + ⟪x, y⟫) ^ 2` only sees moments up to order two. Its feature map is
integrable for every finite measure with a finite second moment, since `‖Φ x‖ = c + ‖x‖ ^ 2`.
Expanding `(c + ⟪x, y⟫) ^ 2 = c ^ 2 + 2 c ⟪x, y⟫ + ⟪x, y⟫ ^ 2` and writing
`⟪x, y⟫ ^ 2 = ∑ᵢ ∑ⱼ ⟪bᵢ, x⟫ ⟪bⱼ, x⟫ ⟪bᵢ, y⟫ ⟪bⱼ, y⟫` in an orthonormal basis `b`, the squared
maximum mean discrepancy of two finite measures is

`MMD(μ, ν) ^ 2 = c ^ 2 (μ(E) - ν(E)) ^ 2 + 2 c ‖m_μ - m_ν‖ ^ 2 + ‖S_μ - S_ν‖_F ^ 2`,

where `m_μ = ∫ x dμ` is the mean and `S_μ = (∫ ⟪bᵢ, x⟫ ⟪bⱼ, x⟫ dμ)ᵢⱼ` the second-moment matrix.
Consequently two finite measures with the same mass, mean and second moments have the same mean
embedding, and on a nonzero space the quadratic kernel is not characteristic:
its mean embedding does not separate probability measures with integrable feature maps.

## Main definitions

* `TauCeti.polynomialKernel c p x y`: the polynomial kernel `(c + ⟪x, y⟫) ^ p`.

## Main results

* `TauCeti.posSemidef_polynomialKernel`: for `c ≥ 0` the polynomial kernel is positive
  semidefinite.
* `TauCeti.integrable_kolmogorovFeature_polynomialKernel_two`: the feature map of the quadratic
  kernel is integrable for a finite measure with a finite second moment.
* `TauCeti.integral_integral_polynomialKernel_two`: the double integral of the quadratic kernel
  in terms of masses, means and second moments.
* `TauCeti.polynomialKernel_mmd_sq`: the squared MMD of the quadratic kernel is
  `c ^ 2 (μ(E) - ν(E)) ^ 2 + 2 c ‖m_μ - m_ν‖ ^ 2 + ‖S_μ - S_ν‖_F ^ 2`.
* `TauCeti.kernelMeanEmbedding_polynomialKernel_two_eq`: measures with the same mass, mean and
  second moments have the same mean embedding.
* `TauCeti.not_injOn_kernelMeanEmbedding_polynomialKernel_two`: the quadratic kernel on a
  nonzero space is not characteristic.

## References

* B. Schölkopf and A. J. Smola, *Learning with Kernels*, MIT Press, 2002, Proposition 2.1, p. 27
  (the feature map of polynomial kernels).
* A. Gretton, K. M. Borgwardt, M. J. Rasch, B. Schölkopf and A. Smola, *A kernel two-sample test*,
  J. Mach. Learn. Res. 13 (2012), 723--773 (the maximum mean discrepancy).
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti

section Kernel

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **polynomial kernel** `(c + ⟪x, y⟫) ^ p` of degree `p` and offset `c` on a real inner
product space. It is positive semidefinite for `c ≥ 0` (`TauCeti.posSemidef_polynomialKernel`). -/
def polynomialKernel (c : ℝ) (p : ℕ) (x y : E) : ℝ := (c + ⟪x, y⟫_ℝ) ^ p

/-- The defining formula of the polynomial kernel. -/
theorem polynomialKernel_def (c : ℝ) (p : ℕ) (x y : E) :
    polynomialKernel c p x y = (c + ⟪x, y⟫_ℝ) ^ p := (rfl)

/-- The polynomial kernel is symmetric. -/
theorem polynomialKernel_comm (c : ℝ) (p : ℕ) (x y : E) :
    polynomialKernel c p x y = polynomialKernel c p y x := by
  rw [polynomialKernel_def, polynomialKernel_def, real_inner_comm]

/-- On the diagonal the polynomial kernel is `(c + ‖x‖ ^ 2) ^ p`. -/
@[simp]
theorem polynomialKernel_self (c : ℝ) (p : ℕ) (x : E) :
    polynomialKernel c p x x = (c + ‖x‖ ^ 2) ^ p := by
  rw [polynomialKernel_def, real_inner_self_eq_norm_sq]

/-- The polynomial kernel is jointly continuous. -/
theorem continuous_polynomialKernel (c : ℝ) (p : ℕ) :
    Continuous (Function.uncurry (polynomialKernel c p : E → E → ℝ)) := by
  simp only [Function.uncurry_def, polynomialKernel_def]
  fun_prop

/-- **The polynomial kernel is positive semidefinite** for a nonnegative offset `c`: the kernel
`c + ⟪x, y⟫` is a constant kernel plus a Gram kernel, and its powers are positive semidefinite by
the Schur product theorem. -/
theorem posSemidef_polynomialKernel {c : ℝ} (hc : 0 ≤ c) (p : ℕ) :
    Matrix.PosSemidef (polynomialKernel c p : E → E → ℝ) := by
  have hlin : Matrix.PosSemidef (Matrix.of fun x y : E ↦ c + ⟪x, y⟫_ℝ) := by
    refine (congrArg Matrix.PosSemidef ?_).mp
      ((posSemidef_const_of_nonneg hc).add (Matrix.posSemidef_gram ℝ id))
    ext x y
    rfl
  exact hlin.hadamard_pow p

end Kernel

section Moments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {μ ν : Measure E}

/-- The canonical feature map `Φ` of the quadratic kernel `(c + ⟪x, y⟫) ^ 2`, `c ≥ 0`, is
integrable for a finite measure with a finite second moment: `Φ` is continuous and
`‖Φ x‖ = c + ‖x‖ ^ 2`. -/
theorem integrable_kolmogorovFeature_polynomialKernel_two {c : ℝ} (hc : 0 ≤ c)
    [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) :
    Integrable (posSemidef_polynomialKernel (E := E) hc 2).kolmogorovFeature μ := by
  rw [Matrix.PosSemidef.integrable_kolmogorovFeature_iff _
    (((posSemidef_polynomialKernel (E := E) hc 2).continuous_kolmogorovFeature
      (continuous_polynomialKernel c 2)).comp_aestronglyMeasurable hμ.aestronglyMeasurable)]
  have hsqrt (x : E) : √((c + ‖x‖ ^ 2) ^ 2) = c + ‖x‖ ^ 2 := Real.sqrt_sq (by positivity)
  simp only [RCLike.re_to_real, polynomialKernel_self, hsqrt]
  exact (integrable_const c).add
    ((memLp_two_iff_integrable_sq_norm hμ.aestronglyMeasurable).1 hμ)

/-- The integral of the quadratic kernel against `μ` in its first argument, in terms of the mass,
the mean and the second moment `∫ ⟪y, x⟫ ^ 2` of `μ`. -/
private theorem integral_polynomialKernel_two_eq [CompleteSpace E] [IsFiniteMeasure μ] (c : ℝ)
    (hμ : MemLp id 2 μ) (y : E) :
    ∫ x, polynomialKernel c 2 x y ∂μ =
      c ^ 2 * μ.real Set.univ + 2 * c * ⟪∫ x, x ∂μ, y⟫_ℝ + ∫ x, ⟪y, x⟫_ℝ * ⟪y, x⟫_ℝ ∂μ := by
  have hμ1 : Integrable (fun x : E ↦ x) μ := hμ.integrable one_le_two
  have hlin : Integrable (fun x ↦ 2 * c * ⟪y, x⟫_ℝ) μ := (hμ1.const_inner y).const_mul _
  have hquad : Integrable (fun x ↦ ⟪y, x⟫_ℝ * ⟪y, x⟫_ℝ) μ :=
    (hμ.continuousLinearMap_comp (innerSL ℝ y)).integrable_mul
      (hμ.continuousLinearMap_comp (innerSL ℝ y))
  calc ∫ x, polynomialKernel c 2 x y ∂μ
      = ∫ x, (c ^ 2 + 2 * c * ⟪y, x⟫_ℝ + ⟪y, x⟫_ℝ * ⟪y, x⟫_ℝ) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [polynomialKernel_def, real_inner_comm y x]
        ring
    _ = _ := by
        have hconst : Integrable (fun x ↦ c ^ 2 + 2 * c * ⟪y, x⟫_ℝ) μ :=
          (integrable_const _).add hlin
        rw [integral_add hconst hquad,
          integral_add (integrable_const _) hlin, integral_const, integral_const_mul,
          integral_inner hμ1, real_inner_comm (∫ x, x ∂μ) y, smul_eq_mul]
        ring

variable {ι : Type*} [Fintype ι]

/-- The integral of the quadratic kernel against `μ` in its first argument, in terms of the mass,
the mean and the second moments of `μ`. -/
private theorem integral_polynomialKernel_two [IsFiniteMeasure μ] (c : ℝ)
    (b : OrthonormalBasis ι ℝ E) (hμ : MemLp id 2 μ) (y : E) :
    ∫ x, polynomialKernel c 2 x y ∂μ =
      c ^ 2 * μ.real Set.univ + 2 * c * ⟪∫ x, x ∂μ, y⟫_ℝ +
        ∑ i, ∑ j, (∫ x, ⟪b i, x⟫_ℝ * ⟪b j, x⟫_ℝ ∂μ) * (⟪b i, y⟫_ℝ * ⟪b j, y⟫_ℝ) := by
  have : CompleteSpace E := by
    have := b.toBasis.finiteDimensional_of_finite
    exact FiniteDimensional.completeSpace ℝ E
  have hS (i j : ι) : Integrable (fun x ↦ ⟪b i, x⟫_ℝ * ⟪b j, x⟫_ℝ) μ :=
    (hμ.continuousLinearMap_comp (innerSL ℝ (b i))).integrable_mul
      (hμ.continuousLinearMap_comp (innerSL ℝ (b j)))
  -- `⟪y, x⟫ ^ 2 = ∑ᵢ ∑ⱼ ⟪bᵢ, x⟫ ⟪bⱼ, x⟫ ⟪bᵢ, y⟫ ⟪bⱼ, y⟫` by Parseval in the basis `b`.
  have hexp (x : E) : ⟪y, x⟫_ℝ * ⟪y, x⟫_ℝ =
      ∑ i, ∑ j, (⟪b i, y⟫_ℝ * ⟪b j, y⟫_ℝ) * (⟪b i, x⟫_ℝ * ⟪b j, x⟫_ℝ) := by
    rw [real_inner_comm x y, ← b.sum_inner_mul_inner x y, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm x (b i), real_inner_comm x (b j)]
    ring
  rw [integral_polynomialKernel_two_eq c hμ y, integral_congr_ae (ae_of_all _ hexp),
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hS i j).const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hS i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, mul_comm]

/-- **The double integral of the quadratic kernel** `(c + ⟪x, y⟫) ^ 2` against finite measures
`μ` and `ν` with finite second moments is
`c ^ 2 μ(E) ν(E) + 2 c ⟪m_μ, m_ν⟫ + ∑ᵢ ∑ⱼ (S_μ)ᵢⱼ (S_ν)ᵢⱼ`, for the means `m` and the matrices
`S` of second moments in an orthonormal basis `b`. -/
theorem integral_integral_polynomialKernel_two [IsFiniteMeasure μ] [IsFiniteMeasure ν] (c : ℝ)
    (b : OrthonormalBasis ι ℝ E) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    ∫ y, ∫ x, polynomialKernel c 2 x y ∂μ ∂ν =
      c ^ 2 * μ.real Set.univ * ν.real Set.univ + 2 * c * ⟪∫ x, x ∂μ, ∫ x, x ∂ν⟫_ℝ +
        ∑ i, ∑ j, (∫ x, ⟪b i, x⟫_ℝ * ⟪b j, x⟫_ℝ ∂μ) * ∫ x, ⟪b i, x⟫_ℝ * ⟪b j, x⟫_ℝ ∂ν := by
  have : CompleteSpace E := by
    have := b.toBasis.finiteDimensional_of_finite
    exact FiniteDimensional.completeSpace ℝ E
  have hν1 : Integrable (fun x : E ↦ x) ν := hν.integrable one_le_two
  have hS (i j : ι) : Integrable (fun y ↦ ⟪b i, y⟫_ℝ * ⟪b j, y⟫_ℝ) ν :=
    (hν.continuousLinearMap_comp (innerSL ℝ (b i))).integrable_mul
      (hν.continuousLinearMap_comp (innerSL ℝ (b j)))
  have hlin : Integrable (fun y ↦ 2 * c * ⟪∫ x, x ∂μ, y⟫_ℝ) ν :=
    (hν1.const_inner _).const_mul _
  have hquad (i : ι) : Integrable (fun y ↦ ∑ j,
      (∫ x, ⟪b i, x⟫_ℝ * ⟪b j, x⟫_ℝ ∂μ) * (⟪b i, y⟫_ℝ * ⟪b j, y⟫_ℝ)) ν :=
    integrable_finsetSum _ fun j _ ↦ (hS i j).const_mul _
  have hconst : Integrable (fun y ↦ c ^ 2 * μ.real Set.univ + 2 * c * ⟪∫ x, x ∂μ, y⟫_ℝ) ν :=
    (integrable_const _).add hlin
  have hquad' : Integrable (fun y ↦ ∑ i, ∑ j,
      (∫ x, ⟪b i, x⟫_ℝ * ⟪b j, x⟫_ℝ ∂μ) * (⟪b i, y⟫_ℝ * ⟪b j, y⟫_ℝ)) ν :=
    integrable_finsetSum _ fun i _ ↦ hquad i
  simp only [integral_polynomialKernel_two c b hμ]
  rw [integral_add hconst hquad',
    integral_add (integrable_const _) hlin, integral_const, integral_const_mul,
    integral_inner hν1, integral_finsetSum _ fun i _ ↦ hquad i, smul_eq_mul]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hS i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]

/-- **The quadratic kernel sees only moments up to order two.** For finite measures `μ` and `ν`
with finite second moments, the squared maximum mean discrepancy of the kernel
`(c + ⟪x, y⟫) ^ 2`, `c ≥ 0`, is
`c ^ 2 (μ(E) - ν(E)) ^ 2 + 2 c ‖m_μ - m_ν‖ ^ 2 + ‖S_μ - S_ν‖_F ^ 2`, for the means `m` and the
matrices `S` of second moments in an orthonormal basis `b`. For probability measures and `c = 1`
this is `2 ‖m_μ - m_ν‖ ^ 2 + ‖S_μ - S_ν‖_F ^ 2`. -/
theorem polynomialKernel_mmd_sq {c : ℝ} (hc : 0 ≤ c) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (b : OrthonormalBasis ι ℝ E) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    (posSemidef_polynomialKernel (E := E) hc 2).mmd μ ν ^ 2 =
      c ^ 2 * (μ.real Set.univ - ν.real Set.univ) ^ 2 +
        2 * c * ‖∫ x, x ∂μ - ∫ x, x ∂ν‖ ^ 2 +
        ∑ i, ∑ j, (∫ x, ⟪b i, x⟫_ℝ * ⟪b j, x⟫_ℝ ∂μ - ∫ x, ⟪b i, x⟫_ℝ * ⟪b j, x⟫_ℝ ∂ν) ^ 2 := by
  rw [Matrix.PosSemidef.mmd_def, Matrix.PosSemidef.norm_kernelMeanEmbedding_sub_sq _
      (integrable_kolmogorovFeature_polynomialKernel_two hc hμ)
      (integrable_kolmogorovFeature_polynomialKernel_two hc hν),
    integral_integral_polynomialKernel_two c b hμ hμ,
    integral_integral_polynomialKernel_two c b hμ hν,
    integral_integral_polynomialKernel_two c b hν hν, norm_sub_sq_real,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have hsq (s t : ℝ) : (s - t) ^ 2 = s * s - 2 * (s * t) + t * t := by ring
  simp only [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- **Measures with the same moments up to order two have the same mean embedding** for the
quadratic kernel `(c + ⟪x, y⟫) ^ 2`, `c ≥ 0`, on a real Hilbert space: finite measures with the
same total mass, the same mean and the same second moments `∫ ⟪v, x⟫ ⟪w, x⟫`. -/
theorem kernelMeanEmbedding_polynomialKernel_two_eq [CompleteSpace E] {c : ℝ} (hc : 0 ≤ c)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    (hmass : μ Set.univ = ν Set.univ) (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν)
    (hsecond : ∀ v w : E, ∫ x, ⟪v, x⟫_ℝ * ⟪w, x⟫_ℝ ∂μ = ∫ x, ⟪v, x⟫_ℝ * ⟪w, x⟫_ℝ ∂ν) :
    (posSemidef_polynomialKernel (E := E) hc 2).kernelMeanEmbedding μ =
      (posSemidef_polynomialKernel (E := E) hc 2).kernelMeanEmbedding ν := by
  set hk := posSemidef_polynomialKernel (E := E) hc 2
  have hμΦ := integrable_kolmogorovFeature_polynomialKernel_two hc hμ
  have hνΦ := integrable_kolmogorovFeature_polynomialKernel_two hc hν
  -- The witness function `x ↦ ∫ k x y dμ - ∫ k x y dν` vanishes identically.
  have hw (x : E) :
      ⟪hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν, hk.kolmogorovFeature x⟫_ℝ = 0 := by
    rw [real_inner_comm, hk.inner_kolmogorovFeature_kernelMeanEmbedding_sub hμΦ hνΦ]
    simp_rw [polynomialKernel_comm c 2 x]
    rw [integral_polynomialKernel_two_eq c hμ x, integral_polynomialKernel_two_eq c hν x,
      measureReal_def, measureReal_def, hmass, hmean, hsecond, sub_self]
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ),
    ← hk.integral_inner_sub_integral_inner hμΦ hνΦ]
  simp [hw]

/-- **The quadratic kernel is not characteristic.** On a nonzero real inner product space, the
mean embedding of the kernel `(c + ⟪x, y⟫) ^ 2`, `c ≥ 0`, is not injective on the probability
measures whose feature map is integrable: for `x ≠ 0`, the laws `(δ_x + δ_{-x}) / 2` and
`(δ_{2x} + δ_{-2x}) / 8 + 3 δ_0 / 4` are distinct but share their mean `0` and their second
moments. -/
theorem not_injOn_kernelMeanEmbedding_polynomialKernel_two [Nontrivial E]
    [MeasurableSingletonClass E] {c : ℝ} (hc : 0 ≤ c) :
    ¬ Set.InjOn (posSemidef_polynomialKernel (E := E) hc 2).kernelMeanEmbedding
      {μ : Measure E | IsProbabilityMeasure μ ∧
        Integrable (posSemidef_polynomialKernel (E := E) hc 2).kolmogorovFeature μ} := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  set μ : Measure E := (2⁻¹ : ENNReal) • (Measure.dirac x + Measure.dirac (-x)) with hμdef
  set ν : Measure E := (8⁻¹ : ENNReal) • (Measure.dirac ((2 : ℝ) • x) +
    Measure.dirac (-((2 : ℝ) • x)) + (6 : ENNReal) • Measure.dirac 0) with hνdef
  have hμprob : IsProbabilityMeasure μ := ⟨by
    simp only [hμdef, smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  have hνprob : IsProbabilityMeasure ν := ⟨by
    simp only [hνdef, smul_apply, add_apply, measure_univ, smul_eq_mul, mul_one]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top⟩
  have hdirac (a : E) : MemLp id 2 (Measure.dirac a) := memLp_dirac eNorm_lt_top
  have hμL : MemLp id 2 μ :=
    ((hdirac x).add_measure (hdirac (-x))).smul_measure (by simp)
  have hνL : MemLp id 2 ν :=
    (((hdirac _).add_measure (hdirac _)).add_measure
      ((hdirac 0).smul_measure (by simp))).smul_measure (by simp)
  -- Integrals against `μ` and `ν` are finite weighted sums of point values.
  have hμint (f : E → ℝ) : ∫ y, f y ∂μ = 2⁻¹ * (f x + f (-x)) := by
    rw [hμdef, integral_smul_measure, integral_add_measure (integrable_dirac eNorm_lt_top)
      (integrable_dirac eNorm_lt_top), integral_dirac, integral_dirac]
    simp
  have hνint (f : E → ℝ) :
      ∫ y, f y ∂ν = 8⁻¹ * (f ((2 : ℝ) • x) + f (-((2 : ℝ) • x)) + 6 * f 0) := by
    rw [hνdef, integral_smul_measure, integral_add_measure
      ((integrable_dirac eNorm_lt_top).add_measure (integrable_dirac eNorm_lt_top))
      ((integrable_dirac eNorm_lt_top).smul_measure (by simp)),
      integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
      integral_smul_measure, integral_dirac, integral_dirac, integral_dirac]
    simp
  have hμΦ := integrable_kolmogorovFeature_polynomialKernel_two hc hμL
  have hνΦ := integrable_kolmogorovFeature_polynomialKernel_two hc hνL
  intro hinj
  -- The squared MMD is a finite weighted sum of kernel values, which vanishes.
  have heq := hinj ⟨hμprob, hμΦ⟩ ⟨hνprob, hνΦ⟩ <| by
    rw [← sub_eq_zero, ← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero,
      Matrix.PosSemidef.norm_kernelMeanEmbedding_sub_sq _ hμΦ hνΦ]
    simp only [hμint, hνint, polynomialKernel_def, inner_neg_left, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right, inner_zero_left, inner_zero_right]
    ring
  have h0 := congrArg (fun m : Measure E ↦ m {0}) heq
  simp only [hμdef, hνdef, smul_apply, add_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_singleton (0 : E))] at h0
  simp [hx] at h0

end Moments

end TauCeti
