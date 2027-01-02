/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.PositiveDefinite.Kernel.MMD.Statistic
public import TauCeti.LinearAlgebra.Matrix.Centering

/-!
# The Hilbert–Schmidt independence criterion

For positive-definite kernels `k` on `X` and `l` on `Y`, the product kernel
`(x, y), (x', y') ↦ k(x, x') l(y, y')` is the Kronecker product `k ⊗ₖ l`, which is positive
semidefinite on arbitrary index types by Mathlib's `Matrix.PosSemidef.kronecker`. The
*Hilbert–Schmidt independence criterion* of a measure `ρ` on `X × Y` is the squared maximum mean
discrepancy, for the product kernel, between `ρ` and the product `ρ_X ⊗ ρ_Y` of its marginals.
It vanishes when `ρ` is the product of its marginals.

Gretton et al. define HSIC as the squared Hilbert–Schmidt norm of the cross-covariance operator;
for the product kernel this equals the squared MMD above, and this file takes the MMD form as the
definition. For the empirical law of `n` pairs `zᵢ = (xᵢ, yᵢ)` on spaces with measurable
singletons, HSIC is the Gram-matrix statistic `n⁻² tr(K H L H)`, where `Kᵢⱼ = k(xᵢ, xⱼ)`,
`Lᵢⱼ = l(yᵢ, yⱼ)` and `H` is the centering matrix. This is the value at the empirical law (a
V-statistic); the empirical estimator of Gretton et al. normalizes `tr(K H L H)` by `(n - 1)⁻²`
instead. Without measurable singletons the statement fails: for the trivial σ-algebras on
`X = Y = Bool`, every measure on `X × Y` is determined by its total mass, so the empirical law of
`(0, 0), (1, 1)` equals the product of its marginals and its HSIC is `0`, while for `k = l = δ`
the statistic is `1/4`.

## Main definitions

* `Matrix.PosSemidef.hsic`: the Hilbert–Schmidt independence criterion
  `MMD_{k ⊗ l}(ρ, ρ_X ⊗ ρ_Y) ^ 2`.

## Main results

* `Matrix.PosSemidef.hsic_nonneg`: HSIC is nonnegative.
* `Matrix.PosSemidef.hsic_eq_zero_of_eq_prod`: HSIC vanishes for a product of its marginals.
* `Matrix.PosSemidef.hsic_eq_zero_iff`: HSIC vanishes exactly when the mean embeddings of the
  measure and of the product of its marginals agree.
* `Matrix.PosSemidef.hsic_prod`: HSIC vanishes for a product of probability measures.
* `Matrix.PosSemidef.hsic_eq_integral`: HSIC in terms of integrals of the two kernels, when the
  feature map of the product kernel is integrable for the measure and for the product of its
  marginals.
* `Matrix.PosSemidef.hsic_empirical_eq_trace`: the HSIC of the empirical law of a finite
  family of pairs is `n⁻² tr(K H L H)`.

## References

* A. Gretton, O. Bousquet, A. Smola and B. Schölkopf, *Measuring statistical dependence with
  Hilbert–Schmidt norms*, Algorithmic Learning Theory (ALT 2005), LNCS 3734, 63–77, Definitions 1
  and 2.
* J. Peters, D. Janzing and B. Schölkopf, *Elements of Causal Inference*, MIT Press, 2017,
  Appendix A.2, item (iii), p. 217.
-/

public section

noncomputable section

open MeasureTheory Finset TauCeti.Probability
open scoped InnerProductSpace Kronecker

namespace Matrix.PosSemidef

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {k : X → X → ℝ}
  {l : Y → Y → ℝ}

/-- The *Hilbert–Schmidt independence criterion* of a measure `ρ` on `X × Y`: the squared
maximum mean discrepancy, for the product kernel `k ⊗ l`, between `ρ` and the product of its
marginals. Like the MMD, it is meaningful when the feature map of the product kernel is
integrable for both measures. -/
def hsic (hk : Matrix.PosSemidef k) (hl : Matrix.PosSemidef l) (ρ : Measure (X × Y)) : ℝ :=
  (hk.kronecker hl).mmd ρ (ρ.fst.prod ρ.snd) ^ 2

/-- The defining formula of HSIC. -/
theorem hsic_def (hk : Matrix.PosSemidef k) (hl : Matrix.PosSemidef l) (ρ : Measure (X × Y)) :
    hk.hsic hl ρ = (hk.kronecker hl).mmd ρ (ρ.fst.prod ρ.snd) ^ 2 :=
  (rfl)

/-- HSIC is nonnegative. -/
@[simp]
theorem hsic_nonneg (hk : Matrix.PosSemidef k) (hl : Matrix.PosSemidef l) (ρ : Measure (X × Y)) :
    0 ≤ hk.hsic hl ρ := by
  rw [hsic_def]
  positivity

/-- HSIC vanishes for a measure that is the product of its marginals. -/
theorem hsic_eq_zero_of_eq_prod (hk : Matrix.PosSemidef k) (hl : Matrix.PosSemidef l)
    {ρ : Measure (X × Y)} (hρ : ρ = ρ.fst.prod ρ.snd) : hk.hsic hl ρ = 0 := by
  rw [hsic_def, ← hρ, (hk.kronecker hl).mmd_self, sq, mul_zero]

/-- HSIC vanishes exactly when the mean embeddings, for the product kernel, of `ρ` and of the
product of its marginals agree. -/
@[simp]
theorem hsic_eq_zero_iff (hk : Matrix.PosSemidef k) (hl : Matrix.PosSemidef l)
    {ρ : Measure (X × Y)} :
    hk.hsic hl ρ = 0 ↔ (hk.kronecker hl).kernelMeanEmbedding ρ =
      (hk.kronecker hl).kernelMeanEmbedding (ρ.fst.prod ρ.snd) := by
  rw [hsic_def, sq_eq_zero_iff, (hk.kronecker hl).mmd_eq_zero_iff]

/-- HSIC vanishes for a product of probability measures. -/
@[simp]
theorem hsic_prod (hk : Matrix.PosSemidef k) (hl : Matrix.PosSemidef l) (μ : Measure X)
    (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hk.hsic hl (μ.prod ν) = 0 :=
  hk.hsic_eq_zero_of_eq_prod hl (by rw [Measure.fst_prod, Measure.snd_prod])

/-- **HSIC in terms of kernel expectations.** If the feature map of the product kernel is
integrable for `ρ` and for the product of its marginals, then for a probability measure `ρ` and
independent pairs `(X, Y)`, `(X', Y')` of law `ρ`, HSIC is
`E k(X, X') l(Y, Y') + E k(X, X') E l(Y, Y') - 2 E [E[k(X, X') | X] E[l(Y, Y') | Y]]`. The formula
holds for every s-finite measure `ρ`. -/
theorem hsic_eq_integral (hk : Matrix.PosSemidef k) (hl : Matrix.PosSemidef l)
    {ρ : Measure (X × Y)} [SFinite ρ] (hρ : Integrable (hk.kronecker hl).kolmogorovFeature ρ)
    (hπ : Integrable (hk.kronecker hl).kolmogorovFeature (ρ.fst.prod ρ.snd)) :
    hk.hsic hl ρ =
      ∫ z, ∫ z', k z.1 z'.1 * l z.2 z'.2 ∂ρ ∂ρ +
        (∫ x, ∫ x', k x x' ∂ρ.fst ∂ρ.fst) * (∫ y, ∫ y', l y y' ∂ρ.snd ∂ρ.snd) -
      2 * ∫ z, (∫ x', k z.1 x' ∂ρ.fst) * (∫ y', l z.2 y' ∂ρ.snd) ∂ρ := by
  have hentry (z' z : X × Y) : kroneckerMap (· * ·) k l z' z = k z.1 z'.1 * l z.2 z'.2 :=
    (kroneckerMap_apply _ _ _ _ _).trans <|
      congrArg₂ (· * ·) (hk.isHermitian.apply z.1 z'.1) (hl.isHermitian.apply z.2 z'.2)
  have hinner (z : X × Y) : ∫ z', k z.1 z'.1 * l z.2 z'.2 ∂ρ.fst.prod ρ.snd =
      (∫ x', k z.1 x' ∂ρ.fst) * ∫ y', l z.2 y' ∂ρ.snd :=
    integral_prod_mul (k z.1) (l z.2)
  rw [hsic_def, (hk.kronecker hl).mmd_def, norm_sub_rev,
    (hk.kronecker hl).norm_kernelMeanEmbedding_sub_sq hπ hρ]
  simp only [hentry, hinner]
  rw [integral_prod_mul (fun x ↦ ∫ x', k x x' ∂ρ.fst) fun y ↦ ∫ y', l y y' ∂ρ.snd]
  ring

variable [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

/-- The mean embedding of the empirical law of `n` pairs minus that of the product of its
marginals is the centred combination `n⁻¹ ∑ᵢ ∑ⱼ Hᵢⱼ Φ(xᵢ, yⱼ)` of the feature vectors of
the product kernel. -/
private theorem kernelMeanEmbedding_sub_eq_sum_centeringMatrix (hk : Matrix.PosSemidef k)
    (hl : Matrix.PosSemidef l) {κ : Type*} [Fintype κ] [DecidableEq κ] (z : κ → X × Y) :
    (hk.kronecker hl).kernelMeanEmbedding (empiricalFiniteMeasure z : Measure (X × Y)) -
        (hk.kronecker hl).kernelMeanEmbedding
          ((empiricalFiniteMeasure z : Measure (X × Y)).fst.prod
            (empiricalFiniteMeasure z : Measure (X × Y)).snd) =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ a, ∑ b, centeringMatrix κ a b •
        (hk.kronecker hl).kolmogorovFeature ((z a).1, (z b).2) := by
  rw [Measure.fst, Measure.snd, ← FiniteMeasure.toMeasure_map, ← FiniteMeasure.toMeasure_map,
    map_empiricalFiniteMeasure measurable_fst, map_empiricalFiniteMeasure measurable_snd,
    ← FiniteMeasure.toMeasure_prod, empiricalFiniteMeasure_prod_empiricalFiniteMeasure,
    (hk.kronecker hl).kernelMeanEmbedding_empiricalFiniteMeasure,
    (hk.kronecker hl).kernelMeanEmbedding_empiricalFiniteMeasure, Fintype.card_prod, Nat.cast_mul,
    mul_inv, Fintype.sum_prod_type]
  simp only [centeringMatrix_apply, sub_smul, ite_smul, one_smul, zero_smul, sum_sub_distrib,
    sum_ite_eq, mem_univ, ite_true, ← smul_sum, Function.comp_apply, smul_sub, mul_smul]

/-- **HSIC of an empirical law.** For kernels on spaces with measurable singletons, the HSIC of
the empirical law of a finite family `zᵢ = (xᵢ, yᵢ)` of `n` pairs is the Gram-matrix statistic
`n⁻² tr(K H L H)`, with `Kᵢⱼ = k(xᵢ, xⱼ)`, `Lᵢⱼ = l(yᵢ, yⱼ)` and the centering matrix `H`. For an
empty family both sides are `0`. -/
theorem hsic_empirical_eq_trace (hk : Matrix.PosSemidef k) (hl : Matrix.PosSemidef l)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (z : κ → X × Y) :
    hk.hsic hl (empiricalFiniteMeasure z) =
      ((Fintype.card κ : ℝ) ^ 2)⁻¹ * Matrix.trace (Matrix.of (fun i j ↦ k (z i).1 (z j).1) *
        centeringMatrix κ * Matrix.of (fun i j ↦ l (z i).2 (z j).2) * centeringMatrix κ) := by
  have hH (a b : κ) : centeringMatrix κ b a = centeringMatrix κ a b := by
    simpa using congrFun (congrFun (transpose_centeringMatrix (ι := κ)) a) b
  have hK (a c : κ) : k (z c).1 (z a).1 = k (z a).1 (z c).1 := by
    simpa using hk.isHermitian.apply (z a).1 (z c).1
  have hΦ (a b c d : κ) : ⟪(hk.kronecker hl).kolmogorovFeature ((z a).1, (z b).2),
      (hk.kronecker hl).kolmogorovFeature ((z c).1, (z d).2)⟫_ℝ =
        k (z a).1 (z c).1 * l (z b).2 (z d).2 := by
    rw [(hk.kronecker hl).inner_kolmogorovFeature]
    -- `kroneckerMap` takes `k` and `l` as matrices; `exact` matches them up to `Matrix X X ℝ`
    -- being `X → X → ℝ`, where `rw [kroneckerMap_apply]` finds no instance of the pattern.
    exact kroneckerMap_apply _ _ _ _ _
  rw [hsic_def, (hk.kronecker hl).mmd_def, kernelMeanEmbedding_sub_eq_sum_centeringMatrix hk hl,
    ← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    ← sq, inv_pow]
  congr 1
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hΦ, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, Matrix.of_apply, sum_mul]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ ?_
  rw [hH a b, hK a d]
  ring

end Matrix.PosSemidef
