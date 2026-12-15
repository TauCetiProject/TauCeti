/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Wishart.Determinant
public import TauCeti.Probability.Distributions.Wishart.Moments

import TauCeti.Probability.HasLaw
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Random Wishart matrices

The moments and trace transforms of the two Wishart families are proved for the laws
`wishartGramMeasure ν S` and `nonsingularWishartMeasure n S` on the symmetric matrices. This file
restates them for a random symmetric matrix `X` with one of these laws, so that the moments can be
read off `X` itself without passing through its law.

For a random matrix `X` with a Wishart law of degree `n` and scale `S`:

* `X` has finite moments of all orders, its mean is `n • S` and its entries `X i j` and `X k l`
  have covariance `n * (S i k * S j l + S i l * S j k)`;
* a symmetric trace statistic `trace (Θ * X)` has mean `n * trace (Θ * S)`, variance
  `2 * n * trace (Θ * S * Θ * S)`, and covariance `2 * n * trace (Θ * S * Φ * S)` with
  `trace (Φ * X)`;
* the exponential-integrability domain of `trace (Θ * X)` is the set of `t` where the pencil
  `1 - (2 * t) • (√S * Θ * √S)` is positive definite, and there its moment- and
  cumulant-generating functions are `det (1 - (2 * t) • (Θ * S)) ^ (-n / 2)` and
  `-n / 2 * log det (1 - (2 * t) • (Θ * S))`;
* for positive-semidefinite `Θ`, the Laplace transform `E[exp (-trace (Θ * X))]` is
  `det (1 + 2 • (Θ * S)) ^ (-n / 2)`;
* for the nonsingular family in positive dimension, `det X ^ q` is integrable exactly when
  `-((n - p + 1) / 2) < q`, with expectation
  `2 ^ (p * q) * det S ^ q * Γₚ (n / 2 + q) / Γₚ (n / 2)`.

The Gaussian-Gram family carries a natural degree and any scale, the nonsingular family a real
degree above `p - 1` and a positive-definite scale; the hypotheses of each statement are those
of the corresponding statement about the law.

## Main results

* `ProbabilityTheory.HasLaw.integral_wishartGramMeasure`,
  `ProbabilityTheory.HasLaw.covariance_coe_apply_wishartGramMeasure`: mean and entrywise
  covariance of a random Gaussian-Gram Wishart matrix;
* `ProbabilityTheory.HasLaw.mem_integrableExpSet_trace_mul_wishartGramMeasure_iff`,
  `ProbabilityTheory.HasLaw.mgf_trace_mul_wishartGramMeasure`: the exponential-integrability
  domain and the moment-generating function of its trace statistics;
* `ProbabilityTheory.HasLaw.integral_nonsingularWishartMeasure`,
  `ProbabilityTheory.HasLaw.covariance_coe_apply_nonsingularWishartMeasure`,
  `ProbabilityTheory.HasLaw.mem_integrableExpSet_trace_mul_nonsingularWishartMeasure_iff`,
  `ProbabilityTheory.HasLaw.mgf_trace_mul_nonsingularWishartMeasure`: the same results for the
  nonsingular density family;
* `ProbabilityTheory.HasLaw.integrable_rpow_det_nonsingularWishartMeasure_iff`,
  `ProbabilityTheory.HasLaw.integral_rpow_det_nonsingularWishartMeasure`: the sharp real-power
  moments of the determinant.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley (1982), Section 3.2.
-/

public section

noncomputable section

open MeasureTheory TauCeti TauCeti.Probability

open scoped MatrixOrder NNReal

namespace ProbabilityTheory.HasLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p ν : ℕ} {n t : ℝ}
  {S : Matrix (Fin p) (Fin p) ℝ} {X : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}

/-! ### The Gaussian-Gram family -/

section WishartGram

/-- A random Gaussian-Gram Wishart matrix has finite moments of all orders. -/
theorem memLp_wishartGramMeasure (hX : HasLaw X (wishartGramMeasure ν S) P) (q : ℝ≥0) :
    MemLp X q P :=
  hX.memLp (TauCeti.Probability.memLp_id_wishartGramMeasure S ν q)

/-- A random Gaussian-Gram Wishart matrix is integrable. -/
theorem integrable_wishartGramMeasure (hX : HasLaw X (wishartGramMeasure ν S) P) :
    Integrable X P :=
  hX.integrable (TauCeti.Probability.integrable_id_wishartGramMeasure S ν)

/-- Every entry of a random Gaussian-Gram Wishart matrix has finite moments of all orders. -/
theorem memLp_coe_apply_wishartGramMeasure (hX : HasLaw X (wishartGramMeasure ν S) P)
    (i j : Fin p) (q : ℝ≥0) :
    MemLp (fun ω ↦ (X ω : Matrix (Fin p) (Fin p) ℝ) i j) q P :=
  hX.memLp_fun_comp (TauCeti.Probability.memLp_coe_apply_wishartGramMeasure S ν i j q)

/-- Every symmetric trace statistic of a random Gaussian-Gram Wishart matrix has finite moments
of all orders. -/
theorem memLp_trace_mul_wishartGramMeasure (hX : HasLaw X (wishartGramMeasure ν S) P)
    (Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) (q : ℝ≥0) :
    MemLp (fun ω ↦ ((Θ : Matrix (Fin p) (Fin p) ℝ) * (X ω : Matrix (Fin p) (Fin p) ℝ)).trace) q P :=
  hX.memLp_fun_comp (TauCeti.Probability.memLp_trace_mul_wishartGramMeasure Θ S ν q)

/-- **The mean of a random Gaussian-Gram Wishart matrix** is the degree times its scale. -/
theorem integral_wishartGramMeasure (hX : HasLaw X (wishartGramMeasure ν S) P)
    (hS : S.PosSemidef) :
    ∫ ω, X ω ∂P =
      (ν : ℝ) •
        (⟨S, Matrix.isHermitian_iff_isSelfAdjoint.1 hS.1⟩ :
          selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_wishartGramMeasure hS ν]

/-- The entrywise mean of a random Gaussian-Gram Wishart matrix is `ν * S i j`. -/
theorem integral_coe_apply_wishartGramMeasure (hX : HasLaw X (wishartGramMeasure ν S) P)
    (hS : S.PosSemidef) (i j : Fin p) :
    ∫ ω, (X ω : Matrix (Fin p) (Fin p) ℝ) i j ∂P = (ν : ℝ) * S i j := by
  rw [← Function.comp_def (f := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (A : Matrix (Fin p) (Fin p) ℝ) i j),
    hX.integral_comp (selfAdjoint.measurable_coe_apply i j).aestronglyMeasurable,
    TauCeti.Probability.integral_coe_apply_wishartGramMeasure hS ν i j]

/-- **The entrywise covariance of a random Gaussian-Gram Wishart matrix** is
`ν * (S i k * S j l + S i l * S j k)`. -/
theorem covariance_coe_apply_wishartGramMeasure (hX : HasLaw X (wishartGramMeasure ν S) P)
    (hS : S.PosSemidef) (i j k l : Fin p) :
    cov[fun ω ↦ (X ω : Matrix (Fin p) (Fin p) ℝ) i j,
        fun ω ↦ (X ω : Matrix (Fin p) (Fin p) ℝ) k l; P] =
      (ν : ℝ) * (S i k * S j l + S i l * S j k) := by
  rw [hX.covariance_fun_comp (f := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (A : Matrix (Fin p) (Fin p) ℝ) i j)
      (g := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (A : Matrix (Fin p) (Fin p) ℝ) k l)
      (selfAdjoint.measurable_coe_apply i j).aemeasurable
      (selfAdjoint.measurable_coe_apply k l).aemeasurable,
    TauCeti.Probability.covariance_coe_apply_wishartGramMeasure hS ν i j k l]

/-- The mean of a symmetric trace statistic of a random Gaussian-Gram Wishart matrix is
`ν * trace (Θ * S)`. -/
theorem integral_trace_mul_wishartGramMeasure (hX : HasLaw X (wishartGramMeasure ν S) P)
    (hS : S.PosSemidef) (Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    ∫ ω, ((Θ : Matrix (Fin p) (Fin p) ℝ) * (X ω : Matrix (Fin p) (Fin p) ℝ)).trace ∂P =
      (ν : ℝ) * ((Θ : Matrix (Fin p) (Fin p) ℝ) * S).trace := by
  rw [← Function.comp_def (f := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ((Θ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace),
    hX.integral_comp (selfAdjoint.continuous_trace_mul_coe Θ).aestronglyMeasurable,
    TauCeti.Probability.integral_trace_mul_wishartGramMeasure hS Θ ν]

/-- The variance of a symmetric trace statistic of a random Gaussian-Gram Wishart matrix is
`2 * ν * trace (Θ * S * Θ * S)`. -/
theorem variance_trace_mul_wishartGramMeasure (hX : HasLaw X (wishartGramMeasure ν S) P)
    (hS : S.PosSemidef) (Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    Var[fun ω ↦ ((Θ : Matrix (Fin p) (Fin p) ℝ) * (X ω : Matrix (Fin p) (Fin p) ℝ)).trace; P] =
      2 * (ν : ℝ) *
        (((Θ : Matrix (Fin p) (Fin p) ℝ) * S * (Θ : Matrix (Fin p) (Fin p) ℝ) * S).trace) := by
  rw [← Function.comp_def (f := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ((Θ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace),
    ← variance_map (by rw [hX.map_eq]; exact (selfAdjoint.continuous_trace_mul_coe Θ).aemeasurable)
      hX.aemeasurable, hX.map_eq, TauCeti.Probability.variance_trace_mul_wishartGramMeasure hS Θ ν]

/-- The covariance of two symmetric trace statistics of a random Gaussian-Gram Wishart matrix is
`2 * ν * trace (Θ * S * Φ * S)`. -/
theorem covariance_trace_mul_wishartGramMeasure (hX : HasLaw X (wishartGramMeasure ν S) P)
    (hS : S.PosSemidef) (Θ Φ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    cov[fun ω ↦ ((Θ : Matrix (Fin p) (Fin p) ℝ) * (X ω : Matrix (Fin p) (Fin p) ℝ)).trace,
        fun ω ↦ ((Φ : Matrix (Fin p) (Fin p) ℝ) * (X ω : Matrix (Fin p) (Fin p) ℝ)).trace; P] =
      2 * (ν : ℝ) *
        (((Θ : Matrix (Fin p) (Fin p) ℝ) * S * (Φ : Matrix (Fin p) (Fin p) ℝ) * S).trace) := by
  rw [hX.covariance_fun_comp (f := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ((Θ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace)
      (g := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ((Φ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace)
      (selfAdjoint.continuous_trace_mul_coe Θ).aemeasurable
      (selfAdjoint.continuous_trace_mul_coe Φ).aemeasurable,
    TauCeti.Probability.covariance_trace_mul_wishartGramMeasure hS Θ Φ ν]

/-- **The exponential-integrability domain of a trace statistic of a random Gaussian-Gram Wishart
matrix.** At a positive degree, `exp (t * trace (Θ * X))` is integrable exactly when the pencil
`1 - (2 * t) • (√S * Θ * √S)` is positive definite. -/
theorem mem_integrableExpSet_trace_mul_wishartGramMeasure_iff
    (hX : HasLaw X (wishartGramMeasure ν S) P) (hν : 0 < ν)
    (Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) (t : ℝ) :
    t ∈ integrableExpSet
        (fun ω ↦ ((Θ : Matrix (Fin p) (Fin p) ℝ) * (X ω : Matrix (Fin p) (Fin p) ℝ)).trace) P ↔
      (1 - (2 * t) • (CFC.sqrt S * (Θ : Matrix (Fin p) (Fin p) ℝ) * CFC.sqrt S)).PosDef := by
  rw [← Function.comp_def (f := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ((Θ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace),
    hX.integrableExpSet_comp (selfAdjoint.continuous_trace_mul_coe Θ).aemeasurable,
    TauCeti.Probability.mem_integrableExpSet_trace_mul_wishartGramMeasure_iff hν]

/-- At degree zero every trace statistic of a random Gaussian-Gram Wishart matrix has finite
exponential moments of all orders. -/
theorem integrableExpSet_trace_mul_wishartGramMeasure_zero
    (hX : HasLaw X (wishartGramMeasure 0 S) P)
    (Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    integrableExpSet
        (fun ω ↦ ((Θ : Matrix (Fin p) (Fin p) ℝ) * (X ω : Matrix (Fin p) (Fin p) ℝ)).trace) P =
      Set.univ := by
  rw [← Function.comp_def (f := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ((Θ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace),
    hX.integrableExpSet_comp (selfAdjoint.continuous_trace_mul_coe Θ).aemeasurable,
    TauCeti.Probability.integrableExpSet_trace_mul_wishartGramMeasure_zero]

/-- **The moment-generating function of a trace statistic of a random Gaussian-Gram Wishart
matrix** is `det (1 - (2 * t) • (Θ * S)) ^ (-ν / 2)` on its exponential-integrability domain. -/
theorem mgf_trace_mul_wishartGramMeasure (hX : HasLaw X (wishartGramMeasure ν S) P)
    (hS : S.PosSemidef) {Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (ht : (1 - (2 * t) • (CFC.sqrt S * (Θ : Matrix (Fin p) (Fin p) ℝ) * CFC.sqrt S)).PosDef) :
    mgf (fun ω ↦ ((Θ : Matrix (Fin p) (Fin p) ℝ) * (X ω : Matrix (Fin p) (Fin p) ℝ)).trace) P t =
      (1 - (2 * t) • ((Θ : Matrix (Fin p) (Fin p) ℝ) * S)).det ^ (-(ν : ℝ) / 2 : ℝ) := by
  rw [hX.mgf_fun_comp (selfAdjoint.continuous_trace_mul_coe Θ).aemeasurable,
    TauCeti.Probability.mgf_trace_mul_wishartGramMeasure ν hS ht]

/-- The cumulant-generating function of a trace statistic of a random Gaussian-Gram Wishart
matrix is `-ν / 2 * log det (1 - (2 * t) • (Θ * S))` on its exponential-integrability domain. -/
theorem cgf_trace_mul_wishartGramMeasure (hX : HasLaw X (wishartGramMeasure ν S) P)
    (hS : S.PosSemidef) {Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (ht : (1 - (2 * t) • (CFC.sqrt S * (Θ : Matrix (Fin p) (Fin p) ℝ) * CFC.sqrt S)).PosDef) :
    cgf (fun ω ↦ ((Θ : Matrix (Fin p) (Fin p) ℝ) * (X ω : Matrix (Fin p) (Fin p) ℝ)).trace) P t =
      -(ν : ℝ) / 2 * Real.log (1 - (2 * t) • ((Θ : Matrix (Fin p) (Fin p) ℝ) * S)).det := by
  rw [hX.cgf_fun_comp (selfAdjoint.continuous_trace_mul_coe Θ).aemeasurable,
    TauCeti.Probability.cgf_trace_mul_wishartGramMeasure ν hS ht]

/-- **The Laplace transform of a random Gaussian-Gram Wishart matrix.** For positive-semidefinite
`Θ`, `E[exp (-trace (Θ * X))] = det (1 + 2 • (Θ * S)) ^ (-ν / 2)`. -/
theorem integral_exp_neg_trace_mul_wishartGramMeasure (hX : HasLaw X (wishartGramMeasure ν S) P)
    (hS : S.PosSemidef) {Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hΘ : (Θ : Matrix (Fin p) (Fin p) ℝ).PosSemidef) :
    ∫ ω, Real.exp (-((Θ : Matrix (Fin p) (Fin p) ℝ) * (X ω : Matrix (Fin p) (Fin p) ℝ)).trace)
        ∂P =
      (1 + (2 : ℝ) • ((Θ : Matrix (Fin p) (Fin p) ℝ) * S)).det ^ (-(ν : ℝ) / 2 : ℝ) := by
  rw [← Function.comp_def (f := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      Real.exp (-((Θ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace)),
    hX.integral_comp
      (by exact (selfAdjoint.continuous_trace_mul_coe Θ).neg.rexp.aestronglyMeasurable),
    TauCeti.Probability.integral_exp_neg_trace_mul_wishartGramMeasure ν hS hΘ]

end WishartGram

/-! ### The nonsingular density family -/

section Nonsingular

/-- A random nonsingular Wishart matrix has finite moments of all orders. -/
theorem memLp_nonsingularWishartMeasure (hX : HasLaw X (nonsingularWishartMeasure n S) P)
    (q : ℝ≥0) : MemLp X q P :=
  hX.memLp (TauCeti.Probability.memLp_id_nonsingularWishartMeasure S n q)

/-- A random nonsingular Wishart matrix is integrable. -/
theorem integrable_nonsingularWishartMeasure (hX : HasLaw X (nonsingularWishartMeasure n S) P) :
    Integrable X P :=
  hX.integrable (TauCeti.Probability.integrable_id_nonsingularWishartMeasure S n)

/-- Every entry of a random nonsingular Wishart matrix has finite moments of all orders. -/
theorem memLp_coe_apply_nonsingularWishartMeasure
    (hX : HasLaw X (nonsingularWishartMeasure n S) P) (i j : Fin p) (q : ℝ≥0) :
    MemLp (fun ω ↦ (X ω : Matrix (Fin p) (Fin p) ℝ) i j) q P :=
  hX.memLp_fun_comp (TauCeti.Probability.memLp_coe_apply_nonsingularWishartMeasure S n i j q)

/-- Every symmetric trace statistic of a random nonsingular Wishart matrix has finite moments of
all orders. -/
theorem memLp_trace_mul_nonsingularWishartMeasure
    (hX : HasLaw X (nonsingularWishartMeasure n S) P)
    (Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) (q : ℝ≥0) :
    MemLp (fun ω ↦ ((Θ : Matrix (Fin p) (Fin p) ℝ) * (X ω : Matrix (Fin p) (Fin p) ℝ)).trace) q P :=
  hX.memLp_fun_comp (TauCeti.Probability.memLp_trace_mul_nonsingularWishartMeasure Θ S n q)

/-- **The mean of a random nonsingular Wishart matrix** is the degree times its scale. -/
theorem integral_nonsingularWishartMeasure (hX : HasLaw X (nonsingularWishartMeasure n S) P)
    (hS : S.PosDef) (hn : (p : ℝ) - 1 < n) :
    ∫ ω, X ω ∂P =
      n • (⟨S, Matrix.isHermitian_iff_isSelfAdjoint.1 hS.isHermitian⟩ :
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_nonsingularWishartMeasure hS hn]

/-- The entrywise mean of a random nonsingular Wishart matrix is `n * S i j`. -/
theorem integral_coe_apply_nonsingularWishartMeasure
    (hX : HasLaw X (nonsingularWishartMeasure n S) P) (hS : S.PosDef) (hn : (p : ℝ) - 1 < n)
    (i j : Fin p) :
    ∫ ω, (X ω : Matrix (Fin p) (Fin p) ℝ) i j ∂P = n * S i j := by
  rw [← Function.comp_def (f := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (A : Matrix (Fin p) (Fin p) ℝ) i j),
    hX.integral_comp (selfAdjoint.measurable_coe_apply i j).aestronglyMeasurable,
    TauCeti.Probability.integral_coe_apply_nonsingularWishartMeasure hS hn i j]

/-- **The entrywise covariance of a random nonsingular Wishart matrix** is
`n * (S i k * S j l + S i l * S j k)`. -/
theorem covariance_coe_apply_nonsingularWishartMeasure
    (hX : HasLaw X (nonsingularWishartMeasure n S) P) (hS : S.PosDef) (hn : (p : ℝ) - 1 < n)
    (i j k l : Fin p) :
    cov[fun ω ↦ (X ω : Matrix (Fin p) (Fin p) ℝ) i j,
        fun ω ↦ (X ω : Matrix (Fin p) (Fin p) ℝ) k l; P] =
      n * (S i k * S j l + S i l * S j k) := by
  rw [hX.covariance_fun_comp (f := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (A : Matrix (Fin p) (Fin p) ℝ) i j)
      (g := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (A : Matrix (Fin p) (Fin p) ℝ) k l)
      (selfAdjoint.measurable_coe_apply i j).aemeasurable
      (selfAdjoint.measurable_coe_apply k l).aemeasurable,
    TauCeti.Probability.covariance_coe_apply_nonsingularWishartMeasure hS hn i j k l]

/-- The mean of a symmetric trace statistic of a random nonsingular Wishart matrix is
`n * trace (Θ * S)`. -/
theorem integral_trace_mul_nonsingularWishartMeasure
    (hX : HasLaw X (nonsingularWishartMeasure n S) P) (hS : S.PosDef) (hn : (p : ℝ) - 1 < n)
    (Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    ∫ ω, ((Θ : Matrix (Fin p) (Fin p) ℝ) * (X ω : Matrix (Fin p) (Fin p) ℝ)).trace ∂P =
      n * ((Θ : Matrix (Fin p) (Fin p) ℝ) * S).trace := by
  rw [← Function.comp_def (f := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ((Θ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace),
    hX.integral_comp (selfAdjoint.continuous_trace_mul_coe Θ).aestronglyMeasurable,
    TauCeti.Probability.integral_trace_mul_nonsingularWishartMeasure hS hn Θ]

/-- The variance of a symmetric trace statistic of a random nonsingular Wishart matrix is
`2 * n * trace (Θ * S * Θ * S)`. -/
theorem variance_trace_mul_nonsingularWishartMeasure
    (hX : HasLaw X (nonsingularWishartMeasure n S) P) (hS : S.PosDef) (hn : (p : ℝ) - 1 < n)
    (Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    Var[fun ω ↦ ((Θ : Matrix (Fin p) (Fin p) ℝ) * (X ω : Matrix (Fin p) (Fin p) ℝ)).trace; P] =
      2 * n *
        (((Θ : Matrix (Fin p) (Fin p) ℝ) * S * (Θ : Matrix (Fin p) (Fin p) ℝ) * S).trace) := by
  rw [← Function.comp_def (f := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ((Θ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace),
    ← variance_map (by rw [hX.map_eq]; exact (selfAdjoint.continuous_trace_mul_coe Θ).aemeasurable)
      hX.aemeasurable, hX.map_eq,
    TauCeti.Probability.variance_trace_mul_nonsingularWishartMeasure hS hn Θ]

/-- The covariance of two symmetric trace statistics of a random nonsingular Wishart matrix is
`2 * n * trace (Θ * S * Φ * S)`. -/
theorem covariance_trace_mul_nonsingularWishartMeasure
    (hX : HasLaw X (nonsingularWishartMeasure n S) P) (hS : S.PosDef) (hn : (p : ℝ) - 1 < n)
    (Θ Φ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    cov[fun ω ↦ ((Θ : Matrix (Fin p) (Fin p) ℝ) * (X ω : Matrix (Fin p) (Fin p) ℝ)).trace,
        fun ω ↦ ((Φ : Matrix (Fin p) (Fin p) ℝ) * (X ω : Matrix (Fin p) (Fin p) ℝ)).trace; P] =
      2 * n *
        (((Θ : Matrix (Fin p) (Fin p) ℝ) * S * (Φ : Matrix (Fin p) (Fin p) ℝ) * S).trace) := by
  rw [hX.covariance_fun_comp (f := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ((Θ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace)
      (g := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ((Φ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace)
      (selfAdjoint.continuous_trace_mul_coe Θ).aemeasurable
      (selfAdjoint.continuous_trace_mul_coe Φ).aemeasurable,
    TauCeti.Probability.covariance_trace_mul_nonsingularWishartMeasure hS hn Θ Φ]

/-- **The exponential-integrability domain of a trace statistic of a random nonsingular Wishart
matrix.** `exp (t * trace (Θ * X))` is integrable exactly when the pencil
`1 - (2 * t) • (√S * Θ * √S)` is positive definite. -/
theorem mem_integrableExpSet_trace_mul_nonsingularWishartMeasure_iff
    (hX : HasLaw X (nonsingularWishartMeasure n S) P) (hS : S.PosDef) (hn : (p : ℝ) - 1 < n)
    (Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) (t : ℝ) :
    t ∈ integrableExpSet
        (fun ω ↦ ((Θ : Matrix (Fin p) (Fin p) ℝ) * (X ω : Matrix (Fin p) (Fin p) ℝ)).trace) P ↔
      (1 - (2 * t) • (CFC.sqrt S * (Θ : Matrix (Fin p) (Fin p) ℝ) * CFC.sqrt S)).PosDef := by
  rw [← Function.comp_def (f := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ((Θ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace),
    hX.integrableExpSet_comp (selfAdjoint.continuous_trace_mul_coe Θ).aemeasurable,
    TauCeti.Probability.mem_integrableExpSet_trace_mul_nonsingularWishartMeasure_iff hS hn]

/-- **The moment-generating function of a trace statistic of a random nonsingular Wishart
matrix** is `det (1 - (2 * t) • (Θ * S)) ^ (-n / 2)` on its exponential-integrability domain. -/
theorem mgf_trace_mul_nonsingularWishartMeasure
    (hX : HasLaw X (nonsingularWishartMeasure n S) P) (hS : S.PosDef) (hn : (p : ℝ) - 1 < n)
    {Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (ht : (1 - (2 * t) • (CFC.sqrt S * (Θ : Matrix (Fin p) (Fin p) ℝ) * CFC.sqrt S)).PosDef) :
    mgf (fun ω ↦ ((Θ : Matrix (Fin p) (Fin p) ℝ) * (X ω : Matrix (Fin p) (Fin p) ℝ)).trace) P t =
      (1 - (2 * t) • ((Θ : Matrix (Fin p) (Fin p) ℝ) * S)).det ^ (-n / 2 : ℝ) := by
  rw [hX.mgf_fun_comp (selfAdjoint.continuous_trace_mul_coe Θ).aemeasurable,
    TauCeti.Probability.mgf_trace_mul_nonsingularWishartMeasure hS hn ht]

/-- The cumulant-generating function of a trace statistic of a random nonsingular Wishart matrix
is `-n / 2 * log det (1 - (2 * t) • (Θ * S))` on its exponential-integrability domain. -/
theorem cgf_trace_mul_nonsingularWishartMeasure
    (hX : HasLaw X (nonsingularWishartMeasure n S) P) (hS : S.PosDef) (hn : (p : ℝ) - 1 < n)
    {Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (ht : (1 - (2 * t) • (CFC.sqrt S * (Θ : Matrix (Fin p) (Fin p) ℝ) * CFC.sqrt S)).PosDef) :
    cgf (fun ω ↦ ((Θ : Matrix (Fin p) (Fin p) ℝ) * (X ω : Matrix (Fin p) (Fin p) ℝ)).trace) P t =
      -n / 2 * Real.log (1 - (2 * t) • ((Θ : Matrix (Fin p) (Fin p) ℝ) * S)).det := by
  rw [hX.cgf_fun_comp (selfAdjoint.continuous_trace_mul_coe Θ).aemeasurable,
    TauCeti.Probability.cgf_trace_mul_nonsingularWishartMeasure hS hn ht]

/-- **The Laplace transform of a random nonsingular Wishart matrix.** For positive-semidefinite
`Θ`, `E[exp (-trace (Θ * X))] = det (1 + 2 • (Θ * S)) ^ (-n / 2)`. -/
theorem integral_exp_neg_trace_mul_nonsingularWishartMeasure
    (hX : HasLaw X (nonsingularWishartMeasure n S) P) (hS : S.PosDef) (hn : (p : ℝ) - 1 < n)
    {Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hΘ : (Θ : Matrix (Fin p) (Fin p) ℝ).PosSemidef) :
    ∫ ω, Real.exp (-((Θ : Matrix (Fin p) (Fin p) ℝ) * (X ω : Matrix (Fin p) (Fin p) ℝ)).trace)
        ∂P =
      (1 + (2 : ℝ) • ((Θ : Matrix (Fin p) (Fin p) ℝ) * S)).det ^ (-n / 2 : ℝ) := by
  rw [← Function.comp_def (f := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      Real.exp (-((Θ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace)),
    hX.integral_comp
      (by exact (selfAdjoint.continuous_trace_mul_coe Θ).neg.rexp.aestronglyMeasurable),
    TauCeti.Probability.integral_exp_neg_trace_mul_nonsingularWishartMeasure hS hn hΘ]

/-- **Sharp determinant moments of a random nonsingular Wishart matrix.** In positive dimension,
`det X ^ q` is integrable exactly when `-((n - p + 1) / 2) < q`. -/
theorem integrable_rpow_det_nonsingularWishartMeasure_iff
    (hX : HasLaw X (nonsingularWishartMeasure n S) P) (hp : 0 < p) (hS : S.PosDef)
    (hn : (p : ℝ) - 1 < n) (q : ℝ) :
    Integrable (fun ω ↦ (X ω : Matrix (Fin p) (Fin p) ℝ).det ^ q) P ↔
      -((n - p + 1) / 2) < q := by
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (A : Matrix (Fin p) (Fin p) ℝ).det ^ q)
      (Measurable.pow_const (by fun_prop) q).aestronglyMeasurable).trans
      (TauCeti.Probability.integrable_rpow_det_nonsingularWishartMeasure_iff hp hS hn q)

/-- The real-power determinant moment of a random nonsingular Wishart matrix on its exact
integrability domain: `E[det X ^ q] = 2 ^ (p * q) * det S ^ q * Γₚ (n / 2 + q) / Γₚ (n / 2)`. -/
theorem integral_rpow_det_nonsingularWishartMeasure
    (hX : HasLaw X (nonsingularWishartMeasure n S) P) (hS : S.PosDef) (hn : (p : ℝ) - 1 < n)
    {q : ℝ} (hq : -((n - p + 1) / 2) < q) :
    ∫ ω, (X ω : Matrix (Fin p) (Fin p) ℝ).det ^ q ∂P =
      2 ^ ((p : ℝ) * q) * S.det ^ q *
        multivariateGamma p (n / 2 + q) / multivariateGamma p (n / 2) := by
  rw [← Function.comp_def (f := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (A : Matrix (Fin p) (Fin p) ℝ).det ^ q),
    hX.integral_comp (Measurable.pow_const (by fun_prop) q).aestronglyMeasurable,
    TauCeti.Probability.integral_rpow_det_nonsingularWishartMeasure hS hn hq]

end Nonsingular

end ProbabilityTheory.HasLaw
