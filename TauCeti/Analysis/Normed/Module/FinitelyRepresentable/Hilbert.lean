/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Bochner
public import TauCeti.Probability.Distributions.Gaussian.HilbertEmbedding
import TauCeti.MeasureTheory.Function.Lp.Curry

/-!
# Scalar local models for Hilbert-valued Bochner spaces

Every real or complex inner product space is finitely representable in scalar `Lᵖ` on an
atomless standard Borel probability space, for every `1 ≤ p < ∞`. Each finite-dimensional
subspace has an isometric Gaussian embedding even when the full space is not separable.

Finite representability passes to Bochner spaces, and Fubini identifies the resulting
iterated scalar space with scalar `Lᵖ` on the product. Thus Hilbert-valued `Lᵖ` has scalar
local models on the product with an auxiliary atomless probability space. The original
measure is arbitrary. Estimates inherited under finite representability, such as UMD
bounds at any testing exponent, pass from these scalar models without a loss.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Proposition E.2.3 (Gaussian Hilbert embeddings) and §4.3
  (finite representability).
-/

public noncomputable section

open MeasureTheory TauCeti
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω α : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Every real inner product space is finitely representable in scalar `Lᵖ` of an
atomless standard Borel probability space. The full space need not be separable or complete. -/
theorem finitelyRepresentable_hilbert_Lp_real (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hp : p ≠ ∞) : FinitelyRepresentable ℝ H (Lp ℝ p P) := by
  rw [finitelyRepresentable_iff]
  intro S _ ε hε
  obtain ⟨J⟩ := P.exists_linearIsometry_Lp_real_of_nullSingleton S hp
  refine ⟨J.toContinuousLinearMap, fun x ↦ ?_⟩
  simp only [LinearIsometry.coe_toContinuousLinearMap, J.norm_map]
  constructor <;> nlinarith [norm_nonneg x]

/-- Every complex inner product space is finitely representable in scalar `Lᵖ` of an
atomless standard Borel probability space. The embeddings are complex-linear. -/
theorem finitelyRepresentable_hilbert_Lp_complex (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (hp : p ≠ ∞) : FinitelyRepresentable ℂ H (Lp ℂ p P) := by
  rw [finitelyRepresentable_iff]
  intro S _ ε hε
  obtain ⟨J⟩ := P.exists_linearIsometry_Lp_complex_of_nullSingleton S hp
  refine ⟨J.toContinuousLinearMap, fun x ↦ ?_⟩
  simp only [LinearIsometry.coe_toContinuousLinearMap, J.norm_map]
  constructor <;> nlinarith [norm_nonneg x]

variable [MeasurableSpace α] (μ : Measure α)

/-- Real Hilbert-valued `Lᵖ(μ)` is finitely representable in scalar `Lᵖ(μ ⊗ P)`, where
`P` is any atomless standard Borel probability measure. No restriction is imposed on `μ`. -/
theorem finitelyRepresentable_bochner_hilbert_real (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hp : p ≠ ∞) :
    FinitelyRepresentable ℝ (Lp H p μ) (Lp ℝ p (μ.prod P)) :=
  ((finitelyRepresentable_hilbert_Lp_real P H hp).bochner hp).trans
    (Lp.curryEquiv ℝ ℝ μ P hp).symm.toLinearIsometry.finitelyRepresentable

/-- Complex Hilbert-valued `Lᵖ(μ)` is finitely representable complex-linearly in scalar
`Lᵖ(μ ⊗ P)`, for any atomless standard Borel probability measure `P` and arbitrary `μ`. -/
theorem finitelyRepresentable_bochner_hilbert_complex (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (hp : p ≠ ∞) :
    FinitelyRepresentable ℂ (Lp H p μ) (Lp ℂ p (μ.prod P)) :=
  ((finitelyRepresentable_hilbert_Lp_complex P H hp).bochner hp).trans
    (Lp.curryEquiv ℂ ℂ μ P hp).symm.toLinearIsometry.finitelyRepresentable

end MeasureTheory.Measure
