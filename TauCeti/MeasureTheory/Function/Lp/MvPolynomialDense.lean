/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
import TauCeti.Analysis.MvPolynomial.DenseOnCompacts
import TauCeti.MeasureTheory.Function.Lp.UniformApproximation

/-!
# Density of polynomials in `Lᵖ` of a measure on a compact subset of Euclidean space

Let `K` be a compact subset of `EuclideanSpace ℝ ι`, let `μ` be a measure finite on `K` and let
`p < ∞`. Then every function in `Lᵖ(K, μ)` is approximated by polynomials in the `Lᵖ` seminorm
(`MeasureTheory.MemLp.exists_mvPolynomial_eLpNorm_sub_lt`). Continuous functions approximate it, a
continuous function is on `K` a uniform limit of polynomials by the Stone–Weierstrass theorem, and
uniform convergence on `K` gives convergence in `Lᵖ(K, μ)`, since `μ` is finite on `K`.

For a measure on a compact interval of the line see
`TauCeti.MeasureTheory.Function.Lp.PolynomialDense`, which uses the univariate `Polynomial`.

## Main results

* `MeasureTheory.MemLp.exists_mvPolynomial_eLpNorm_sub_lt`: approximation of a function in
  `Lᵖ(K, μ)` by polynomials.
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal

/-- If `μ` is finite on a compact subset `K` of `EuclideanSpace ℝ ι`, every function in `Lᵖ(K, μ)`,
`p < ∞`, is within every `ε > 0` of a polynomial in the `Lᵖ` seminorm. -/
theorem MeasureTheory.MemLp.exists_mvPolynomial_eLpNorm_sub_lt {ι : Type*} [Finite ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    [IsFiniteMeasure (μ.restrict K)] {p : ℝ≥0∞} (hp : p ≠ ∞) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : MemLp f p (μ.restrict K)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ q : MvPolynomial ι ℝ, eLpNorm (f - polynomialEvalₗ ι q) p (μ.restrict K) < ε := by
  have := Fintype.ofFinite ι
  obtain ⟨-, ⟨q, rfl⟩, hq⟩ := hf.exists_mem_eLpNorm_sub_lt_of_forall_ae_dist_lt
    (S := Set.range fun q : MvPolynomial ι ℝ ↦ (polynomialEvalₗ ι q : EuclideanSpace ℝ ι → ℝ))
    (by
      rintro - ⟨q, rfl⟩
      exact (q.contDiff_polynomialEvalₗ (n := 0)).continuous.aestronglyMeasurable)
    (fun g δ hδ ↦ by
      obtain ⟨s, hs, hgs⟩ :=
        denseOnCompacts_iff.1 denseOnCompacts_polynomialEvalₗ hK g.continuous.continuousOn hδ
      exact ⟨s, hs, ae_restrict_of_forall_mem hK.measurableSet hgs⟩) hp hε
  exact ⟨q, hq⟩
