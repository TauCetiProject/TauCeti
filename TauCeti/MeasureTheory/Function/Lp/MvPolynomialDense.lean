/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.MvPolynomial.Approximation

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
  obtain ⟨η, hη, hadd⟩ := exists_Lp_half ℝ (μ.restrict K) p hε
  obtain ⟨g, -, hfg, hg, -⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hp hη.ne'
  -- A uniform bound `δ` on `K` gives the `Lᵖ` bound `μ K ^ (1 / p) * δ ≤ η`.
  have hC : (μ.restrict K) univ ^ p.toReal⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  obtain ⟨δ, hδ, hδη⟩ := ENNReal.exists_nnreal_pos_mul_lt hC hη.ne'
  obtain ⟨-, ⟨q, rfl⟩, hq⟩ :=
    denseOnCompacts_iff.1 denseOnCompacts_polynomialEvalₗ hK hg.continuousOn hδ
  have hqc : Continuous (polynomialEvalₗ ι q) :=
    (MvPolynomial.contDiff_polynomialEvalₗ (n := 0) q).continuous
  refine ⟨q, ?_⟩
  have hgq : eLpNorm (g - polynomialEvalₗ ι q) p (μ.restrict K) ≤ η := by
    refine (eLpNorm_le_of_ae_bound (C := δ) (hg.sub hqc).aestronglyMeasurable ?_).trans ?_
    · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [Pi.sub_apply, ← dist_eq_norm]
      exact (hq x hx).le
    · rw [ENNReal.ofReal_coe_nnreal, mul_comm]
      exact hδη.le
  simpa using hadd (f - g) (g - polynomialEvalₗ ι q) hfg hgq
