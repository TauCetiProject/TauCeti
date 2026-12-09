/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.NumericalAnalysis.FiniteElement.Cell
public import TauCeti.MeasureTheory.Function.L2Space.FiniteDimensionalMoments
public import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.AEEqOfLIntegral.Mul
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# Polynomial evaluation by moments on simplices

The averaging degrees of freedom of the Scott–Zhang interpolant use polynomial weights
on cells or facets. For any point of a simplex and any degree bound, evaluation of
polynomials at that point can be represented by integrating against a polynomial of the
same degree bound with respect to Hausdorff measure in the simplex dimension. This includes
facets of cells, where the ambient polynomial space has a nontrivial kernel of restriction,
and zero-dimensional simplices.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, Section 4.8, (4.8.7)–(4.8.8).
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- A polynomial of bounded total degree lies in every Lᵖ on a closed simplex for Hausdorff
measure in the dimension of the simplex. -/
theorem memLp_hausdorffMeasure_of_mem_polynomialsDegLE
    (K : Simplex ℝ (EuclideanSpace ℝ ι) n) {k : ℕ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : f ∈ polynomialsDegLE ι k) (p : ℝ≥0∞) :
    MemLp f p (μH[(n : ℝ)].restrict K.closedInterior) :=
  K.memLp_hausdorffMeasure_of_continuousOn_closedInterior
    (contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous.continuousOn p

/-- For any point of a closed simplex, evaluation of polynomials of total degree at most k
is represented by integration against a polynomial of total degree at most k, using
Hausdorff measure in the dimension of the simplex. No hypothesis that the simplex spans
the ambient Euclidean space is required. -/
theorem exists_polynomial_integral_mul_eq_eval (K : Simplex ℝ (EuclideanSpace ℝ ι) n)
    (k : ℕ) {a : EuclideanSpace ℝ ι} (ha : a ∈ K.closedInterior) :
    ∃ g ∈ polynomialsDegLE ι k, ∀ f ∈ polynomialsDegLE ι k,
      (∫ x in K.closedInterior, g x * f x ∂μH[(n : ℝ)]) = f a := by
  let S := polynomialsDegLE ι k
  let L := (LinearMap.proj a : (EuclideanSpace ℝ ι → ℝ) →ₗ[ℝ] ℝ).comp S.subtype
  obtain ⟨g, hg⟩ := (S.exists_integral_mul_eq_iff
    (fun f ↦ K.memLp_hausdorffMeasure_of_mem_polynomialsDegLE f.property 2) L).2
    (fun f hf ↦ by
      have heq := K.eqOn_closedInterior_of_ae_eq_hausdorffMeasure
        (contDiff_of_mem_polynomialsDegLE (n := 0) f.property).continuous.continuousOn
        continuousOn_const hf
      simp only [L, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply]
      exact heq ha)
  exact ⟨g, g.property, fun f hf ↦ by simpa [L] using hg ⟨f, hf⟩⟩

/-- Two bounded-degree polynomial weights inducing the same moments against all polynomials
of that degree bound agree on the closed simplex. -/
theorem eqOn_of_forall_polynomial_integral_mul_eq (K : Simplex ℝ (EuclideanSpace ℝ ι) n)
    {k : ℕ} {g h : EuclideanSpace ℝ ι → ℝ}
    (hg : g ∈ polynomialsDegLE ι k) (hh : h ∈ polynomialsDegLE ι k)
    (heq : ∀ f ∈ polynomialsDegLE ι k,
      (∫ x in K.closedInterior, g x * f x ∂μH[(n : ℝ)]) =
        ∫ x in K.closedInterior, h x * f x ∂μH[(n : ℝ)]) :
    EqOn g h K.closedInterior := by
  have hgc := (contDiff_of_mem_polynomialsDegLE (n := 0) hg).continuous.continuousOn
    (s := K.closedInterior)
  have hhc := (contDiff_of_mem_polynomialsDegLE (n := 0) hh).continuous.continuousOn
    (s := K.closedInterior)
  have hg2 := K.memLp_hausdorffMeasure_of_mem_polynomialsDegLE hg 2
  have hh2 := K.memLp_hausdorffMeasure_of_mem_polynomialsDegLE hh 2
  apply K.eqOn_closedInterior_of_ae_eq_hausdorffMeasure hgc hhc
  apply ae_eq_of_integral_mul_eq_of_integral_sq_eq
    (hg2.integrable_mul hg2) (hh2.integrable_mul hh2) (heq g hg).symm
  exact (heq g hg).trans ((integral_congr_ae (ae_of_all _ fun x ↦ mul_comm (h x) (g x))).trans
    (heq h hh))

/-- Evaluation at a point of the closed simplex on polynomials of degree at most k extends to a
bounded linear functional on the simplex's Lᵖ space for every exponent 1 ≤ p ≤ ∞.
The functional is integration against a bounded-degree polynomial weight. -/
theorem exists_polynomial_moment_functional (K : Simplex ℝ (EuclideanSpace ℝ ι) n)
    (k : ℕ) {a : EuclideanSpace ℝ ι} (ha : a ∈ K.closedInterior)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ g ∈ polynomialsDegLE ι k,
      ∃ L : StrongDual ℝ (Lp ℝ p (μH[(n : ℝ)].restrict K.closedInterior)),
        (∀ u, L u = ∫ x in K.closedInterior, g x * u x ∂μH[(n : ℝ)]) ∧
        ∀ f (hf : f ∈ polynomialsDegLE ι k),
          L ((K.memLp_hausdorffMeasure_of_mem_polynomialsDegLE hf p).toLp f) = f a := by
  obtain ⟨g, hg, hmoment⟩ := K.exists_polynomial_integral_mul_eq_eval k ha
  let μ := μH[(n : ℝ)].restrict K.closedInterior
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hgq := K.memLp_hausdorffMeasure_of_mem_polynomialsDegLE hg p.conjExponent
  let L := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.conjExponent p (hgq.toLp g)
  have hL (u : Lp ℝ p μ) : L u = ∫ x, g x * u x ∂μ := by
    simp only [L, ContinuousLinearMap.lpPairing_mul_eq_integral]
    exact integral_congr_ae (hgq.coeFn_toLp.mono fun x hx ↦ congrArg (fun y : ℝ ↦ y * u x) hx)
  refine ⟨g, hg, L, hL, fun f hf ↦ ?_⟩
  rw [hL, ← hmoment f hf]
  exact integral_congr_ae ((MemLp.coeFn_toLp
    (K.memLp_hausdorffMeasure_of_mem_polynomialsDegLE hf p)).mono
      fun x hx ↦ congrArg (g x * ·) hx)

/-- Polynomial evaluation on a closed simplex is also represented by a polynomial moment for
normalized Euclidean Hausdorff measure. For a full-dimensional simplex this is Lebesgue measure. -/
theorem exists_polynomial_integral_mul_eq_eval_euclideanHausdorffMeasure
    (K : Simplex ℝ (EuclideanSpace ℝ ι) n) (k : ℕ)
    {a : EuclideanSpace ℝ ι} (ha : a ∈ K.closedInterior) :
    ∃ g ∈ polynomialsDegLE ι k, ∀ f ∈ polynomialsDegLE ι k,
      (∫ x in K.closedInterior, g x * f x ∂μHE[n]) = f a := by
  obtain ⟨g, hg, hmoment⟩ := K.exists_polynomial_integral_mul_eq_eval k ha
  set c := Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n]
    with hc_def
  have hc : (c : ℝ) ≠ 0 := by
    exact_mod_cast Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n
  refine ⟨(c : ℝ)⁻¹ • g, Submodule.smul_mem _ _ hg, fun f hf ↦ ?_⟩
  have hμ : (μHE[n] : Measure (EuclideanSpace ℝ ι)) = c • μH[n] := by
    rw [hc_def, Measure.euclideanHausdorffMeasure_def]
  have hweight :
      (∫ x in K.closedInterior, ((c : ℝ)⁻¹ • g) x * f x ∂μH[(n : ℝ)]) =
        (c : ℝ)⁻¹ * f a := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, hmoment f hf]
  rw [hμ, Measure.restrict_smul, integral_smul_nnreal_measure, hweight]
  -- The normalization factor cancels its reciprocal in the weight.
  rw [NNReal.smul_def, smul_eq_mul]
  field_simp

/-- For an n-simplex in n-dimensional Euclidean space, evaluation on bounded-degree polynomials
is represented by a polynomial moment for Lebesgue measure. -/
theorem exists_polynomial_integral_mul_eq_eval_volume
    (K : Simplex ℝ (EuclideanSpace ℝ ι) n) (hn : n = Fintype.card ι) (k : ℕ)
    {a : EuclideanSpace ℝ ι} (ha : a ∈ K.closedInterior) :
    ∃ g ∈ polynomialsDegLE ι k, ∀ f ∈ polynomialsDegLE ι k,
      (∫ x in K.closedInterior, g x * f x ∂volume) = f a := by
  have hμ : (μHE[n] : Measure (EuclideanSpace ℝ ι)) = volume := by
    simpa only [finrank_euclideanSpace, ← hn] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := EuclideanSpace ℝ ι))
  simpa only [hμ] using
    K.exists_polynomial_integral_mul_eq_eval_euclideanHausdorffMeasure k ha

end Affine.Simplex
