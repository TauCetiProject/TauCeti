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
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Combination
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
open scoped ENNReal NNReal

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

/-- A polynomial of bounded total degree lies in every Lᵖ on a closed simplex for
normalized Euclidean Hausdorff measure in the dimension of the simplex. -/
theorem memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE
    (K : Simplex ℝ (EuclideanSpace ℝ ι) n) {k : ℕ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : f ∈ polynomialsDegLE ι k) (p : ℝ≥0∞) :
    MemLp f p (μHE[n].restrict K.closedInterior) := by
  rw [Measure.euclideanHausdorffMeasure_def, Measure.restrict_smul]
  exact (K.memLp_hausdorffMeasure_of_mem_polynomialsDegLE hf p).smul_measure_nnreal

/-- A polynomial of bounded total degree lies in every Lᵖ on the open cell of
a full-dimensional Euclidean simplex for Lebesgue measure. -/
theorem memLp_cellOpen_of_mem_polynomialsDegLE
    (K : Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) {k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f ∈ polynomialsDegLE (Fin n) k) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (K.cellOpen : Set _)) := by
  simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    K.convex_closedInterior.restrict_eq_restrict_interior volume, ← K.coe_cellOpen] using
    K.memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE hf p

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

/-- Polynomial evaluation on a closed simplex is represented by a polynomial moment for
a nonzero scalar multiple of Hausdorff measure. -/
theorem exists_polynomial_integral_mul_eq_eval_smul_hausdorffMeasure
    (K : Simplex ℝ (EuclideanSpace ℝ ι) n) (k : ℕ)
    {a : EuclideanSpace ℝ ι} (ha : a ∈ K.closedInterior)
    (c : ℝ≥0) (hc : c ≠ 0) :
    ∃ g ∈ polynomialsDegLE ι k, ∀ f ∈ polynomialsDegLE ι k,
      (∫ x in K.closedInterior, g x * f x ∂(c • μH[(n : ℝ)])) = f a := by
  obtain ⟨g, hg, hmoment⟩ := K.exists_polynomial_integral_mul_eq_eval k ha
  refine ⟨(c : ℝ)⁻¹ • g, Submodule.smul_mem _ _ hg, fun f hf ↦ ?_⟩
  simp only [Measure.restrict_smul,
    integral_smul_nnreal_measure, Pi.smul_apply, smul_eq_mul, mul_assoc,
    integral_const_mul, hmoment f hf]
  -- The normalization factor cancels its reciprocal in the weight.
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  simp only [NNReal.smul_def, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc', one_mul]

/-- Evaluation at a point of the closed simplex on polynomials of degree at most k extends to a
bounded linear functional on the simplex's Lᵖ space for a nonzero scalar multiple of Hausdorff
measure and conjugate exponents p and q with
1 ≤ p, q ≤ ∞. The functional is integration against a bounded-degree polynomial weight. -/
theorem exists_polynomial_moment_functional (K : Simplex ℝ (EuclideanSpace ℝ ι) n)
    (k : ℕ) {a : EuclideanSpace ℝ ι} (ha : a ∈ K.closedInterior)
    (c : ℝ≥0) (hc : c ≠ 0) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p] :
    ∃ g ∈ polynomialsDegLE ι k,
      ∃ L : StrongDual ℝ (Lp ℝ p ((c • μH[(n : ℝ)]).restrict K.closedInterior)),
        (∀ u, L u = ∫ x in K.closedInterior, g x * u x ∂(c • μH[(n : ℝ)])) ∧
        ∀ f ∈ polynomialsDegLE ι k, ∀ u : Lp ℝ p ((c • μH[(n : ℝ)]).restrict K.closedInterior),
          u =ᵐ[(c • μH[(n : ℝ)]).restrict K.closedInterior] f → L u = f a := by
  obtain ⟨g, hg, hmoment⟩ :=
    K.exists_polynomial_integral_mul_eq_eval_smul_hausdorffMeasure k ha c hc
  let μ := (c • μH[(n : ℝ)]).restrict K.closedInterior
  have hgq : MemLp g q μ := by
    dsimp only [μ]
    rw [Measure.restrict_smul]
    exact (K.memLp_hausdorffMeasure_of_mem_polynomialsDegLE hg q).smul_measure_nnreal
  let L := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p (hgq.toLp g)
  have hL (u : Lp ℝ p μ) : L u = ∫ x, g x * u x ∂μ := by
    simp only [L, ContinuousLinearMap.lpPairing_mul_eq_integral]
    exact integral_congr_ae (hgq.coeFn_toLp.mono fun x hx ↦ congrArg (fun y : ℝ ↦ y * u x) hx)
  refine ⟨g, hg, L, hL, fun f hf u hu ↦ ?_⟩
  rw [hL, ← hmoment f hf]
  exact integral_congr_ae (hu.mono fun x hx ↦ congrArg (g x * ·) hx)

/-- Polynomial evaluation on a closed simplex is also represented by a polynomial moment for
normalized Euclidean Hausdorff measure. For a full-dimensional simplex this is Lebesgue measure. -/
theorem exists_polynomial_integral_mul_eq_eval_euclideanHausdorffMeasure
    (K : Simplex ℝ (EuclideanSpace ℝ ι) n) (k : ℕ)
    {a : EuclideanSpace ℝ ι} (ha : a ∈ K.closedInterior) :
    ∃ g ∈ polynomialsDegLE ι k, ∀ f ∈ polynomialsDegLE ι k,
      (∫ x in K.closedInterior, g x * f x ∂μHE[n]) = f a := by
  rw [Measure.euclideanHausdorffMeasure_def]
  exact K.exists_polynomial_integral_mul_eq_eval_smul_hausdorffMeasure k ha _
    (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n)

/-- For an n-simplex in n-dimensional Euclidean space, evaluation on bounded-degree polynomials
is represented by a polynomial moment for Lebesgue measure. -/
theorem exists_polynomial_integral_mul_eq_eval_volume
    (K : Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (k : ℕ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ K.closedInterior) :
    ∃ g ∈ polynomialsDegLE (Fin n) k, ∀ f ∈ polynomialsDegLE (Fin n) k,
      (∫ x in K.closedInterior, g x * f x ∂volume) = f a := by
  simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
    K.exists_polynomial_integral_mul_eq_eval_euclideanHausdorffMeasure k ha

/-- At any point of a full-dimensional closed simplex, evaluation of bounded-degree
polynomials extends to a continuous linear functional on the Lᵖ space of the open
cell, given by a polynomial moment. -/
theorem exists_polynomial_cell_moment_functional
    (K : Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (k : ℕ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ K.closedInterior)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ g ∈ polynomialsDegLE (Fin n) k,
      ∃ L : StrongDual ℝ (Lp ℝ p (volume.restrict (K.cellOpen : Set _))),
        (∀ u, L u = ∫ x in (K.cellOpen : Set _), g x * u x) ∧
        ∀ f ∈ polynomialsDegLE (Fin n) k, ∀ u : Lp ℝ p (volume.restrict (K.cellOpen : Set _)),
          u =ᵐ[volume.restrict (K.cellOpen : Set _)] f → L u = f a := by
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hm := K.exists_polynomial_moment_functional k ha _
    (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n) p p.conjExponent
  rw [← Measure.euclideanHausdorffMeasure_def, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    K.convex_closedInterior.restrict_eq_restrict_interior volume, ← K.coe_cellOpen] at hm
  exact hm

/-- If a polynomial moment functional on the Lᵖ space of an open cell reproduces
evaluation of degree-bounded polynomials at a point, its weight has that same
reproduction property when integrated against the polynomials themselves. -/
theorem integral_cell_moment_eq_eval
    (K : Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin n)) (g : polynomialsDegLE (Fin n) k)
    (T : StrongDual ℝ (Lp ℝ p (volume.restrict (K.cellOpen : Set _))))
    (hT : ∀ u, T u = ∫ x in (K.cellOpen : Set _), g.val x * u x)
    (hrep : ∀ (f : polynomialsDegLE (Fin n) k)
      (u : Lp ℝ p (volume.restrict (K.cellOpen : Set (EuclideanSpace ℝ (Fin n))))),
      u =ᵐ[volume.restrict (K.cellOpen : Set _)] f → T u = f.val a)
    (f : polynomialsDegLE (Fin n) k) :
    (∫ x in (K.cellOpen : Set _), g.val x * f.val x) = f.val a := by
  have hf := K.memLp_cellOpen_of_mem_polynomialsDegLE f.property p
  rw [← hrep f (hf.toLp f) hf.coeFn_toLp, hT]
  exact integral_congr_ae (hf.coeFn_toLp.symm.mono fun x hx ↦ congrArg (g.val x * ·) hx)

end Affine.Simplex
