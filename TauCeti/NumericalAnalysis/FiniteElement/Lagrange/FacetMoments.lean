/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Simplex
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Moments

/-!
# Sobolev facet moments for averaged Lagrange interpolation

A polynomial weight on a closed facet represents evaluation of bounded-degree
polynomials at any point on that facet. Pairing this weight with the Sobolev
trace of a function on the cell gives a continuous linear degree of freedom
defined for all first-order Sobolev functions of finite exponent. It reproduces
polynomial nodal values and vanishes on functions with zero Sobolev boundary
values on any containing domain whose frontier includes the facet.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, §4.8, (4.8.7)–(4.8.8).
-/

public section

open MeasureTheory Set Module TauCeti TopologicalSpace
open scoped ENNReal

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For finite exponent p ≥ 1 and a full-dimensional simplex, evaluation at a point of a
closed facet
on polynomials of degree at most k extends to a continuous linear functional of first-order
Sobolev functions on the open cell. The functional is integration of the facet trace against
a polynomial weight of degree at most k. It vanishes on restrictions of zero-boundary
functions from any containing open domain whose frontier contains the facet. -/
theorem exists_polynomial_facet_moment_functional
    (K : Simplex ℝ (EuclideanSpace ℝ ι) (n + 1))
    (hF : finrank ℝ (EuclideanSpace ℝ ι) = n + 1) (hp : p ≠ ⊤)
    (i : Fin (n + 2)) (k : ℕ) {a : EuclideanSpace ℝ ι}
    (ha : a ∈ (K.faceOpposite i).closedInterior) :
    ∃ g ∈ polynomialsDegLE ι k,
      ∃ L : StrongDual ℝ (W1p volume (Opens.interior K.closedInterior) p),
        (∀ u, L u = ∫ x in (K.faceOpposite i).closedInterior,
          g x * K.facetTrace hF hp i u x ∂μHE[n]) ∧
        (∀ (f : EuclideanSpace ℝ ι → ℝ),
          f ∈ polynomialsDegLE ι k →
          ∀ u : W1p volume (Opens.interior K.closedInterior) p,
            W1p.value u =ᵐ[volume.restrict (interior K.closedInterior)] f → L u = f a) ∧
        ∀ (Ω : Opens (EuclideanSpace ℝ ι))
          (hK : Opens.interior K.closedInterior ≤ Ω),
          (K.faceOpposite i).closedInterior ⊆ frontier (Ω : Set _) →
          ∀ u ∈ w1p0Submodule volume Ω p, L (W1p.restrictL hK u) = 0 := by
  let F := K.faceOpposite i
  obtain ⟨g, hg, hmoment⟩ := F.exists_polynomial_integral_mul_eq_eval_euclideanHausdorffMeasure k ha
  let T := K.facetTrace (μ := volume) hF hp i
  let μF := (μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] :
    Measure (EuclideanSpace ℝ ι)).restrict F.closedInterior
  have hμF : μF = μHE[n].restrict F.closedInterior := by
    simp [μF, hF]
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hgq : MemLp g p.conjExponent μF := by
    rw [hμF, Measure.euclideanHausdorffMeasure_def, Measure.restrict_smul]
    exact (F.memLp_hausdorffMeasure_of_mem_polynomialsDegLE hg p.conjExponent).smul_measure_nnreal
  let L := ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μF p.conjExponent p (hgq.toLp g)).comp T
  have hL (u : W1p volume (Opens.interior K.closedInterior) p) :
      L u = ∫ x, g x * T u x ∂μF := by
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_mul_eq_integral]
    exact integral_congr_ae (hgq.coeFn_toLp.mono fun x hx ↦ congrArg (· * T u x) hx)
  refine ⟨g, hg, L, fun u ↦ ?_, fun f hf u hu ↦ ?_, fun _ hK hface u hu ↦ ?_⟩
  · rw [hL, hμF]
  · rw [hL]
    have ht := K.facetTrace_ae_eq_of_continuousOn hF hp i
      (contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous.continuousOn hu
    calc
      _ = ∫ x, g x * f x ∂μF := integral_congr_ae (ht.mono fun x hx ↦ congrArg (g x * ·) hx)
      _ = f a := by
        rw [hμF]
        simpa only [Nat.add_sub_cancel] using hmoment f hf
  · have ht := K.facetTrace_restrictL_eq_zero_of_mem_w1p0Submodule
      hF hp i hK hface hu
    simp only [L, ContinuousLinearMap.comp_apply, T, ht, map_zero]

end Affine.Simplex
