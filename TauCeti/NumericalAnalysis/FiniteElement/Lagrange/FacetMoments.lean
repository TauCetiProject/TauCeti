/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Simplex
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Moments.Basic
import TauCeti.Analysis.Sobolev.Wkp.Polynomial
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Moments.Bounds
import TauCeti.NumericalAnalysis.FiniteElement.TraceEstimate

/-!
# Sobolev facet moments for averaged Lagrange interpolation

A polynomial weight on a closed facet represents evaluation of bounded-degree
polynomials at any point on that facet. Pairing this weight with the Sobolev
trace of a function on the cell gives a continuous linear degree of freedom
defined for all first-order Sobolev functions of finite exponent. It reproduces
polynomial nodal values and vanishes on functions with zero Sobolev boundary
values on any containing domain whose frontier includes the facet. On shape-regular
cells its size is bounded by a scaled sum of the volume value and gradient norms.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, §4.8, (4.8.7)–(4.8.8).
* L. R. Scott and S. Zhang, *Finite element interpolation of nonsmooth functions satisfying
  boundary conditions*, Math. Comp. 54 (1990), Lemma 3.1 and (3.6).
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
      ∃ L : StrongDual ℝ (W1p volume K.cellOpen p),
        (∀ u, L u = ∫ x in (K.faceOpposite i).closedInterior,
          g x * K.facetTrace hF hp i u x ∂μHE[n]) ∧
        (∀ (f : EuclideanSpace ℝ ι → ℝ),
          f ∈ polynomialsDegLE ι k →
          ∀ u : W1p volume K.cellOpen p,
            W1p.value u =ᵐ[volume.restrict (K.cellOpen : Set _)] f → L u = f a) ∧
        ∀ (Ω : Opens (EuclideanSpace ℝ ι))
          (hK : K.cellOpen ≤ Ω),
          (K.faceOpposite i).closedInterior ⊆ frontier (Ω : Set _) →
          ∀ u ∈ w1p0Submodule volume Ω p, L (W1p.restrictL hK u) = 0 := by
  let F : Simplex ℝ (EuclideanSpace ℝ ι) n := K.faceOpposite i
  let T := K.facetTrace (μ := volume) hF hp i
  let μF := (μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] :
    Measure (EuclideanSpace ℝ ι)).restrict F.closedInterior
  have hμF : μF = μHE[n].restrict F.closedInterior := by
    simp [μF, hF]
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hm := F.exists_polynomial_moment_functional k ha _
      (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n) p p.conjExponent
  -- Transport the moment functional to the measure used by the facet trace.
  rw [← Measure.euclideanHausdorffMeasure_def, ← hμF] at hm
  obtain ⟨g, hg, L, hL, hmoment⟩ := hm
  refine ⟨g, hg, L.comp T, fun u ↦ ?_, fun f hf u hu ↦ ?_, fun _ hK hface u hu ↦ ?_⟩
  · rw [ContinuousLinearMap.comp_apply, hL]
    exact congrArg (fun ν : Measure (EuclideanSpace ℝ ι) ↦ ∫ x, g x * T u x ∂ν) hμF
  · exact hmoment f hf (T u) (K.facetTrace_ae_eq_of_continuousOn hF hp i
      (contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous.continuousOn hu)
  · simp only [ContinuousLinearMap.comp_apply, T,
      K.facetTrace_restrictL_eq_zero_of_mem_w1p0Submodule hF hp i hK hface hu, map_zero]

/-- If a Sobolev facet moment with finite exponent reproduces evaluation of
degree-bounded polynomials at a point, its weight also reproduces evaluation
when integrated against the polynomials themselves on the facet. -/
theorem integral_facet_moment_eq_eval
    (K : Simplex ℝ (EuclideanSpace ℝ ι) (n + 1)) {k : ℕ}
    (hF : finrank ℝ (EuclideanSpace ℝ ι) = n + 1) {hp : p ≠ ⊤}
    (j : Fin (n + 2)) (a : EuclideanSpace ℝ ι)
    (g : polynomialsDegLE ι k)
    (T : StrongDual ℝ (W1p volume K.cellOpen p))
    (hT : ∀ u, T u = ∫ x in (K.faceOpposite j).closedInterior,
      g.val x * K.facetTrace hF hp j u x ∂μHE[n])
    (hrep : ∀ (f : polynomialsDegLE ι k) (u : W1p volume K.cellOpen p),
      W1p.value u =ᵐ[volume.restrict (K.cellOpen : Set _)] f → T u = f.val a)
    (f : polynomialsDegLE ι k) :
    (∫ x in (K.faceOpposite j).closedInterior, g.val x * f.val x ∂μHE[n]) = f.val a := by
  have hB : Bornology.IsBounded (K.cellOpen : Set (EuclideanSpace ℝ ι)) := by
    rw [K.coe_cellOpen]
    exact K.isBounded_interior_closedInterior
  let v : W1p volume K.cellOpen p := Wkp.polynomialL hB 1 k f
  have hv : W1p.value v =ᵐ[volume.restrict (K.cellOpen : Set _)] f := by
    simpa only [v, Wkp.value_one] using Wkp.value_polynomialL_ae (mu := volume) (p := p) hB 1 k f
  have htrace := K.facetTrace_ae_eq_of_continuousOn hF hp j
    (contDiff_of_mem_polynomialsDegLE (n := 0) f.property).continuous.continuousOn hv
  have htrace' : K.facetTrace hF hp j v =ᵐ[
      μHE[n].restrict (K.faceOpposite j).closedInterior] f := by
    simpa only [hF, Nat.add_sub_cancel] using htrace
  calc
    _ = T v := by
      rw [hT]
      exact integral_congr_ae (htrace'.symm.mono fun x hx ↦ congrArg (g.val x * ·) hx)
    _ = f.val a := hrep f v hv

/-- For `1 ≤ p < ∞`, the trace moment on a facet of a shape-regular cell is
bounded by `C h^(-(n + 1)/p) (‖u‖_{Lᵖ(K)} + h ‖∇u‖_{Lᵖ(K)})` when its polynomial
weight, of degree at most `k`, represents evaluation at a point of the facet.
Here `h` is the diameter of the `(n + 1)`-dimensional cell, and `C` depends only
on dimension, degree, exponent and the shape bound. -/
theorem exists_norm_integral_facet_moment_le (hp : p ≠ ⊤) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Simplex ℝ (EuclideanSpace ℝ (Fin (n + 1))) (n + 1)),
      K.cellDiam ≤ σ * K.cellInball → ∀ (i : Fin (n + 2)),
      let S := (K.faceOpposite i).closedInterior
      ∀ a ∈ S, ∀ g ∈ polynomialsDegLE (Fin (n + 1)) k,
        (∀ f ∈ polynomialsDegLE (Fin (n + 1)) k, (∫ x in S, g x * f x ∂μHE[n]) = f a) →
        ∀ u : W1p volume K.cellOpen p,
          ‖∫ x in S, g x * K.facetTrace finrank_euclideanSpace_fin hp i u x ∂μHE[n]‖ ≤
            C * K.cellDiam ^ (-(n + 1 : ℝ) * p⁻¹.toReal) *
              (‖W1p.value u‖ + K.cellDiam * ‖W1p.gradient u‖) := by
  classical
  choose C _ hmoment using fun i : Fin (n + 2) ↦
    ((refSimplex (n + 1)).faceOpposite i).exists_norm_integral_moment_map_cellMap_le k σ p
  obtain ⟨B, hB, hCB⟩ := (Finite.bddAbove_range C).exists_ge (0 : ℝ)
  obtain ⟨D, hD, htrace⟩ := exists_norm_facetTrace_le (n := n) hp σ
  refine ⟨B * D, mul_nonneg hB hD, fun K hσ i a ha g hg hrep u ↦ ?_⟩
  let w := K.facetTrace finrank_euclideanSpace_fin hp i u
  have h := hmoment i K hσ
  simp only [← faceOpposite_map, K.refSimplex_map_cellMap] at h
  have hw : MemLp w p (μHE[n].restrict (K.faceOpposite i).closedInterior) := by
    simpa only [finrank_euclideanSpace_fin, Nat.add_sub_cancel] using Lp.memLp w
  calc
    _ ≤ C i * K.cellDiam ^ (-(n : ℝ) * p⁻¹.toReal) * ‖w‖ := by
      simpa only [Lp.norm_def, finrank_euclideanSpace_fin, Nat.add_sub_cancel] using
        h a ha g hg hrep w hw
    _ ≤ (B * K.cellDiam ^ (-(n : ℝ) * p⁻¹.toReal)) *
        (D * K.cellDiam ^ (-p⁻¹.toReal) * (‖W1p.value u‖ + K.cellDiam * ‖W1p.gradient u‖)) := by
      have hh := Real.rpow_nonneg K.cellDiam_nonneg (-(n : ℝ) * p⁻¹.toReal)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hCB _ (Set.mem_range_self i)) hh)
        (by simpa only [w, one_div] using htrace K hσ i u) (norm_nonneg _) (mul_nonneg hB hh)
    _ = _ := by
      have he : -(n + 1 : ℝ) * p⁻¹.toReal = -(n : ℝ) * p⁻¹.toReal + -p⁻¹.toReal := by ring
      rw [he, Real.rpow_add K.cellDiam_pos]
      ring

end Affine.Simplex
