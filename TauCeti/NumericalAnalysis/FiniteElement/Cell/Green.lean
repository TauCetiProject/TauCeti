/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Simplex
public import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Green
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Green's identity for a Sobolev field against a polynomial

Testing the sum of the diagonal weak derivatives against a polynomial on a simplex
requires just the normal moments of the facet traces and the cell moments against
the formal gradient. These are precisely the data available in flux interpolation.
-/

public section

open MeasureTheory MvPolynomial TauCeti
open scoped RealInnerProductSpace

namespace Affine.Simplex

variable {n : ℕ} {p : ENNReal} [Fact (1 ≤ p)]

/-- A function in Lᵖ of the open cell is integrable on the closed simplex for `p ≥ 1`. -/
theorem integrableOn_closedInterior_of_memLp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] {μ : Measure E} [μ.IsAddHaarMeasure]
    (K : Simplex ℝ E n) {f : E → F} (hf : MemLp f p (μ.restrict (K.cellOpen : Set E))) :
    IntegrableOn f K.closedInterior μ := by
  have : IsFiniteMeasure (μ.restrict K.closedInterior) :=
    isFiniteMeasure_restrict.mpr K.isCompact_closedInterior.measure_lt_top.ne
  rw [coe_cellOpen, ← K.convex_closedInterior.restrict_eq_restrict_interior μ] at hf
  exact hf.integrable Fact.out

/-- A Sobolev trace is integrable for surface measure on each closed facet. -/
theorem integrableOn_facetTrace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (K : Simplex ℝ E (n + 1)) (hE : Module.finrank ℝ E = n + 1) (hp : p ≠ ⊤)
    (a : Fin (n + 2)) (u : W1p μ K.cellOpen p) :
    IntegrableOn (K.facetTrace hE hp a u) (K.faceOpposite a).closedInterior μHE[n] := by
  have : IsFiniteMeasure ((μHE[n] : Measure E).restrict (K.faceOpposite a).closedInterior) :=
    isFiniteMeasure_restrict.mpr (Measure.euclideanHausdorffMeasure_lt_top_iff.mpr
      ((K.faceOpposite a).hausdorffMeasure_closedInterior_lt_top le_rfl)).ne
  exact (Lp.memLp _).integrable Fact.out

variable {ι : Type*} [Fintype ι] (K : Simplex ℝ (EuclideanSpace ℝ ι) (n + 1))
  (hE : Module.finrank ℝ (EuclideanSpace ℝ ι) = n + 1) (hp : p ≠ ⊤)

local notation "E" => EuclideanSpace ℝ ι
local notation "ev" => polynomialEvalₗ ι

private theorem setIntegral_gradient_mul_polynomialEvalₗ (u : W1p volume K.cellOpen p)
    (l : ι) (q : MvPolynomial ι ℝ) :
    (∫ x in K.closedInterior, W1p.gradient u x l * ev q x) =
      (∑ a, ∫ x in (K.faceOpposite a).closedInterior,
        K.facetNormal a l * K.facetTrace hE hp a u x * ev q x ∂μHE[n]) -
      ∫ x in K.closedInterior, W1p.value u x * ev (pderiv l q) x := by
  classical
  have hq : ContDiff ℝ 1 (ev q) := q.contDiff_polynomialEvalₗ
  have h := K.setIntegral_trace_fderiv_mul_eq_sum_facetTrace_sub hE hp
    (w := fun x ↦ ev q x • EuclideanSpace.single l 1)
    (fun _ _ ↦ (hq.smul contDiff_const).contDiffAt) u
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
  have hd (x : E) := trace_fderiv_smul_const (hq.differentiable one_ne_zero x)
    (EuclideanSpace.single l 1)
  simp only [hd, fderiv_polynomialEvalₗ_single, real_inner_smul_left,
    EuclideanSpace.inner_single_left, map_one, one_mul] at h
  simp_rw [mul_comm (ev q _), mul_comm (ev (pderiv l q) _), mul_right_comm _ (ev q _)] at h
  exact h

/-- Green's identity for a Sobolev field tested against a polynomial. The normal trace
is expressed componentwise and the volume term uses the formal partial derivatives. -/
theorem setIntegral_sum_gradient_mul_polynomialEvalₗ_eq_sum_sub
    (u : ι → W1p volume K.cellOpen p) (q : MvPolynomial ι ℝ) :
    (∫ x in K.closedInterior, (∑ l, W1p.gradient (u l) x l) * ev q x) =
      (∑ a, ∫ x in (K.faceOpposite a).closedInterior,
        (∑ l, K.facetNormal a l * K.facetTrace hE hp a (u l) x) * ev q x ∂μHE[n]) -
      ∫ x in K.closedInterior, ∑ l, W1p.value (u l) x * ev (pderiv l q) x := by
  classical
  have hg (l : ι) : IntegrableOn (fun x ↦ W1p.gradient (u l) x l) K.closedInterior := by
    apply K.integrableOn_closedInterior_of_memLp (p := p)
    simpa only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] using
      (Lp.memLp (W1p.gradient (u l))).inner_const (𝕜 := ℝ) (EuclideanSpace.single l (1 : ℝ))
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun l _ ↦ (hg l).mul_polynomialEvalₗ q,
    integral_finsetSum _ fun l _ ↦
      (K.integrableOn_closedInterior_of_memLp (Lp.memLp (W1p.value (u l)))).mul_polynomialEvalₗ
        (pderiv l q)]
  simp_rw [K.setIntegral_gradient_mul_polynomialEvalₗ hE hp]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  exact congrArg (· - _) (Finset.sum_congr rfl fun a _ ↦
    (integral_finsetSum _ fun l _ ↦
      IntegrableOn.mul_polynomialEvalₗ
        ((K.integrableOn_facetTrace hE hp a (u l)).const_mul (K.facetNormal a l)) q).symm)

end Affine.Simplex
