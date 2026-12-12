/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Analysis.Convex.Measure
import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling

/-!
# Bounds for polynomial moment weights

On a simplex, the value of a polynomial of bounded degree is controlled by its
intrinsic L² norm. On shape-regular cells and their facets, the resulting
bounds on polynomial weights control the averaging moments in the Scott–Zhang
interpolant. The diameter scaling uses
`Affine.Simplex.norm_cellJacobian_symm_le_of_cellDiam_le`.

## References

* L. R. Scott and S. Zhang, *Finite element interpolation of nonsmooth functions satisfying
  boundary conditions*, Math. Comp. 54 (1990), Lemma 3.1.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, §4.8.
-/

public section

noncomputable section

open Affine MeasureTheory Set TauCeti
open scoped ENNReal NNReal

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- If polynomial evaluations on a closed simplex are bounded by `D` times the intrinsic
L² norm, every polynomial weight of the same degree bound representing evaluation at a
point of the simplex is bounded pointwise by `D²`. It suffices to assume the
evaluation bound and the reproducing identity for the weight itself. -/
theorem norm_polynomial_moment_weight_apply_le (K : Simplex ℝ (EuclideanSpace ℝ ι) n)
    {D : ℝ} (hD : 0 ≤ D)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : AEStronglyMeasurable g (μHE[n].restrict K.closedInterior))
    (hbound : ∀ x ∈ K.closedInterior,
      ‖g x‖ ≤ D * (eLpNorm g 2 (μHE[n].restrict K.closedInterior)).toReal)
    {a : EuclideanSpace ℝ ι} (ha : a ∈ K.closedInterior)
    (hrep : (∫ x in K.closedInterior, g x * g x ∂μHE[n]) = g a)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ K.closedInterior) :
    ‖g x‖ ≤ D ^ 2 := by
  let u := (eLpNorm g 2 (μHE[n].restrict K.closedInterior)).toReal
  have hsq : u ^ 2 = g a := by
    rw [← integral_norm_sq_eq_toReal_eLpNorm_sq hg]
    simpa only [Real.norm_eq_abs, sq_abs, ← pow_two] using hrep
  have hu : u ≤ D := by
    have h := (Real.le_norm_self (g a)).trans (hbound a ha)
    rw [← hsq] at h
    have hu₀ : 0 ≤ u := ENNReal.toReal_nonneg
    nlinarith [mul_nonneg hu₀ hD]
  calc ‖g x‖ ≤ D * u := hbound x hx
    _ ≤ D ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hu hD

/-- Fix a reference simplex of dimension `m` in `d`-dimensional Euclidean space.
For every positive-dimensional shape-regular cell, polynomial weights of degree at most
`k` representing evaluation on the image of the reference simplex under the cell map
are bounded pointwise on the mapped closed simplex by `C h⁻ᵐ`, where `h` is the supporting
cell's diameter. The constant depends on the reference simplex, degree and shape bound. -/
theorem exists_norm_polynomial_moment_weight_apply_le_on_map_cellMap {d m : ℕ} [NeZero d]
    (F : Simplex ℝ (EuclideanSpace ℝ (Fin d)) m) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      K.cellDiam ≤ σ * K.cellInball →
      let S := (F.map K.cellMap K.cellMap_injective).closedInterior
      ∀ a ∈ S, ∀ g ∈ polynomialsDegLE (Fin d) k,
        (∀ f ∈ polynomialsDegLE (Fin d) k, (∫ x in S, g x * f x ∂μHE[m]) = f a) →
        ∀ x ∈ S, ‖g x‖ ≤ C / K.cellDiam ^ m := by
  obtain ⟨C, hC, href⟩ := F.exists_norm_apply_le_mul_lpNorm k (p := 2) (by norm_num)
  let b := 4 * Metric.diam (fullSimplex d) * |σ|
  have hb : 0 ≤ b := by positivity [Metric.diam_nonneg (s := fullSimplex d)]
  refine ⟨C ^ 2 * b ^ m, mul_nonneg (sq_nonneg C) (pow_nonneg hb _),
    fun K hK a ha g hg hrep x hx ↦ ?_⟩
  let L := ‖K.cellJacobian.symm.toContinuousLinearMap‖₊
  have hσ := K.pos_of_cellDiam_le_mul_cellInball hK
  have hL : (L : ℝ) ≤ b / K.cellDiam := by
    simpa only [L, coe_nnNorm, b, abs_of_pos hσ] using K.norm_cellJacobian_symm_le_of_cellDiam_le hK
  have hweight := (F.map K.cellMap K.cellMap_injective).norm_polynomial_moment_weight_apply_le
    (D := C * ((L : ℝ) ^ m) ^ (1 / 2 : ℝ)) (by positivity)
    (contDiff_of_mem_polynomialsDegLE (n := 0) hg).continuous.aestronglyMeasurable
    (fun x hx ↦ by
      simpa only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat] using
        F.norm_apply_le_mul_lpNorm_map K.antilipschitzWith_cellMap hC href hg hx)
    ha (hrep g hg) hx
  calc
    ‖g x‖ ≤ (C * ((L : ℝ) ^ m) ^ (1 / 2 : ℝ)) ^ 2 := hweight
    _ = C ^ 2 * (L : ℝ) ^ m := by
      rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    _ ≤ C ^ 2 * (b / K.cellDiam) ^ m := by gcongr
    _ = _ := by rw [div_pow, mul_div_assoc]

/-- On the image of a fixed reference `m`-simplex under the cell map of a
positive-dimensional shape-regular cell, the real value `(eLpNorm g q _).toReal` for a polynomial
weight `g` of degree at most `k` is bounded by `C h^(m (q⁻¹.toReal - 1))` when the weight reproduces
evaluation of degree-at-most-`k` polynomials at a point of that mapped closed simplex.
Here `h` is the cell diameter and `q⁻¹.toReal` is zero at `q = 0` and `q = ∞`. The constant depends
on the reference simplex, the exponent, the degree and the shape bound. -/
theorem exists_lpNorm_polynomial_moment_weight_map_cellMap_le {d m : ℕ} [NeZero d]
    (F : Simplex ℝ (EuclideanSpace ℝ (Fin d)) m) (k : ℕ) (σ : ℝ) (q : ℝ≥0∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      K.cellDiam ≤ σ * K.cellInball →
      let S := (F.map K.cellMap K.cellMap_injective).closedInterior
      ∀ a ∈ S, ∀ g ∈ polynomialsDegLE (Fin d) k,
        (∀ f ∈ polynomialsDegLE (Fin d) k, (∫ x in S, g x * f x ∂μHE[m]) = f a) →
        (eLpNorm g q (μHE[m].restrict S)).toReal ≤
          C * K.cellDiam ^ ((m : ℝ) * (q⁻¹.toReal - 1)) := by
  obtain ⟨C, hC, hbound⟩ := F.exists_norm_polynomial_moment_weight_apply_le_on_map_cellMap k σ
  let B := (d : ℝ) ^ m * (μHE[m] : Measure (EuclideanSpace ℝ (Fin d))).real F.closedInterior
  have hB : 0 ≤ B := by positivity
  let t := q⁻¹.toReal
  refine ⟨B ^ t * C, by positivity, fun K hK a ha g hg hrep ↦ ?_⟩
  let G := F.map K.cellMap K.cellMap_injective
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := μHE[m].restrict G.closedInterior
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (Measure.euclideanHausdorffMeasure_lt_top_iff.mpr
      (G.hausdorffMeasure_closedInterior_lt_top le_rfl)).ne
  have hm : μ.real univ ≤ B * K.cellDiam ^ m := by
    simpa only [μ, G, measureReal_restrict_apply_univ, B, mul_pow, mul_right_comm] using
      K.measureReal_euclideanHausdorffMeasure_closedInterior_map_cellMap_le F
  have hgq := G.memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE hg q
  have hae : ∀ᵐ x ∂μ, ‖g x‖ ≤ C / K.cellDiam ^ m :=
    (ae_restrict_mem G.isClosed_closedInterior.measurableSet).mono (hbound K hK a ha g hg hrep)
  have hnorm := hgq.norm_toLp_le_of_ae_bound
    (div_nonneg hC (pow_nonneg K.cellDiam_nonneg _)) hae
  have hμreal : (measureUnivNNReal μ : ℝ) = μ.real univ := by
    rw [Measure.real, ← coe_measureUnivNNReal μ, ENNReal.coe_toReal]
  rw [Lp.norm_toLp, hμreal, ← ENNReal.toReal_inv] at hnorm
  calc
    (eLpNorm g q μ).toReal ≤ (μ.real univ) ^ t * (C / K.cellDiam ^ m) := hnorm
    _ ≤ (B * K.cellDiam ^ m) ^ t * (C / K.cellDiam ^ m) := by
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ENNReal.toReal_nonneg hm
        ENNReal.toReal_nonneg) (div_nonneg hC (pow_nonneg K.cellDiam_nonneg _))
    _ = B ^ t * C * K.cellDiam ^ ((m : ℝ) * (t - 1)) := by
      rw [Real.mul_rpow hB (pow_nonneg K.cellDiam_nonneg _),
        ← Real.rpow_natCast_mul K.cellDiam_nonneg]
      simp only [mul_sub, mul_one, Real.rpow_sub K.cellDiam_pos, Real.rpow_natCast]
      ring

/-- For `1 ≤ p ≤ ∞`, a polynomial moment on the cell-map image of a fixed closed
`m`-simplex is bounded by `C h^(-m/p)` times the intrinsic Lᵖ norm. Its weight has degree
at most `k` and reproduces evaluation of degree-at-most-`k` polynomials at a point of the
mapped simplex. Here `h` is the diameter of the positive-dimensional shape-regular cell.
The constant depends on the reference simplex, degree, exponent and shape bound. -/
theorem exists_norm_integral_moment_map_cellMap_le {d m : ℕ} [NeZero d]
    (F : Simplex ℝ (EuclideanSpace ℝ (Fin d)) m) (k : ℕ) (σ : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      K.cellDiam ≤ σ * K.cellInball →
      let S := (F.map K.cellMap K.cellMap_injective).closedInterior
      ∀ a ∈ S, ∀ g ∈ polynomialsDegLE (Fin d) k,
        (∀ f ∈ polynomialsDegLE (Fin d) k, (∫ x in S, g x * f x ∂μHE[m]) = f a) →
        ∀ u, MemLp u p (μHE[m].restrict S) →
          ‖∫ x in S, g x * u x ∂μHE[m]‖ ≤
            C * K.cellDiam ^ (-(m : ℝ) * p⁻¹.toReal) *
              (eLpNorm u p (μHE[m].restrict S)).toReal := by
  let q := p.conjExponent
  have hexp : q⁻¹.toReal - 1 = -p⁻¹.toReal := by
    simp only [q, ENNReal.toReal_inv, ENNReal.inv_toReal_conjExponent (Fact.out : 1 ≤ p)]
    ring
  obtain ⟨C, hC, hmoment⟩ := F.exists_lpNorm_polynomial_moment_weight_map_cellMap_le k σ q
  refine ⟨C, hC, fun K hK a ha g hg hrep u hu ↦ ?_⟩
  have hgq := (F.map K.cellMap K.cellMap_injective)
    |>.memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE hg q
  have hholder := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hgq.eLpNorm_ne_top hu.eLpNorm_ne_top)
    (enorm_integral_mul_le (p := q) (q := p) (u := g) (v := u))
  have hbound := hmoment K hK a ha g hg hrep
  rw [hexp, mul_neg, ← neg_mul] at hbound
  rw [toReal_eNorm, ENNReal.toReal_mul] at hholder
  exact hholder.trans (mul_le_mul_of_nonneg_right hbound ENNReal.toReal_nonneg)

end Affine.Simplex

namespace TauCeti

/-- On a positive-dimensional shape-regular cell of diameter `h`, each degree-bounded
polynomial moment representing evaluation at a point of the closed cell is bounded
by `C h^(-d/p)` times the Lᵖ norm on the open cell. For `1 ≤ p ≤ ∞` the constant
depends only on dimension, degree, exponent and shape bound. -/
theorem exists_norm_integral_cell_moment_le (d : ℕ) [NeZero d] (k : ℕ) (σ : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      K.cellDiam ≤ σ * K.cellInball →
      ∀ a ∈ K.closedInterior, ∀ g ∈ polynomialsDegLE (Fin d) k,
        (∀ f ∈ polynomialsDegLE (Fin d) k, (∫ x in (K.cellOpen : Set _), g x * f x) = f a) →
        ∀ (u : Lp ℝ p (volume.restrict (K.cellOpen : Set _))),
          ‖∫ x in (K.cellOpen : Set _), g x * u x‖ ≤
            C * K.cellDiam ^ (-(d : ℝ) * p⁻¹.toReal) * ‖u‖ := by
  obtain ⟨C, hC, href⟩ := (refSimplex d).exists_norm_integral_moment_map_cellMap_le k σ p
  refine ⟨C, hC, fun K hK a ha g hg hrep u ↦ ?_⟩
  have h := href K hK
  simp only [K.refSimplex_map_cellMap,
    K.restrict_euclideanHausdorffMeasure_closedInterior_eq_restrict_volume_cellOpen
      finrank_euclideanSpace_fin] at h
  simpa only [Lp.norm_def] using h a ha g hg hrep u (Lp.memLp u)

end TauCeti
