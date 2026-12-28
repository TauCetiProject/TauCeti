/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.RaviartThomas.Trace
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
public import TauCeti.Geometry.Euclidean.Altitude
public import TauCeti.NumericalAnalysis.FiniteElement.TraceEstimate
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation

/-!
# Polynomial approximation with facet errors

The cell and facet L² approximation bounds for a single polynomial also apply to
Raviart–Thomas moment data in every positive dimension.

For the symmetric interior penalty method, a comparison polynomial on each cell must
approximate both the solution and its normal derivative on the facets. The first trace
controls jumps between neighbouring polynomials and the second controls the flux error.
The two squared errors carry reciprocal weights, the inverse facet diameter and the
facet diameter. Both have the same order as the squared gradient error in the cell.

We use the Sobolev trace for both quantities. Evaluating a representative of the volume
gradient on a facet would depend on the choice of representative.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, (38.15), p. 205, and Theorem 38.10, p. 206.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, Lemma 4.3.8.
-/

public section

noncomputable section

open Affine MeasureTheory MvPolynomial Set
open scoped ENNReal Gradient

namespace TauCeti

variable {n m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 2))
local notation "Cell" => Simplex ℝ E (n + 2)
local notation "Vertex" => Fin (n + 3)
local notation "tr₂(" K ")" =>
  Simplex.facetTrace (μ := volume) (p := 2) K finrank_euclideanSpace_fin ENNReal.ofNat_ne_top

private theorem facetTrace_value_error_le {K : Cell} {σ D A : ℝ}
    (hK : K.cellDiam ≤ σ * K.cellInball) (hD : 0 ≤ D) (a : Vertex)
    (v : W1p volume K.cellOpen 2)
    (ht : K.cellDiam * ‖tr₂(K) a v‖ ^ 2 ≤
      (D * (‖W1p.value v‖ + K.cellDiam * ‖W1p.gradient v‖)) ^ 2)
    (hv : ‖W1p.value v‖ ≤ K.cellDiam * A) (hg : ‖W1p.gradient v‖ ≤ A) :
    (K.faceOpposite a).cellDiam⁻¹ * ‖tr₂(K) a v‖ ^ 2 ≤ σ * (D * (A + A)) ^ 2 := by
  have hh := K.cellDiam_pos
  have : NeZero (n + 2 - 1) := ⟨by omega⟩
  have hf := (K.faceOpposite a).cellDiam_pos
  -- The facet contains an edge, so its diameter controls the cell diameter.
  have hcomp : K.cellDiam ≤ σ * (K.faceOpposite a).cellDiam := by
    obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin (n + 2 - 1 + 1))
    have h₀ := (K.faceOpposite a).point_mem_closedInterior i
    have h₁ := (K.faceOpposite a).point_mem_closedInterior j
    rw [K.faceOpposite_point_eq_point_succAbove] at h₀ h₁
    exact K.cellDiam_le_mul_cellDiam hK
      (fun he ↦ hij (Fin.cast_injective _ (Fin.succAbove_right_injective he))) h₀ h₁
  rw [inv_mul_le_iff₀ hf]
  apply le_of_mul_le_mul_left _ hh
  calc
    _ ≤ (D * (K.cellDiam * A + K.cellDiam * A)) ^ 2 := ht.trans (by gcongr)
    _ = K.cellDiam * K.cellDiam * (D * (A + A)) ^ 2 := by ring
    _ ≤ K.cellDiam * (σ * (K.faceOpposite a).cellDiam) * (D * (A + A)) ^ 2 := by gcongr
    _ = _ := by ring

private theorem facetTrace_normal_error_le {K : Cell} {D A : ℝ} (hD : 0 ≤ D)
    (a : Vertex) (w : Wkp volume K.cellOpen 2 (m + 2))
    (ht : ∀ v : W1p volume K.cellOpen 2, K.cellDiam * ‖tr₂(K) a v‖ ^ 2 ≤
      (D * (‖W1p.value v‖ + K.cellDiam * ‖W1p.gradient v‖)) ^ 2)
    (hg : Wkp.seminorm (m + 2) 1 (by omega) w ≤ A)
    (hhess : K.cellDiam * Wkp.seminorm (m + 2) 2 (by omega) w ≤ A) :
    (K.faceOpposite a).cellDiam *
      ‖tr₂(K) a (Wkp.firstOrder m (Wkp.lineDerivL (K.facetNormal a) (m + 1) w))‖ ^ 2 ≤
        (D * (A + A)) ^ 2 := by
  have hf : (K.faceOpposite a).cellDiam ≤ K.cellDiam := by
    rw [Simplex.cellDiam_def, Simplex.cellDiam_def]
    exact Metric.diam_mono (K.closedInterior_faceOpposite_subset_closedInterior a)
      K.isCompact_closedInterior.isBounded
  have h₀ := Wkp.seminorm_lineDerivL_le (K.facetNormal a) (Nat.zero_le (m + 1)) w
  have h₁ := Wkp.seminorm_lineDerivL_le (K.facetNormal a) (Nat.succ_pos m) w
  rw [K.norm_facetNormal, one_mul, Wkp.seminorm_zero_apply] at h₀
  rw [K.norm_facetNormal, one_mul, Wkp.seminorm_one_apply] at h₁
  refine (mul_le_mul_of_nonneg_right hf (sq_nonneg _)).trans ((ht _).trans ?_)
  rw [Wkp.value_firstOrder]
  have hh := K.cellDiam_nonneg
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (add_le_add (h₀.trans hg) ((mul_le_mul_of_nonneg_left h₁ hh).trans hhess)) hD) 2

private theorem exists_sq_facetTrace_le (σ : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin (n + 1))) (n + 1),
      K.cellDiam ≤ σ * K.cellInball → ∀ (a : Fin (n + 2)) (v : W1p volume K.cellOpen 2),
        K.cellDiam * ‖tr₂(K) a v‖ ^ 2 ≤
          (D * (‖W1p.value v‖ + K.cellDiam * ‖W1p.gradient v‖)) ^ 2 := by
  obtain ⟨D, hD, htrace⟩ := exists_norm_facetTrace_le (n := n) (p := 2)
    ENNReal.ofNat_ne_top σ
  refine ⟨D, hD, fun K hK a v ↦ ?_⟩
  have hh := K.cellDiam_pos
  have h := htrace K hK a v
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    Real.rpow_neg hh.le, ← Real.sqrt_eq_rpow] at h
  rw [← div_eq_mul_inv, div_mul_eq_mul_div] at h
  conv_lhs => rw [← Real.sq_sqrt hh.le, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ((mul_comm _ _).trans_le
    ((le_div_iff₀ (Real.sqrt_pos.2 hh)).1 h)) 2

private theorem exists_approximation_facetTrace_le (σ : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Cell, K.cellDiam ≤ σ * K.cellInball →
      ∀ u : Wkp volume K.cellOpen 2 (m + 2),
        ∃ q : MvPolynomial (Fin (n + 2)) ℝ, q.totalDegree ≤ m + 1 ∧
          ∃ w : Wkp volume K.cellOpen 2 (m + 2),
            Wkp.value (m + 2) (u - w) =ᵐ[volume.restrict (K.cellOpen : Set E)]
              polynomialEvalₗ _ q ∧
            ‖W1p.gradient (Wkp.firstOrder (m + 1) w)‖ ^ 2 +
              ∑ a : Vertex, ((K.faceOpposite a).cellDiam⁻¹ *
                ‖tr₂(K) a (Wkp.firstOrder (m + 1) w)‖ ^ 2 +
                (K.faceOpposite a).cellDiam *
                ‖tr₂(K) a (Wkp.firstOrder m (Wkp.lineDerivL (K.facetNormal a) (m + 1) w))‖ ^ 2) ≤
              C * (K.cellDiam ^ (m + 1) * Wkp.seminorm (m + 2) (m + 2) le_rfl u) ^ 2 := by
  obtain ⟨B, _, happrox⟩ := exists_bramble_hilbert_of_cellDiam_le (d := n + 2) (p := 2) σ (m + 1)
  obtain ⟨D, hD, htrace⟩ := exists_sq_facetTrace_le (n := n + 1) σ
  refine ⟨(1 + (n + 3) * (|σ| + 1) * (2 * D) ^ 2) * B ^ 2, by positivity, fun K hK u ↦ ?_⟩
  have htr := htrace K hK
  obtain ⟨f, hf, w, hw, hsem⟩ := happrox K hK u
  obtain ⟨q, hq, rfl⟩ := (mem_polynomialsDegLE_iff _).mp hf
  refine ⟨q, hq, w, ?_, ?_⟩
  · filter_upwards [Wkp.value_sub_ae _ u w, hw] with x hx hx'
    rw [hx, Pi.sub_apply, hx', sub_sub_cancel]
  let A := B * K.cellDiam ^ (m + 1) * Wkp.seminorm (m + 2) (m + 2) le_rfl u
  have hv : ‖W1p.value (Wkp.firstOrder (m + 1) w)‖ ≤ K.cellDiam * A := by
    rw [Wkp.value_firstOrder, ← Wkp.seminorm_zero_apply _ (Nat.zero_le _)]
    exact (hsem 0 (by omega)).trans_eq (by simp only [Nat.sub_zero, pow_succ, A]; ring)
  have hg : Wkp.seminorm (m + 2) 1 (by omega) w ≤ A := hsem 1 (by omega)
  have hhess : K.cellDiam * Wkp.seminorm (m + 2) 2 (by omega) w ≤ A :=
    (mul_le_mul_of_nonneg_left (hsem 2 (by omega)) K.cellDiam_nonneg).trans_eq
      (by simp only [A, show m + 1 + 1 - 2 = m by omega, pow_succ]; ring)
  have hg' : ‖W1p.gradient (Wkp.firstOrder (m + 1) w)‖ ≤ A := by
    rwa [Wkp.seminorm_one_apply] at hg
  calc
    _ ≤ A ^ 2 + ∑ _a : Vertex, (|σ| * (D * (A + A)) ^ 2 + (D * (A + A)) ^ 2) := by
      refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) hg' 2) (Finset.sum_le_sum fun a _ ↦ ?_)
      exact add_le_add ((facetTrace_value_error_le hK hD a _ (htr a _) hv hg').trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)))
        (facetTrace_normal_error_le hD a w (htr a) hg hhess)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      dsimp [A]
      ring

private theorem integral_facetTrace_sub_sq {K : Simplex ℝ (EuclideanSpace ℝ (Fin (n + 1))) (n + 1)}
    (a : Fin (n + 2))
    {u v : W1p volume K.cellOpen 2} {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : Continuous f)
    (hv : W1p.value v =ᵐ[volume.restrict (K.cellOpen : Set _)] f) :
    (∫ x in (K.faceOpposite a).closedInterior, (tr₂(K) a u x - f x) ^ 2 ∂μHE[n]) =
      ‖tr₂(K) a (u - v)‖ ^ 2 := by
  rw [map_sub]
  symm
  apply L2.norm_sq_eq_integral_sq_of_ae_eq
  filter_upwards [Lp.coeFn_sub (tr₂(K) a u) (tr₂(K) a v),
    K.facetTrace_ae_eq_of_continuousOn finrank_euclideanSpace_fin ENNReal.ofNat_ne_top a
      hf.continuousOn hv] with x h₁ h₂
  exact h₁.trans (congrArg (tr₂(K) a u x - ·) h₂)

/-- On shape-regular simplices of dimension at least two, a single polynomial of degree
at most `m + 1` approximates an `H^{m+2}` function to order `m + 1` in the augmented energy
norm. The estimate includes every facet, with the squared value error divided by the
facet diameter and the squared normal derivative error multiplied by it. The constant
is uniform in the cell and depends only on the dimension, order and shape bound. -/
theorem exists_polynomial_sipg_approximation (σ : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Cell, K.cellDiam ≤ σ * K.cellInball →
      ∀ u : Wkp volume K.cellOpen 2 (m + 2),
        ∃ q : MvPolynomial (Fin (n + 2)) ℝ, q.totalDegree ≤ m + 1 ∧
          (∫ x in K.closedInterior, ‖W1p.gradient (Wkp.firstOrder (m + 1) u) x -
            ∇ (polynomialEvalₗ _ q) x‖ ^ 2) +
          ∑ a : Vertex, ((K.faceOpposite a).cellDiam⁻¹ *
            (∫ x in (K.faceOpposite a).closedInterior,
              (tr₂(K) a (Wkp.firstOrder (m + 1) u) x - polynomialEvalₗ _ q x) ^ 2 ∂μHE[n + 1]) +
            (K.faceOpposite a).cellDiam *
            ∫ x in (K.faceOpposite a).closedInterior,
              (K.normalDerivTrace finrank_euclideanSpace_fin ENNReal.ofNat_ne_top a u x -
                normalComp (polyGradient q) (K.facetNormal a) x) ^ 2 ∂μHE[n + 1]) ≤
          C * (K.cellDiam ^ (m + 1) * Wkp.seminorm (m + 2) (m + 2) le_rfl u) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_approximation_facetTrace_le (n := n) σ m
  refine ⟨C, hC, fun K hK u ↦ ?_⟩
  obtain ⟨q, hq, w, hw, he⟩ := h K hK u
  refine ⟨q, hq, le_trans (le_of_eq ?_) he⟩
  have hc : ContDiff ℝ 1 (polynomialEvalₗ _ q) := q.contDiff_polynomialEvalₗ
  have hv : W1p.value (Wkp.firstOrder (m + 1) (u - w)) =ᵐ[volume.restrict (K.cellOpen : Set E)]
      polynomialEvalₗ _ q := by rwa [Wkp.value_firstOrder]
  congr 1
  · rw [K.convex_closedInterior.restrict_eq_restrict_interior volume, ← K.coe_cellOpen]
    symm
    apply Lp.norm_sq_eq_integral_of_ae_eq
    have hg := W1p.gradient_ae_eq_of_contDiffOn _ hc.contDiffOn hv
    rw [Wkp.firstOrder_sub] at hg
    filter_upwards [hg, W1p.gradient_sub_ae (Wkp.firstOrder (m + 1) u)
      (Wkp.firstOrder (m + 1) w)] with x hx hy
    rw [← hx, hy, Pi.sub_apply, sub_sub_cancel]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hn := Wkp.value_lineDerivL_ae_eq_of_contDiffOn _ _ (K.facetNormal a) hc.contDiffOn hw
    rw [← Wkp.value_firstOrder] at hn
    have hn' : W1p.value (Wkp.firstOrder m (Wkp.lineDerivL (K.facetNormal a) (m + 1)
        (u - w))) =ᵐ[volume.restrict (K.cellOpen : Set E)]
        normalComp (polyGradient q) (K.facetNormal a) := by
      filter_upwards [hn] with x hx
      rw [hx, q.fderiv_polynomialEvalₗ_apply, normalComp_def]
      simp only [polyGradient_apply, mul_comm]
    rw [K.normalDerivTrace_apply, integral_facetTrace_sub_sq a hc.continuous hv,
      integral_facetTrace_sub_sq a (continuous_normalComp _ _) hn']
    rw [← Wkp.firstOrder_sub, sub_sub_cancel, ← Wkp.firstOrder_sub, ← map_sub, sub_sub_cancel]

/-- On a shape-regular simplex of positive dimension a single degree-`m` polynomial
approximates an `H^{m+1}` function to order `m + 1` in L² and to order `m + 1/2` in L² on
each facet. The same estimates apply to the components of a flux field. -/
theorem exists_polynomial_approximation_facetTrace (σ : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin (n + 1))) (n + 1),
      K.cellDiam ≤ σ * K.cellInball → ∀ u : Wkp volume K.cellOpen 2 (m + 1),
      ∃ q : MvPolynomial (Fin (n + 1)) ℝ, q.totalDegree ≤ m ∧
        (∫ x in K.closedInterior, (Wkp.value (m + 1) u x - polynomialEvalₗ _ q x) ^ 2) ≤
          C * (K.cellDiam ^ (m + 1) * Wkp.seminorm (m + 1) (m + 1) le_rfl u) ^ 2 ∧
        ∀ a, K.cellDiam * (∫ x in (K.faceOpposite a).closedInterior,
          (tr₂(K) a (Wkp.firstOrder m u) x - polynomialEvalₗ _ q x) ^ 2 ∂μHE[n]) ≤
          C * (K.cellDiam ^ (m + 1) * Wkp.seminorm (m + 1) (m + 1) le_rfl u) ^ 2 := by
  obtain ⟨B, _, happrox⟩ := exists_bramble_hilbert_of_cellDiam_le (d := n + 1) (p := 2) σ m
  obtain ⟨D, hD, ht⟩ := exists_sq_facetTrace_le (n := n) σ
  refine ⟨max (B ^ 2) ((2 * D * B) ^ 2), by positivity, fun K hK u ↦ ?_⟩
  obtain ⟨f, hf, w, hw, hsem⟩ := happrox K hK u
  obtain ⟨q, hq, rfl⟩ := (mem_polynomialsDegLE_iff _).mp hf
  let A := B * K.cellDiam ^ (m + 1) * Wkp.seminorm (m + 1) (m + 1) le_rfl u
  have hv : ‖Wkp.value (m + 1) w‖ ≤ A := by
    rw [← Wkp.seminorm_zero_apply _ (Nat.zero_le _)]
    exact hsem 0 (Nat.zero_le _)
  refine ⟨q, hq, ?_, fun a ↦ ?_⟩
  · rw [K.convex_closedInterior.restrict_eq_restrict_interior volume, ← K.coe_cellOpen,
      ← L2.norm_sq_eq_integral_sq_of_ae_eq hw]
    refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans ?_
    dsimp [A]
    rw [mul_assoc, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hp : W1p.value (Wkp.firstOrder m (u - w)) =ᵐ[volume.restrict (K.cellOpen : Set _)]
      polynomialEvalₗ _ q := by
    rw [Wkp.value_firstOrder]
    filter_upwards [Wkp.value_sub_ae _ u w, hw] with x hx he
    rw [hx, Pi.sub_apply, he, sub_sub_cancel]
  rw [integral_facetTrace_sub_sq a (q.contDiff_polynomialEvalₗ (n := 0)).continuous hp,
    Wkp.firstOrder_sub, sub_sub_cancel]
  have hg := hsem 1 (Nat.succ_pos m)
  rw [Wkp.seminorm_one_apply, Nat.add_sub_cancel] at hg
  have hg' : K.cellDiam * ‖W1p.gradient (Wkp.firstOrder m w)‖ ≤ A :=
    (mul_le_mul_of_nonneg_left hg K.cellDiam_nonneg).trans_eq (by dsimp [A]; rw [pow_succ]; ring)
  refine (ht K hK a (Wkp.firstOrder m w)).trans ?_
  rw [Wkp.value_firstOrder]
  have hh := K.cellDiam_nonneg
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (add_le_add hv hg') hD) 2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  dsimp [A]
  exact le_of_eq (by ring)

end TauCeti
