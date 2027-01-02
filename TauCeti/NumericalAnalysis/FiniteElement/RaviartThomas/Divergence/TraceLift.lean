/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Divergence.Lift
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import TauCeti.Analysis.MvPolynomial.Divergence
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.NumericalAnalysis.FiniteElement.InverseEstimate
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Flux

/-!
# Raviart–Thomas fields with prescribed normal traces and divergence

On a simplex `K` let `g a` be a polynomial of degree at most `k` for every facet `F_a`, and let `p`
be a polynomial of degree at most `k` on `K`. By the divergence theorem, a field with normal
component `g a` on `F_a` and divergence `p` can exist only if `∫_K p = ∑_a ∫_{F_a} g a`. This file
shows that this condition is sufficient in the Raviart–Thomas space of degree `k`, with the bound

`‖v‖²_K ≤ A (h_K² ‖p‖²_K + h_K ∑_a ‖g a‖²_{F_a})`,

where `A` depends only on the dimension, on `k` and on the shape-regularity constant `σ` in
`h_K ≤ σ ρ_K`.

The normal traces are lifted by the explicit field `∑_a (r_a / H_a) (x - v_a)`, where `v_a` is the
vertex opposite `F_a`, `H_a` is its height, and `r_a` extends `g a` to `K` without new values. The
divergence is then corrected by a field with zero normal traces.

## Main results

* `Affine.Simplex.exists_raviartThomas_normalComp_eq`: lifting of the normal traces.
* `Affine.Simplex.exists_raviartThomas_normalComp_polyDivergence_eq`: lifting of normal traces and
  divergence.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Chapter 14 (Raviart–Thomas elements).
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Lemma 52.9, p. 401 (use in local flux equilibration).
-/

public section

noncomputable section

open MeasureTheory MvPolynomial Set TauCeti
open scoped RealInnerProductSpace

namespace Affine.Simplex

section

variable {ι : Type*} [Fintype ι] {d k : ℕ} [NeZero d] (K : Simplex ℝ (EuclideanSpace ℝ ι) d)

local notation "E" => EuclideanSpace ℝ ι
local notation "P" => MvPolynomial ι ℝ

/-- The field `∑_a (r_a / H_a) (x - v_a)`, where `v_a` are the vertices and `H_a` the heights, has
normal component `r_a` on the facet opposite `v_a`. -/
private theorem exists_raviartThomas_sum_sq_le {σ : ℝ} (hσ : K.cellDiam ≤ σ * K.cellInball)
    {r : Fin (d + 1) → P} (hr : ∀ a, (r a).totalDegree ≤ k) :
    ∃ v ∈ raviartThomas ι ℝ k,
      (∀ a, ∀ x ∈ (K.faceOpposite a).closedInterior,
        normalComp v (K.facetNormal a) x = polynomialEvalₗ ι (r a) x) ∧
      ∀ x ∈ K.closedInterior, ∑ l, polynomialEvalₗ ι (v l) x ^ 2 ≤
        (d + 1) * σ ^ 2 * ∑ a, polynomialEvalₗ ι (r a) x ^ 2 := by
  let v : ι → P := ∑ a, (K.height a)⁻¹ • (xMul (r a) - fun l ↦ K.points a l • r a)
  have hv (x : E) : (WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (v l) x : E) =
      ∑ a, ((K.height a)⁻¹ * polynomialEvalₗ ι (r a) x) • (x - K.points a) := by
    ext l
    simp only [v, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, xMul_apply, map_sum,
      map_sub, polynomialEvalₗ_apply, map_mul, eval_X, smul_eval, WithLp.ofLp_sum, smul_eq_mul,
      PiLp.smul_apply, PiLp.sub_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  refine ⟨v, ?_, fun a x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (sub_mem
      (xMul_mem_raviartThomas_of_totalDegree_le (hr a))
      (polyFieldsTotalDegreeLE_le_raviartThomas k (mem_polyFieldsTotalDegreeLE.2 fun l ↦
        (totalDegree_smul_le _ _).trans (hr a))))
  · -- At `x` the field is the flux field with the total fluxes `|F_b| r_b(x)`.
    have hflux := K.polynomialEvalₗ_raviartThomasOfFlux
      (fun b ↦ (K.faceOpposite b).volume * polynomialEvalₗ ι (r b) x) x
    have hcoef (b : Fin (d + 1)) : (K.faceOpposite b).volume * polynomialEvalₗ ι (r b) x /
        (d * K.volume) = (K.height b)⁻¹ * polynomialEvalₗ ι (r b) x := by
      rw [K.volume_eq b]
      field_simp [(K.height_pos b).ne', (K.faceOpposite b).volume_pos.ne', NeZero.ne (d : ℝ)]
    simp only [hcoef] at hflux
    rw [normalComp_eq_inner, hv, ← hflux, ← normalComp_eq_inner,
      K.normalComp_raviartThomasOfFlux _ a hx,
      mul_div_cancel_left₀ _ (K.faceOpposite a).volume_pos.ne']
  · rw [← EuclideanSpace.real_norm_sq_eq
      (WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (v l) x), hv]
    calc
      _ ≤ (∑ a, σ * |polynomialEvalₗ ι (r a) x|) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le _ fun a _ ↦ ?_) 2
        have hK := K.height_pos a
        have hdist := K.dist_le_cellDiam hx (K.point_mem_closedInterior a)
        rw [dist_eq_norm] at hdist
        rw [norm_smul, norm_mul, norm_inv, Real.norm_of_nonneg hK.le, Real.norm_eq_abs,
          mul_right_comm]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [inv_mul_le_iff₀ hK, mul_comm]
        exact hdist.trans (K.cellDiam_le_mul_height hσ a)
      _ ≤ (d + 1) * ∑ a, (σ * |polynomialEvalₗ ι (r a) x|) ^ 2 := by
        simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun a ↦ σ * |polynomialEvalₗ ι (r a) x|))
      _ = _ := by simp only [mul_pow, sq_abs, ← Finset.mul_sum, mul_assoc]

omit [NeZero d] in
/-- The Lebesgue measure of a cell is at most its volume. If the cell is not full-dimensional, it is
zero. -/
private theorem measureReal_closedInterior_le_volume :
    (MeasureTheory.volume : Measure E).real K.closedInterior ≤ K.volume := by
  by_cases h : affineSpan ℝ (range K.points) = ⊤
  · refine (K.volume_eq_volume_real_closedInterior ?_).ge
    have := K.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.1 h
    simpa using this.symm
  · rw [measureReal_def, measure_mono_null K.closedInterior_subset_affineSpan
      (Measure.addHaar_affineSubspace _ _ h), ENNReal.toReal_zero]
    exact K.volume_pos.le

/-- **Lifting normal traces.** On a shape-regular cell, polynomials of degree at most `k` on the
facets are the normal components of a Raviart–Thomas field of degree `k`, whose squared L² norm is
at most a constant times the cell diameter times the sum of the squared L² norms on the facets. -/
theorem exists_raviartThomas_normalComp_eq (k : ℕ) (σ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ K : Simplex ℝ E d, K.cellDiam ≤ σ * K.cellInball →
      ∀ g : Fin (d + 1) → P, (∀ a, (g a).totalDegree ≤ k) →
        ∃ v ∈ raviartThomas ι ℝ k,
          (∀ a, ∀ x ∈ (K.faceOpposite a).closedInterior,
            normalComp v (K.facetNormal a) x = polynomialEvalₗ ι (g a) x) ∧
          (∫ x in K.closedInterior, ∑ l, polynomialEvalₗ ι (v l) x ^ 2) ≤
            A * K.cellDiam * ∑ a, ∫ x in (K.faceOpposite a).closedInterior,
              polynomialEvalₗ ι (g a) x ^ 2 ∂μHE[d - 1] := by
  obtain ⟨C, hC, hsup⟩ := exists_sq_le_mul_setAverage_sq (d - 1) k
  refine ⟨(d + 1) * σ ^ 2 * C / d, by positivity, fun K hσ g hg ↦ ?_⟩
  choose r hr hrF hrK using fun a ↦ K.exists_polynomial_extension_of_faceOpposite a (hg a)
  obtain ⟨v, hv, hvn, hvle⟩ := K.exists_raviartThomas_sum_sq_le hσ hr
  refine ⟨v, hv, fun a x hx ↦ by rw [hvn a x hx, hrF a x hx], ?_⟩
  let G a := ∫ x in (K.faceOpposite a).closedInterior,
    polynomialEvalₗ ι (g a) x ^ 2 ∂μHE[d - 1]
  have hG (a) : 0 ≤ G a := integral_nonneg fun _ ↦ sq_nonneg _
  have hpt : ∀ x ∈ K.closedInterior, ∑ l, polynomialEvalₗ ι (v l) x ^ 2 ≤
      (d + 1) * σ ^ 2 * ∑ a, C * (G a / (K.faceOpposite a).volume) := by
    intro x hx
    refine (hvle x hx).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_)
      (by positivity))
    obtain ⟨y, hy, he⟩ := hrK a x hx
    rw [he]
    refine (hsup (K.faceOpposite a) _
      ((polynomialEvalₗ_mem_polynomialsDegLE_iff ι k _).mpr (hg a)) y hy).trans_eq ?_
    rw [setAverage_eq, ← volume_eq_euclideanHausdorffMeasure_real_closedInterior,
      smul_eq_mul, div_eq_inv_mul]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const
    (C := (d + 1) * σ ^ 2 * ∑ a, C * (G a / (K.faceOpposite a).volume))
    K.isCompact_closedInterior.measure_lt_top fun x hx ↦ ?_).trans ?_
  · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact hpt x hx
  · refine (mul_le_mul_of_nonneg_left K.measureReal_closedInterior_le_volume
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦ mul_nonneg hC
        (div_nonneg (hG a) (K.faceOpposite a).volume_pos.le)))).trans ?_
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hle := K.height_le_cellDiam a
    rw [K.volume_eq a]
    have _hF := (K.faceOpposite a).volume_pos
    have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
    have _hG := hG a
    calc _ = (d + 1) * σ ^ 2 * C / d * K.height a * G a := by field_simp
      _ ≤ (d + 1) * σ ^ 2 * C / d * K.cellDiam * G a := by gcongr

end

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => MvPolynomial (Fin d) ℝ

/-- **Correcting the divergence.** On a shape-regular cell the divergence of a field of `RT_k` can
be changed to any polynomial of degree at most `k` with the same integral, by adding a field with
zero normal traces. -/
private theorem exists_raviartThomas_polyDivergence_add_eq (k : ℕ) (σ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ K : Simplex ℝ E d, K.cellDiam ≤ σ * K.cellInball →
      ∀ v ∈ raviartThomas (Fin d) ℝ k, ∀ p : P, p.totalDegree ≤ k →
        (∫ x in K.closedInterior, polynomialEvalₗ (Fin d) p x) =
          ∫ x in K.closedInterior, polynomialEvalₗ (Fin d) (polyDivergence v) x →
        ∃ w ∈ raviartThomas (Fin d) ℝ k,
          (∀ a, ∀ x ∈ (K.faceOpposite a).closedInterior, normalComp w (K.facetNormal a) x = 0) ∧
          polyDivergence (v + w) = p ∧
          (∫ x in K.closedInterior, ∑ l, polynomialEvalₗ (Fin d) (w l) x ^ 2) ≤
            A * (K.cellDiam ^ 2 * (∫ x in K.closedInterior, polynomialEvalₗ (Fin d) p x ^ 2) +
              ∫ x in K.closedInterior, ∑ l, polynomialEvalₗ (Fin d) (v l) x ^ 2) := by
  obtain ⟨B, hB, hdiv⟩ := exists_sq_cellDiam_mul_setIntegral_polyDivergence_sq_le (d := d) (k + 1) σ
  obtain ⟨D, hD, hbubble⟩ := exists_raviartThomasBubble_polyDivergence_eq (d := d) k
  refine ⟨2 * D * (1 + B), by positivity, fun K hK v hv p hp hint ↦ ?_⟩
  have hI {f : E → ℝ} (hf : Continuous f) : IntegrableOn f K.closedInterior :=
    hf.continuousOn.integrableOn_compact K.isCompact_closedInterior
  have hc (r : P) := (r.contDiff_polynomialEvalₗ (n := 0)).continuous
  obtain ⟨w, hw, hwdiv, hwle⟩ := hbubble K (p - polyDivergence v)
    ((totalDegree_sub _ _).trans (max_le hp ((mem_restrictTotalDegree _ _ _).mp
      (map_polyDivergence_raviartThomas_le k ⟨v, hv, rfl⟩)))) (by
      simp only [map_sub, Pi.sub_apply]
      rw [integral_sub (hI (hc _)) (hI (hc _)), hint, sub_self])
  obtain ⟨hwRT, hwn⟩ := K.mem_raviartThomasBubble.mp hw
  refine ⟨w, hwRT, fun a x hx ↦ hwn a hx, by rw [map_add, hwdiv, add_sub_cancel], ?_⟩
  have hwle' : ∫ x in K.closedInterior, ∑ l, polynomialEvalₗ (Fin d) (w l) x ^ 2 ≤
      D * K.cellDiam ^ 2 * ∫ x in K.closedInterior,
        polynomialEvalₗ (Fin d) (p - polyDivergence v) x ^ 2 := by
    rw [K.sum_polynomialL2_eq_setIntegral_norm_sq] at hwle
    simpa only [EuclideanSpace.real_norm_sq_eq, polynomialL2_apply,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume, ← sq] using hwle
  have hsub : ∫ x in K.closedInterior, polynomialEvalₗ (Fin d) (p - polyDivergence v) x ^ 2 ≤
      2 * (∫ x in K.closedInterior, polynomialEvalₗ (Fin d) p x ^ 2) +
        2 * ∫ x in K.closedInterior, polynomialEvalₗ (Fin d) (polyDivergence v) x ^ 2 := by
    simpa [← sub_eq_add_neg] using MeasureTheory.setIntegral_norm_add_sq_le
      (hI ((hc p).norm.pow 2)) (hI ((hc (polyDivergence v)).neg.norm.pow 2))
  have hdiv' := hdiv K hK v (mem_polyFieldsTotalDegreeLE.1
    (raviartThomas_le_polyFieldsTotalDegreeLE_succ k hv))
  have hV : 0 ≤ ∫ x in K.closedInterior, ∑ l, polynomialEvalₗ (Fin d) (v l) x ^ 2 :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ : 0 ≤ ∫ x in K.closedInterior, polynomialEvalₗ (Fin d) p x ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  refine (hwle'.trans (mul_le_mul_of_nonneg_left hsub (by positivity))).trans ?_
  linarith [mul_le_mul_of_nonneg_left hdiv' (by positivity : 0 ≤ 2 * D), mul_nonneg hD hV,
    mul_nonneg (mul_nonneg hD hB) (mul_nonneg (sq_nonneg K.cellDiam) hQ)]

/-- **Lifting normal traces and a divergence.** On a shape-regular cell let polynomials of degree at
most `k` be given on the cell and on its facets, where the integral of the first is the sum of the
integrals of the others. They are the divergence and the normal traces of a field of `RT_k`, and
the squared L² norm of the field is bounded by that of the divergence, times the squared cell
diameter, and those of the traces, times the cell diameter. -/
theorem exists_raviartThomas_normalComp_polyDivergence_eq (k : ℕ) (σ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ K : Simplex ℝ E d, K.cellDiam ≤ σ * K.cellInball →
      ∀ (g : Fin (d + 1) → P) (p : P), (∀ a, (g a).totalDegree ≤ k) → p.totalDegree ≤ k →
        (∫ x in K.closedInterior, polynomialEvalₗ (Fin d) p x) =
          ∑ a, ∫ x in (K.faceOpposite a).closedInterior,
            polynomialEvalₗ (Fin d) (g a) x ∂μHE[d - 1] →
        ∃ v ∈ raviartThomas (Fin d) ℝ k,
          (∀ a, ∀ x ∈ (K.faceOpposite a).closedInterior,
            normalComp v (K.facetNormal a) x = polynomialEvalₗ (Fin d) (g a) x) ∧
          polyDivergence v = p ∧
          (∫ x in K.closedInterior, ∑ l, polynomialEvalₗ (Fin d) (v l) x ^ 2) ≤
            A * (K.cellDiam ^ 2 * (∫ x in K.closedInterior, polynomialEvalₗ (Fin d) p x ^ 2) +
              K.cellDiam * ∑ a, ∫ x in (K.faceOpposite a).closedInterior,
                polynomialEvalₗ (Fin d) (g a) x ^ 2 ∂μHE[d - 1]) := by
  obtain ⟨A, hA, htrace⟩ := exists_raviartThomas_normalComp_eq (ι := Fin d) (d := d) k σ
  obtain ⟨B, hB, hcorr⟩ := exists_raviartThomas_polyDivergence_add_eq (d := d) k σ
  refine ⟨2 * B + (2 + 2 * B) * A, by positivity, fun K hK g p hg hp hint ↦ ?_⟩
  obtain ⟨v, hv, hvn, hvle⟩ := htrace K hK g hg
  -- The correction of the divergence does not change the normal traces.
  obtain ⟨w, hw, hwn, hwdiv, hwle⟩ := hcorr K hK v hv p hp (by
    rw [hint, K.setIntegral_polyDivergence finrank_euclideanSpace_fin]
    exact Finset.sum_congr rfl fun a _ ↦ setIntegral_congr_fun
      (K.faceOpposite a).isClosed_closedInterior.measurableSet fun x hx ↦ (hvn a x hx).symm)
  refine ⟨v + w, add_mem hv hw, fun a x hx ↦ ?_, hwdiv, ?_⟩
  · rw [normalComp_add, hwn a x hx, add_zero, hvn a x hx]
  have hF (u : Fin d → P) : IntegrableOn
      (fun x ↦ ‖(WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) (u l) x : E)‖ ^ 2)
      K.closedInterior :=
    ((contDiff_toLp_polynomialEvalₗ (m := 0) u).continuous.norm.pow 2).continuousOn
      |>.integrableOn_compact K.isCompact_closedInterior
  have hadd := MeasureTheory.setIntegral_norm_add_sq_le (hF v) (hF w)
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.add_apply] at hadd
  set V := ∫ x in K.closedInterior, ∑ l, polynomialEvalₗ (Fin d) (v l) x ^ 2
  set Q := ∫ x in K.closedInterior, polynomialEvalₗ (Fin d) p x ^ 2
  set G := ∑ a, ∫ x in (K.faceOpposite a).closedInterior,
    polynomialEvalₗ (Fin d) (g a) x ^ 2 ∂μHE[d - 1]
  have _hG : 0 ≤ G := Finset.sum_nonneg fun a _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have _hQ : 0 ≤ Q := integral_nonneg fun _ ↦ sq_nonneg _
  have hh := K.cellDiam_pos
  have h₁ : 0 ≤ (2 + 2 * B) * A * (K.cellDiam ^ 2 * Q) := by positivity
  have h₂ : 0 ≤ 2 * B * (K.cellDiam * G) := by positivity
  simp only [Pi.add_apply, map_add]
  calc
    _ ≤ 2 * V + 2 * (B * (K.cellDiam ^ 2 * Q + V)) := hadd.trans (by gcongr)
    _ = 2 * B * (K.cellDiam ^ 2 * Q) + (2 + 2 * B) * V := by ring
    _ ≤ 2 * B * (K.cellDiam ^ 2 * Q) + (2 + 2 * B) * (A * K.cellDiam * G) := by gcongr
    _ ≤ _ := by linarith

end Affine.Simplex
