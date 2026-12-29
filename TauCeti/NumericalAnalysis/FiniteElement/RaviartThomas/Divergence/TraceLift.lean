/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Divergence.Lift
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import TauCeti.Analysis.BoundedVariation.Simplex
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.MvPolynomial.Divergence
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.NumericalAnalysis.FiniteElement.InverseEstimate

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
* `Affine.Simplex.setIntegral_polyDivergence`: the divergence theorem for polynomial fields.
* `Affine.Simplex.exists_sq_cellDiam_mul_setIntegral_polyDivergence_sq_le`: an inverse estimate for
  the divergence.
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

open MeasureTheory Module MvPolynomial Set TauCeti
open scoped RealInnerProductSpace

namespace Affine.Simplex

variable {d k : ℕ} [NeZero d] (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => MvPolynomial (Fin d) ℝ

/-- A polynomial can be extended from a facet to the cell without new values: compose it with the
projection onto the facet along an edge that is not contained in it. -/
private theorem exists_extension_of_faceOpposite (a : Fin (d + 1)) {g : P}
    (hg : g.totalDegree ≤ k) :
    ∃ r : P, r.totalDegree ≤ k ∧
      (∀ x ∈ (K.faceOpposite a).closedInterior,
        polynomialEvalₗ (Fin d) r x = polynomialEvalₗ (Fin d) g x) ∧
      ∀ x ∈ K.closedInterior, ∃ y ∈ (K.faceOpposite a).closedInterior,
        polynomialEvalₗ (Fin d) r x = polynomialEvalₗ (Fin d) g y := by
  have hK := K.affineSpan_eq_top finrank_euclideanSpace_fin
  obtain ⟨b, hb⟩ := exists_ne a
  let l := (K.affineBasis hK).coord
  let π : E →ᵃ[ℝ] E := (LinearMap.toSpanSingleton ℝ E (K.points b - K.points a)).toAffineMap.comp
    (l a) + AffineMap.id ℝ E
  have hπ (x : E) : π x = l a x • (K.points b -ᵥ K.points a) +ᵥ x := by simp [π]
  have hl (c : Fin (d + 1)) (x : E) :
      l c (π x) = l a x * ((if c = b then 1 else 0) - if c = a then 1 else 0) + l c x := by
    have hp (e : Fin (d + 1)) : l c (K.points e) = if c = e then 1 else 0 := by
      rw [← (K.affineBasis hK).coord_apply c e, K.coe_affineBasis]
    rw [hπ, AffineMap.map_vadd, map_smul, AffineMap.linear_apply_vsub, hp, hp]
    simp
  obtain ⟨r, hr, her⟩ := (mem_polynomialsDegLE_iff (Fin d)).mp
    (comp_affineMap_mem_polynomialsDegLE
      ((polynomialEvalₗ_mem_polynomialsDegLE_iff (Fin d) k g).mpr hg) π)
  refine ⟨r, hr, fun x hx ↦ ?_, fun x hx ↦ ⟨π x, ?_, by rw [her, Function.comp_apply]⟩⟩
  · have h0 : l a x = 0 := K.coord_affineBasis_eq_zero_of_mem_closedInterior_faceOpposite hK hx
    rw [her, Function.comp_apply, hπ, h0, zero_smul, zero_vadd]
  · have hx' := (K.mem_closedInterior_iff_coord_nonneg hK).1 hx
    refine (K.mem_closedInterior_faceOpposite_iff_coord hK a).2 ⟨fun c ↦ ?_, ?_⟩
    · have h : (K.affineBasis hK).coord c (π x) = _ := hl c x
      have h₁ : 0 ≤ l a x := hx' a
      have h₂ : 0 ≤ l c x := hx' c
      rw [h]
      by_cases hca : c = a
      · simp [hca, hb.symm]
      · simp only [hca, ite_false, sub_zero]
        split_ifs <;> simp only [mul_one, mul_zero, zero_add] <;> positivity
    · have h : (K.affineBasis hK).coord a (π x) = _ := hl a x
      simp [h, hb.symm]

/-- The field `∑_a (r_a / H_a) (x - v_a)`, where `v_a` are the vertices and `H_a` the heights, has
normal component `r_a` on the facet opposite `v_a`. -/
private theorem exists_raviartThomas_sum_sq_le {σ : ℝ} (hσ : K.cellDiam ≤ σ * K.cellInball)
    {r : Fin (d + 1) → P} (hr : ∀ a, (r a).totalDegree ≤ k) :
    ∃ v ∈ raviartThomas (Fin d) ℝ k,
      (∀ a, ∀ x ∈ (K.faceOpposite a).closedInterior,
        normalComp v (K.facetNormal a) x = polynomialEvalₗ (Fin d) (r a) x) ∧
      ∀ x ∈ K.closedInterior, ∑ l, polynomialEvalₗ (Fin d) (v l) x ^ 2 ≤
        (d + 1) * σ ^ 2 * ∑ a, polynomialEvalₗ (Fin d) (r a) x ^ 2 := by
  let v : Fin d → P := ∑ a, (K.height a)⁻¹ • (xMul (r a) - fun l ↦ K.points a l • r a)
  have hv (x : E) : (WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) (v l) x : E) =
      ∑ a, ((K.height a)⁻¹ * polynomialEvalₗ (Fin d) (r a) x) • (x - K.points a) := by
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
  · have hx' : x ∈ affineSpan ℝ (K.points '' {a}ᶜ) := by
      rw [← range_faceOpposite_points]
      exact (K.faceOpposite a).closedInterior_subset_affineSpan hx
    rw [normalComp_eq_inner, hv, sum_inner, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · have he := K.inner_points_vsub_facetNormal hx'
      rw [vsub_eq_sub] at he
      rw [real_inner_smul_left, ← neg_sub (K.points a), inner_neg_left, he, neg_neg]
      field_simp [(K.height_pos a).ne']
    · intro b _ hb
      have he := K.inner_vsub_facetNormal_eq_zero hx' (K.mem_affineSpan_image_iff.mpr hb)
      rw [vsub_eq_sub] at he
      rw [real_inner_smul_left, he, mul_zero]
  · rw [← EuclideanSpace.real_norm_sq_eq
      (WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) (v l) x), hv]
    calc
      _ ≤ (∑ a, σ * |polynomialEvalₗ (Fin d) (r a) x|) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le _ fun a _ ↦ ?_) 2
        have hK := K.height_pos a
        have hdist := K.dist_le_cellDiam hx (K.point_mem_closedInterior a)
        rw [dist_eq_norm] at hdist
        rw [norm_smul, norm_mul, norm_inv, Real.norm_of_nonneg hK.le, Real.norm_eq_abs,
          mul_right_comm]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [inv_mul_le_iff₀ hK, mul_comm]
        exact hdist.trans (K.cellDiam_le_mul_height hσ a)
      _ ≤ (d + 1) * ∑ a, (σ * |polynomialEvalₗ (Fin d) (r a) x|) ^ 2 := by
        simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun a ↦ σ * |polynomialEvalₗ (Fin d) (r a) x|))
      _ = _ := by simp only [mul_pow, sq_abs, ← Finset.mul_sum, mul_assoc]

/-- **Lifting normal traces.** On a shape-regular cell, polynomials of degree at most `k` on the
facets are the normal components of a Raviart–Thomas field of degree `k`, whose squared L² norm is
at most a constant times the cell diameter times the sum of the squared L² norms on the facets. -/
theorem exists_raviartThomas_normalComp_eq (k : ℕ) (σ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ K : Simplex ℝ E d, K.cellDiam ≤ σ * K.cellInball →
      ∀ g : Fin (d + 1) → P, (∀ a, (g a).totalDegree ≤ k) →
        ∃ v ∈ raviartThomas (Fin d) ℝ k,
          (∀ a, ∀ x ∈ (K.faceOpposite a).closedInterior,
            normalComp v (K.facetNormal a) x = polynomialEvalₗ (Fin d) (g a) x) ∧
          (∫ x in K.closedInterior, ∑ l, polynomialEvalₗ (Fin d) (v l) x ^ 2) ≤
            A * K.cellDiam * ∑ a, ∫ x in (K.faceOpposite a).closedInterior,
              polynomialEvalₗ (Fin d) (g a) x ^ 2 ∂μHE[d - 1] := by
  obtain ⟨C, hC, hsup⟩ := exists_sq_le_mul_setAverage_sq (d - 1) k
  refine ⟨(d + 1) * σ ^ 2 * C / d, by positivity, fun K hσ g hg ↦ ?_⟩
  choose r hr hrF hrK using fun a ↦ K.exists_extension_of_faceOpposite a (hg a)
  obtain ⟨v, hv, hvn, hvle⟩ := K.exists_raviartThomas_sum_sq_le hσ hr
  refine ⟨v, hv, fun a x hx ↦ by rw [hvn a x hx, hrF a x hx], ?_⟩
  let G a := ∫ x in (K.faceOpposite a).closedInterior,
    polynomialEvalₗ (Fin d) (g a) x ^ 2 ∂μHE[d - 1]
  have hpt : ∀ x ∈ K.closedInterior, ∑ l, polynomialEvalₗ (Fin d) (v l) x ^ 2 ≤
      (d + 1) * σ ^ 2 * ∑ a, C * (G a / (K.faceOpposite a).volume) := by
    intro x hx
    refine (hvle x hx).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_)
      (by positivity))
    obtain ⟨y, hy, he⟩ := hrK a x hx
    rw [he]
    refine (hsup (K.faceOpposite a) _
      ((polynomialEvalₗ_mem_polynomialsDegLE_iff (Fin d) k _).mpr (hg a)) y hy).trans_eq ?_
    rw [setAverage_eq, ← volume_eq_euclideanHausdorffMeasure_real_closedInterior,
      smul_eq_mul, div_eq_inv_mul]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const
    (C := (d + 1) * σ ^ 2 * ∑ a, C * (G a / (K.faceOpposite a).volume))
    K.isCompact_closedInterior.measure_lt_top fun x hx ↦ ?_).trans ?_
  · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact hpt x hx
  · rw [← K.volume_eq_volume_real_closedInterior (by simp), mul_assoc, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hle := K.height_le_cellDiam a
    rw [K.volume_eq a]
    have _hF := (K.faceOpposite a).volume_pos
    have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
    have _hG : 0 ≤ G a := integral_nonneg fun _ ↦ sq_nonneg _
    calc _ = (d + 1) * σ ^ 2 * C / d * K.height a * G a := by field_simp
      _ ≤ (d + 1) * σ ^ 2 * C / d * K.cellDiam * G a := by gcongr

/-- **Divergence theorem for polynomial fields.** The integral of the divergence over a cell is the
total outward flux through its facets. -/
theorem setIntegral_polyDivergence (v : Fin d → P) :
    ∫ x in K.closedInterior, polynomialEvalₗ (Fin d) (polyDivergence v) x =
      ∑ a, ∫ x in (K.faceOpposite a).closedInterior,
        normalComp v (K.facetNormal a) x ∂μHE[d - 1] := by
  have hc : ContDiff ℝ 1 (fun x ↦ WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) (v l) x) :=
    contDiff_piLp' 2 fun l ↦ (v l).contDiff_polynomialEvalₗ
  have h := K.setIntegral_trace_fderiv_mul_eq_sum_sub finrank_euclideanSpace_fin
    (fun _ _ ↦ hc.contDiffAt) (φ := fun _ ↦ 1) fun _ _ ↦ contDiffAt_const
  simp only [trace_fderiv_toLp_polynomialEvalₗ, ← normalComp_eq_inner, mul_one] at h
  simpa using h

omit [NeZero d] in
/-- The squared divergence is at most `d` times the sum of the squared derivatives. -/
private theorem sq_polyDivergence_le (v : Fin d → P) (x : E) :
    polynomialEvalₗ (Fin d) (polyDivergence v) x ^ 2 ≤
      d * ∑ l, ‖iteratedFDeriv ℝ 1 (polynomialEvalₗ (Fin d) (v l)) x‖ ^ 2 := by
  rw [polyDivergence_apply, map_sum, Finset.sum_apply]
  refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun l ↦ polynomialEvalₗ (Fin d) (pderiv l (v l)) x)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (Nat.cast_nonneg d)
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  rw [← MvPolynomial.fderiv_polynomialEvalₗ_single, ← Real.norm_eq_abs, norm_iteratedFDeriv_one]
  simpa using (fderiv ℝ (polynomialEvalₗ (Fin d) (v l)) x).le_opNorm (EuclideanSpace.single l 1)

/-- **Inverse estimate for the divergence.** On a shape-regular cell the L² norm of the divergence
of a polynomial field of degree at most `k` is at most a constant times the inverse cell diameter
times the L² norm of the field. -/
theorem exists_sq_cellDiam_mul_setIntegral_polyDivergence_sq_le (k : ℕ) (σ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ K : Simplex ℝ E d, K.cellDiam ≤ σ * K.cellInball →
      ∀ v : Fin d → P, (∀ l, (v l).totalDegree ≤ k) →
        K.cellDiam ^ 2 * (∫ x in K.closedInterior,
            polynomialEvalₗ (Fin d) (polyDivergence v) x ^ 2) ≤
          B * ∫ x in K.closedInterior, ∑ l, polynomialEvalₗ (Fin d) (v l) x ^ 2 := by
  obtain ⟨C, hC, hinv⟩ := exists_inverse_estimate (d := d) k (m := 0) (l := 1) (by omega)
    (p := 2) (q := 2) one_le_two one_le_two σ
  simp only [Nat.cast_zero, Nat.cast_one, zero_sub, sub_self, mul_zero, add_zero,
    Real.rpow_neg_one, eLpNorm_iteratedFDeriv_zero] at hinv
  refine ⟨d * C ^ 2, by positivity, fun K hK v hv ↦ ?_⟩
  have hh := K.cellDiam_pos
  have hint {f : E → ℝ} (hf : Continuous f) : IntegrableOn f K.closedInterior :=
    hf.continuousOn.integrableOn_compact K.isCompact_closedInterior
  have hs (l) : ContDiff ℝ 1 (polynomialEvalₗ (Fin d) (v l)) := (v l).contDiff_polynomialEvalₗ
  have hD (l) : IntegrableOn (fun x ↦ ‖iteratedFDeriv ℝ 1 (polynomialEvalₗ (Fin d) (v l)) x‖ ^ 2)
      K.closedInterior :=
    hint (((hs l).continuous_iteratedFDeriv le_rfl).norm.pow 2)
  have hs₂ (l) : IntegrableOn (fun x ↦ polynomialEvalₗ (Fin d) (v l) x ^ 2) K.closedInterior :=
    hint ((hs l).continuous.pow 2)
  -- The inverse estimate for one component, for integrals of squares.
  have hl (l) : ∫ x in K.closedInterior,
      ‖iteratedFDeriv ℝ 1 (polynomialEvalₗ (Fin d) (v l)) x‖ ^ 2 ≤
        (C * K.cellDiam⁻¹) ^ 2 * ∫ x in K.closedInterior,
          polynomialEvalₗ (Fin d) (v l) x ^ 2 := by
    have hm : MemLp (polynomialEvalₗ (Fin d) (v l)) (ENNReal.ofReal 2)
        (MeasureTheory.volume.restrict K.closedInterior) := by
      simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
        K.memLp_euclideanHausdorffMeasure_polynomialEvalₗ (v l) (ENNReal.ofReal 2)
    have h := integral_rpow_le_mul_integral_rpow_of_eLpNorm_le
      (μ := MeasureTheory.volume.restrict K.closedInterior)
      (u := fun x ↦ ‖iteratedFDeriv ℝ 1 (polynomialEvalₗ (Fin d) (v l)) x‖)
      (v := fun x ↦ ‖polynomialEvalₗ (Fin d) (v l) x‖) (c := C * K.cellDiam⁻¹)
      zero_lt_two (by positivity) (ae_of_all _ fun x ↦ norm_nonneg _)
      (ae_of_all _ fun x ↦ norm_nonneg _) hm.norm (by
        simpa only [ENNReal.ofReal_ofNat, eLpNorm_norm _ (hs l).continuous.aestronglyMeasurable,
          eLpNorm_norm _ ((hs l).continuous_iteratedFDeriv le_rfl).aestronglyMeasurable] using
          hinv K hK _ ((polynomialEvalₗ_mem_polynomialsDegLE_iff (Fin d) k _).mpr (hv l)))
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using h
  calc
    _ ≤ K.cellDiam ^ 2 * ∫ x in K.closedInterior,
        d * ∑ l, ‖iteratedFDeriv ℝ 1 (polynomialEvalₗ (Fin d) (v l)) x‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono
        (hint (((polyDivergence v).contDiff_polynomialEvalₗ (n := 0)).continuous.pow 2))
        ((integrable_finsetSum _ fun l _ ↦ hD l).const_mul _) (sq_polyDivergence_le v))
        (sq_nonneg _)
    _ ≤ K.cellDiam ^ 2 * (d * ∑ l, (C * K.cellDiam⁻¹) ^ 2 * ∫ x in K.closedInterior,
          polynomialEvalₗ (Fin d) (v l) x ^ 2) := by
      rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ hD l]
      gcongr with l
      exact hl l
    _ = _ := by
      rw [integral_finsetSum _ fun l _ ↦ hs₂ l, ← Finset.mul_sum]
      field_simp

omit [NeZero d] in
/-- The L² norm of a sum of polynomial fields, squared. -/
private theorem setIntegral_sum_sq_add_le {κ : Type*} [Fintype κ] (v w : κ → P) :
    ∫ x in K.closedInterior, ∑ l, polynomialEvalₗ (Fin d) ((v + w) l) x ^ 2 ≤
      2 * ((∫ x in K.closedInterior, ∑ l, polynomialEvalₗ (Fin d) (v l) x ^ 2) +
        ∫ x in K.closedInterior, ∑ l, polynomialEvalₗ (Fin d) (w l) x ^ 2) := by
  have hsq (q : κ → P) : IntegrableOn
      (fun x ↦ ∑ l, polynomialEvalₗ (Fin d) (q l) x ^ 2) K.closedInterior :=
    integrable_finsetSum _ fun l _ ↦ (((q l).contDiff_polynomialEvalₗ (n := 0)).continuous.pow
      2).continuousOn.integrableOn_compact K.isCompact_closedInterior
  rw [← integral_add (hsq v) (hsq w), ← integral_const_mul]
  refine setIntegral_mono (hsq _) (((hsq v).add (hsq w)).const_mul 2) fun x ↦ ?_
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, Pi.add_apply, map_add]
  exact Finset.sum_le_sum fun l _ ↦ add_sq_le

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
  obtain ⟨A, hA, htrace⟩ := exists_raviartThomas_normalComp_eq (d := d) k σ
  obtain ⟨B, hB, hdiv⟩ := exists_sq_cellDiam_mul_setIntegral_polyDivergence_sq_le (d := d) (k + 1) σ
  obtain ⟨D, hD, hbubble⟩ := exists_raviartThomasBubble_polyDivergence_eq (d := d) k
  refine ⟨4 * D + (2 + 4 * D * B) * A, by positivity, fun K hK g p hg hp hint ↦ ?_⟩
  obtain ⟨v, hv, hvn, hvle⟩ := htrace K hK g hg
  have hI {f : E → ℝ} (hf : Continuous f) : IntegrableOn f K.closedInterior :=
    hf.continuousOn.integrableOn_compact K.isCompact_closedInterior
  have hc (r : P) := (r.contDiff_polynomialEvalₗ (n := 0)).continuous
  -- Correct the divergence by a bubble, which does not change the normal traces.
  obtain ⟨w, hw, hwdiv, hwle⟩ := hbubble K (p - polyDivergence v)
    ((totalDegree_sub _ _).trans (max_le hp ((mem_restrictTotalDegree _ _ _).mp
      (map_polyDivergence_raviartThomas_le k ⟨v, hv, rfl⟩)))) (by
      simp only [map_sub, Pi.sub_apply]
      rw [integral_sub (hI (hc _)) (hI (hc _)), hint, K.setIntegral_polyDivergence, sub_eq_zero]
      exact Finset.sum_congr rfl fun a _ ↦ setIntegral_congr_fun
        (K.faceOpposite a).isClosed_closedInterior.measurableSet fun x hx ↦ (hvn a x hx).symm)
  obtain ⟨hwRT, hwn⟩ := K.mem_raviartThomasBubble.mp hw
  refine ⟨v + w, add_mem hv hwRT, fun a x hx ↦ ?_, by rw [map_add, hwdiv, add_sub_cancel], ?_⟩
  · rw [normalComp_add, hwn a hx, Pi.zero_apply, add_zero, hvn a x hx]
  have hwle' : ∫ x in K.closedInterior, ∑ l, polynomialEvalₗ (Fin d) (w l) x ^ 2 ≤
      D * K.cellDiam ^ 2 * ∫ x in K.closedInterior,
        polynomialEvalₗ (Fin d) (p - polyDivergence v) x ^ 2 := by
    rw [K.sum_polynomialL2_eq_setIntegral_norm_sq] at hwle
    simpa only [EuclideanSpace.real_norm_sq_eq, polynomialL2_apply,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume, ← sq] using hwle
  have hsub : ∫ x in K.closedInterior, polynomialEvalₗ (Fin d) (p - polyDivergence v) x ^ 2 ≤
      2 * ((∫ x in K.closedInterior, polynomialEvalₗ (Fin d) p x ^ 2) +
        ∫ x in K.closedInterior, polynomialEvalₗ (Fin d) (polyDivergence v) x ^ 2) := by
    simpa [sub_eq_add_neg] using
      K.setIntegral_sum_sq_add_le (fun _ : Unit ↦ p) fun _ ↦ -polyDivergence v
  have hdiv' := hdiv K hK v (mem_polyFieldsTotalDegreeLE.1
    (raviartThomas_le_polyFieldsTotalDegreeLE_succ k hv))
  set V := ∫ x in K.closedInterior, ∑ l, polynomialEvalₗ (Fin d) (v l) x ^ 2
  set W := ∫ x in K.closedInterior, ∑ l, polynomialEvalₗ (Fin d) (w l) x ^ 2
  set Q := ∫ x in K.closedInterior, polynomialEvalₗ (Fin d) p x ^ 2
  set S := ∫ x in K.closedInterior, polynomialEvalₗ (Fin d) (polyDivergence v) x ^ 2
  set G := ∑ a, ∫ x in (K.faceOpposite a).closedInterior,
    polynomialEvalₗ (Fin d) (g a) x ^ 2 ∂μHE[d - 1]
  have _hG : 0 ≤ G := Finset.sum_nonneg fun a _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have _hQ : 0 ≤ Q := integral_nonneg fun _ ↦ sq_nonneg _
  have hh := K.cellDiam_pos
  have h₁ : 0 ≤ (2 + 4 * D * B) * A * (K.cellDiam ^ 2 * Q) := by positivity
  have h₂ : 0 ≤ 4 * D * (K.cellDiam * G) := by positivity
  calc
    _ ≤ 2 * (V + D * K.cellDiam ^ 2 * (2 * (Q + S))) :=
      (K.setIntegral_sum_sq_add_le v w).trans (by gcongr; exact hwle'.trans (by gcongr))
    _ ≤ 4 * D * (K.cellDiam ^ 2 * Q) + (2 + 4 * D * B) * V := by
      linarith [mul_le_mul_of_nonneg_left hdiv' (by positivity : 0 ≤ 4 * D)]
    _ ≤ 4 * D * (K.cellDiam ^ 2 * Q) + (2 + 4 * D * B) * (A * K.cellDiam * G) := by gcongr
    _ ≤ _ := by linarith

end Affine.Simplex
