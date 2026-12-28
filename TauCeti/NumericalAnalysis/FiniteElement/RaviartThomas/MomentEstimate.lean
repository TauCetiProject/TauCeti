/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Stability
public import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Affine
import TauCeti.Analysis.MvPolynomial.RaviartThomas.Affine
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Uniform control of Raviart–Thomas fields by their moment data

For a shape-regular simplex of diameter `h`, the squared L² norm of a Raviart–Thomas
field is controlled by the squared L² norm of the cell data and `h` times the squared
L² norms of the facet data. These data can be prescribed independently. In particular
one can estimate the difference from a polynomial approximant using the volume error
and its Sobolev traces, even when pointwise restriction to a facet is unavailable.

We use contravariant transport of the moments and the fixed-simplex bound of
`Affine.Simplex.exists_norm_le_of_raviartThomas_moments`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*,
  Springer, 2021, Definition 14.10 and Proposition 14.15.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Theorem 51.16.
-/

public section

open Affine MeasureTheory MvPolynomial TauCeti
open scoped ENNReal RealInnerProductSpace

namespace Affine.Simplex

variable {d m : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cell" => Simplex ℝ E d
local notation "K̂" => refSimplex d
local notation "P" => MvPolynomial (Fin d) ℝ
local notation "I" => Fin (d + 1)

-- The fixed-cell moment bound uses L¹ on the reference cell and its facets.
-- For both, the power of the diameter is the dimension of the integration simplex.
private theorem exists_integral_norm_pullback_le (S : Simplex ℝ E m) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Cell, K.cellDiam ≤ σ * K.cellInball →
      ∀ (f : E → E) (B : ℝ), 0 ≤ B →
      MemLp f 2 (μHE[m].restrict (K.cellMap '' S.closedInterior)) →
      (∫ x in K.cellMap '' S.closedInterior, ‖f x‖ ^ 2 ∂μHE[m]) ≤ K.cellDiam ^ m * B ^ 2 →
      IntegrableOn (fun x ↦ K.cellJacobian.symm (f (K.cellMap x))) S.closedInterior μHE[m] ∧
      (∫ x in S.closedInterior, ‖K.cellJacobian.symm (f (K.cellMap x))‖ ∂μHE[m]) ≤
        ‖K.cellJacobian.symm.toContinuousLinearMap‖ * (C * B) := by
  let A := 4 * Metric.diam (fullSimplex d) * |σ|
  refine ⟨√(μHE[m].real S.closedInterior) * √(A ^ m), by positivity, fun K hK f B hB hf hb ↦ ?_⟩
  let J := K.cellJacobian.symm.toContinuousLinearMap
  have h := (K.antilipschitzWith_cellMap.domRestrict S.closedInterior)
    |>.eLpNorm_comp_restrict_euclideanHausdorffMeasure_le (g := f) m
      K.cellMap.continuous_of_finiteDimensional.aemeasurable 2
  have ht := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (y := (1 / 2 : ℝ≥0∞).toReal)
    ENNReal.toReal_nonneg
    (ENNReal.rpow_ne_top_of_nonneg m.cast_nonneg (ENNReal.coe_ne_top (r := ‖J‖₊))))
    hf.eLpNorm_ne_top
  have hm : MemLp (f ∘ K.cellMap) 2 (μHE[m].restrict S.closedInterior) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h.trans_lt ht.lt_top)
  have hfin := Measure.euclideanHausdorffMeasure_lt_top_iff.2
    (S.hausdorffMeasure_closedInterior_lt_top le_rfl)
  let := isFiniteMeasure_restrict.mpr hfin.ne
  have hi := hm.integrable (by norm_num)
  have hj := J.integrable_comp hi
  refine ⟨hj, (integral_mono hj.norm (hi.norm.const_mul ‖J‖) (fun x ↦ J.le_opNorm _)).trans ?_⟩
  rw [integral_const_mul, mul_assoc _ _ B]
  refine mul_le_mul_of_nonneg_left ((setIntegral_norm_le_sqrt_mul_sqrt hfin.ne
    (Set.Subset.refl _) ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))) (norm_nonneg _)
  have hh := K.cellDiam_pos
  have hJ : ‖J‖ * K.cellDiam ≤ A := by
    refine ((le_div_iff₀ hh).1 (K.norm_cellJacobian_symm_le_of_cellDiam_le hK)).trans ?_
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  rw [integral_norm_sq_eq_toReal_eLpNorm_sq hm.aestronglyMeasurable,
    Real.sqrt_sq ENNReal.toReal_nonneg]
  rw [integral_norm_sq_eq_toReal_eLpNorm_sq hf.aestronglyMeasurable] at hb
  have hr := ENNReal.toReal_mono ht h
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal, coe_nnNorm,
    Real.rpow_natCast, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ← Real.sqrt_eq_rpow] at hr
  refine hr.trans ((sq_le_sq₀ (by positivity) (by positivity)).mp ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (by
    rw [← mul_assoc, ← mul_pow]
    gcongr)

variable {k : ℕ} {K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
  {v : Fin d → MvPolynomial (Fin d) ℝ}
  {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : Fin (d + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  (hv : v ∈ raviartThomas (Fin d) ℝ k)
  (hF : ∀ i, ∀ q ∈ restrictTotalDegree (Fin d) ℝ k,
    (∫ x in (K.faceOpposite i).closedInterior,
      normalComp v (K.facetNormal i) x * polynomialEvalₗ _ q x ∂μHE[d - 1]) =
    ∫ x in (K.faceOpposite i).closedInterior,
      ⟪g i x, K.facetNormal i⟫ * polynomialEvalₗ _ q x ∂μHE[d - 1])
  (hV : ∀ w : Fin d → MvPolynomial (Fin d) ℝ, (∀ l, (w l).totalDegree < k) →
    (∫ x in K.closedInterior, ∑ l, polynomialEvalₗ _ (v l) x * polynomialEvalₗ _ (w l) x) =
    ∫ x in K.closedInterior, ∑ l, f x l * polynomialEvalₗ _ (w l) x)

local notation "V" "(" v ")" => (fun x : E ↦
  (WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) (v l) x : E))

include hv hF hV in
private theorem exists_pullback_of_moments :
    ∃ w : raviartThomas (Fin d) ℝ k,
      (∀ x, V(w.val) x = K.cellJacobian.symm (V(v) (K.cellMap x))) ∧
      (∀ i, ∀ q ∈ restrictTotalDegree (Fin d) ℝ k,
        (∫ x in (K̂.faceOpposite i).closedInterior,
          normalComp w.val (K̂.facetNormal i) x * polynomialEvalₗ _ q x ∂μHE[d - 1]) =
        ∫ x in (K̂.faceOpposite i).closedInterior,
          ⟪K.cellJacobian.symm (g i (K.cellMap x)), K̂.facetNormal i⟫ *
            polynomialEvalₗ _ q x ∂μHE[d - 1]) ∧
      ∀ r : Fin d → P, (∀ l, (r l).totalDegree < k) →
        (∫ x in K̂.closedInterior,
          ∑ l, polynomialEvalₗ _ (w.val l) x * polynomialEvalₗ _ (r l) x) =
        ∫ x in K̂.closedInterior,
          ∑ l, K.cellJacobian.symm (f (K.cellMap x)) l * polynomialEvalₗ _ (r l) x := by
  let e := AffineEquiv.ofBijective (K.cellMap_bijective
    (K.affineSpan_eq_top finrank_euclideanSpace_fin))
  have hinj : Function.Injective e.toAffineMap := by
    rw [AffineEquiv.coe_toAffineMap]
    exact e.injective
  have he : K̂.map e.toAffineMap hinj = K := K.refSimplex_map_cellMap
  -- The linear part of this equivalence is the cell Jacobian by construction.
  have hj (z : E) : e.linear.symm z = K.cellJacobian.symm z := by
    apply K.cellJacobian.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, K.cellJacobian_apply]
    exact e.linear.apply_symm_apply z
  have he' (x : E) : e x = K.cellMap x := rfl
  obtain ⟨w, hw, hw'⟩ := e.exists_raviartThomas_pullback hv
  simp only [hj, he'] at hw'
  refine ⟨⟨w, hw⟩, hw', ?_, ?_⟩
  · intro i q hq
    have h := K̂.integral_facetNormal_mul_pullback_eq K e he
      (K̂.affineSpan_eq_top finrank_euclideanSpace_fin) (u := V(v)) (v := g i) i
      (k := k) (fun r hr ↦ by
        simpa only [normalComp_eq_inner] using hF i r hr) q hq
    simp only [hj, he', ← hw'] at h
    simpa only [normalComp_eq_inner] using h
  · intro r hr
    have h := K̂.integral_sum_mul_pullback_eq K e he finrank_euclideanSpace_fin
      (u := V(v)) (v := f) hV r hr
    simp only [hj, he', ← hw', PiLp.toLp_apply] at h
    exact h

private theorem exists_norm_le_of_pullback_bounds (σ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Cell, K.cellDiam ≤ σ * K.cellInball →
      ∀ (f : E → E) (g : I → E → E) (B : ℝ), 0 ≤ B →
      MemLp f 2 (volume.restrict K.closedInterior) →
      (∫ x in K.closedInterior, ‖f x‖ ^ 2) ≤ K.cellDiam ^ d * B ^ 2 →
      (∀ i, MemLp (g i) 2 (μHE[d - 1].restrict (K.faceOpposite i).closedInterior)) →
      (∀ i, (∫ x in (K.faceOpposite i).closedInterior, ‖g i x‖ ^ 2 ∂μHE[d - 1]) ≤
        K.cellDiam ^ (d - 1) * B ^ 2) →
      ∀ w : raviartThomas (Fin d) ℝ k,
      (∀ i, ∀ q ∈ restrictTotalDegree (Fin d) ℝ k,
        (∫ x in (K̂.faceOpposite i).closedInterior,
          normalComp w.val (K̂.facetNormal i) x * polynomialEvalₗ _ q x ∂μHE[d - 1]) =
        ∫ x in (K̂.faceOpposite i).closedInterior,
          ⟪K.cellJacobian.symm (g i (K.cellMap x)), K̂.facetNormal i⟫ *
            polynomialEvalₗ _ q x ∂μHE[d - 1]) →
      (∀ r : Fin d → P, (∀ l, (r l).totalDegree < k) →
        (∫ x in K̂.closedInterior,
          ∑ l, polynomialEvalₗ _ (w.val l) x * polynomialEvalₗ _ (r l) x) =
        ∫ x in K̂.closedInterior,
          ∑ l, K.cellJacobian.symm (f (K.cellMap x)) l * polynomialEvalₗ _ (r l) x) →
      ∀ x ∈ K̂.closedInterior, ‖V(w.val) x‖ ≤ ‖K.cellJacobian.symm.toContinuousLinearMap‖ *
        (C * B) := by
  obtain ⟨D, hD, hd⟩ := K̂.exists_norm_le_of_raviartThomas_moments volume
    (K̂.affineSpan_eq_top finrank_euclideanSpace_fin) k
  obtain ⟨A, hA, ha⟩ := K̂.exists_integral_norm_pullback_le σ
  choose F hF hf using fun i ↦ (K̂.faceOpposite i).exists_integral_norm_pullback_le σ
  let L := A + ∑ i, F i
  have hsum := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hF i
  have hL : 0 ≤ L := add_nonneg hA hsum
  refine ⟨D * L, mul_nonneg hD hL, fun K hK f g B hB hi hb hj hc w hw he x hx ↦ ?_⟩
  have ha' := ha K hK f B hB
  rw [closedInterior_refSimplex, K.cellMap_image_fullSimplex,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at ha'
  obtain ⟨hi', hb'⟩ := ha' hi hb
  have hf' (i : I) := hf i K hK (g i) B hB
  simp only [K.cellMap_image_closedInterior_faceOpposite] at hf'
  let t (i : I) (z : E) := K.cellJacobian.symm (g i (K.cellMap z))
  have ht (i : I) : IntegrableOn (t i) (K̂.faceOpposite i).closedInterior μHE[d - 1] :=
    (hf' i (hj i) (hc i)).1
  rw [mul_assoc D, mul_left_comm _ D]
  refine hd w _ _ _ ?_ (fun i ↦ (ht i).inner_const (K̂.facetNormal i)) hw he ?_ ?_ x hx
  · rwa [closedInterior_refSimplex]
  · rw [closedInterior_refSimplex]
    exact hb'.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsum) hB) (norm_nonneg _))
  intro i
  have hle : F i ≤ L := (Finset.single_le_sum (fun j _ ↦ hF j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left hA)
  refine (integral_mono ((ht i).inner_const _).norm (ht i).norm ?_).trans
    ((hf' i (hj i) (hc i)).2.trans (by gcongr))
  intro y
  simpa only [norm_facetNormal, mul_one] using
    norm_inner_le_norm (𝕜 := ℝ) (t i y) (K̂.facetNormal i)

/-- Uniform L² stability for independent Raviart–Thomas moment data on shape-regular
cells. If the cell data and the vector data on each facet have squared L² norms bounded
by `B` and `B / h` respectively, the squared L² norm of the reconstructed field is at
most `C * B`. Only the normal components enter the facet moments. -/
theorem exists_integral_norm_sq_le_of_raviartThomas_moments (σ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Cell, K.cellDiam ≤ σ * K.cellInball →
      ∀ (v : Fin d → P), v ∈ raviartThomas (Fin d) ℝ k →
      ∀ (f : E → E) (g : I → E → E) (B : ℝ),
      MemLp f 2 (volume.restrict K.closedInterior) →
      (∫ x in K.closedInterior, ‖f x‖ ^ 2) ≤ B →
      (∀ i, MemLp (g i) 2 (μHE[d - 1].restrict (K.faceOpposite i).closedInterior)) →
      (∀ i, K.cellDiam * (∫ x in (K.faceOpposite i).closedInterior,
        ‖g i x‖ ^ 2 ∂μHE[d - 1]) ≤ B) →
      (∀ i, ∀ q ∈ restrictTotalDegree (Fin d) ℝ k,
        (∫ x in (K.faceOpposite i).closedInterior,
          normalComp v (K.facetNormal i) x * polynomialEvalₗ _ q x ∂μHE[d - 1]) =
        ∫ x in (K.faceOpposite i).closedInterior,
          ⟪g i x, K.facetNormal i⟫ * polynomialEvalₗ _ q x ∂μHE[d - 1]) →
      (∀ w : Fin d → P, (∀ l, (w l).totalDegree < k) →
        (∫ x in K.closedInterior, ∑ l, polynomialEvalₗ _ (v l) x * polynomialEvalₗ _ (w l) x) =
        ∫ x in K.closedInterior, ∑ l, f x l * polynomialEvalₗ _ (w l) x) →
      (∫ x in K.closedInterior, ‖V(v) x‖ ^ 2) ≤ C * B := by
  obtain ⟨D, hD, hd⟩ := exists_norm_le_of_pullback_bounds (d := d) σ k
  let A := 4 * Metric.diam (fullSimplex d) * σ
  let L := (d : ℝ) * A * D
  refine ⟨(d : ℝ) ^ d * volume.real (fullSimplex d) * L ^ 2, by positivity,
    fun K hK v hv f g B hi hb hj hc hF hV ↦ ?_⟩
  have hh := K.cellDiam_pos
  have hB : 0 ≤ B := (integral_nonneg fun _ ↦ sq_nonneg _).trans hb
  -- Both types of moment data have the same bound after scaling by dimension.
  let b := √(B / K.cellDiam ^ d)
  have he : K.cellDiam ^ d * b ^ 2 = B := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ B / K.cellDiam ^ d), mul_div_cancel₀ _ (by positivity)]
  obtain ⟨w, hw, hf, he'⟩ := exists_pullback_of_moments hv hF hV
  have ht := hd K hK f g b (Real.sqrt_nonneg _) hi (hb.trans_eq he.symm) hj
    (fun i ↦ (mul_le_mul_iff_right₀ hh).mp ((hc i).trans_eq (by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (NeZero.pos d), he]))) w hf he'
  have hcond : ‖K.cellJacobian.toContinuousLinearMap‖ *
      ‖K.cellJacobian.symm.toContinuousLinearMap‖ ≤ d * A := by
    refine (mul_le_mul K.norm_cellJacobian_le (K.norm_cellJacobian_symm_le_of_cellDiam_le hK)
      (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_assoc, mul_div_cancel₀ _ hh.ne']
  have hv' (x : E) (hx : x ∈ fullSimplex d) : ‖V(v) (K.cellMap x)‖ ≤ L * b := by
    rw [← K.cellJacobian.apply_symm_apply (V(v) (K.cellMap x)), ← hw]
    rw [← closedInterior_refSimplex] at hx
    refine (K.cellJacobian.toContinuousLinearMap.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (ht x hx) (norm_nonneg _)).trans ?_)
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcond hD) (Real.sqrt_nonneg _)
  rw [K.setIntegral_closedInterior_eq, smul_eq_mul]
  have hbound := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun x ↦ ‖V(v) (K.cellMap x)‖ ^ 2) (isCompact_fullSimplex d).measure_lt_top
    (fun x hx ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hv' x hx) 2)
  refine (mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans hbound)
    (abs_nonneg _)).trans ((mul_le_mul_of_nonneg_right K.abs_det_cellJacobian_le
      (by positivity)).trans_eq ?_)
  rw [mul_pow, mul_pow, ← he]
  ring

end Affine.Simplex
