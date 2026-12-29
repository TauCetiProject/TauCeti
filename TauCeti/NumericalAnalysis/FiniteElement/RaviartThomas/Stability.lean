/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Interpolation
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Stability of Raviart–Thomas interpolation on a fixed simplex

The L¹ norms of independent integrable cell and facet data control the supremum norm
of any Raviart–Thomas field matching their moments on the closed simplex. The cell data
are vector valued and the facet data prescribe scalar normal fluxes. For a Sobolev
field, the normal fluxes come from its traces.

For continuous fields this gives two bounds on the canonical interpolant. One uses the
L¹ norms of the field in the cell and its normal component on each facet. The other uses
the supremum norm of the field on the closed cell. The first bound is useful when
interpolating a smoothed discrete field, since only the normal component of the original
field has to agree across a shared facet.

All three bounds are local. Their constants may depend on the simplex, the degree and
the cell measure. On a reference simplex the interpolant bounds are used to construct
bounded commuting projections by smoothing and interpolation.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Definition 14.10, Proposition 14.15 and Theorem 23.12.
-/

public section

open MeasureTheory Module MvPolynomial TauCeti
open scoped RealInnerProductSpace

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d]
  (K : Simplex ℝ (EuclideanSpace ℝ ι) d) (μ : Measure (EuclideanSpace ℝ ι))
  [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
  (hK : affineSpan ℝ (Set.range K.points) = ⊤) (k : ℕ)

local notation "E" => EuclideanSpace ℝ ι

omit [NeZero d] in
private theorem exists_bound_eval_field (w : ι → MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K.closedInterior,
      ‖(WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (w l) x : E)‖ ≤ C := by
  have hc : Continuous (fun x ↦ (WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (w l) x : E)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦
      ((w l).contDiff_polynomialEvalₗ (n := 0)).continuous)
  obtain ⟨C, hC⟩ := K.isCompact_closedInterior.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, (norm_nonneg _).trans (hC _ (K.point_mem_closedInterior 0)), hC⟩

private theorem exists_bound_facet_moment (i : Fin (d + 1)) (q : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : E → ℝ,
      IntegrableOn g (K.faceOpposite i).closedInterior μHE[d - 1] →
      ‖∫ x in (K.faceOpposite i).closedInterior,
        g x * polynomialEvalₗ ι q x ∂μHE[d - 1]‖ ≤
        C * ∫ x in (K.faceOpposite i).closedInterior, ‖g x‖ ∂μHE[d - 1] := by
  obtain ⟨C, hC⟩ := K.isCompact_closedInterior.exists_bound_of_continuousOn
    (q.contDiff_polynomialEvalₗ (n := 0)).continuous.continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC _ (K.point_mem_closedInterior 0)), fun g hi ↦ ?_⟩
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.norm.const_mul _) ?_
  filter_upwards [ae_restrict_mem (K.faceOpposite i).isCompact_closedInterior.measurableSet]
    with x hx
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (hC x (K.closedInterior_faceOpposite_subset_closedInterior i hx)) (norm_nonneg _)

include hK in
private theorem exists_bound_dual_interpolant (φ : Dual ℝ (raviartThomas ι ℝ k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : raviartThomas ι ℝ k) (u : E → E)
      (g : Fin (d + 1) → E → ℝ) (B : ℝ), IntegrableOn u K.closedInterior μ →
      (∀ i, IntegrableOn (g i) (K.faceOpposite i).closedInterior μHE[d - 1]) →
      (∀ i, ∀ q ∈ restrictTotalDegree ι ℝ k,
        (∫ x in (K.faceOpposite i).closedInterior,
          normalComp v.val (K.facetNormal i) x * polynomialEvalₗ ι q x ∂μHE[d - 1]) =
        ∫ x in (K.faceOpposite i).closedInterior, g i x * polynomialEvalₗ ι q x ∂μHE[d - 1]) →
      (∀ w : ι → MvPolynomial ι ℝ, (∀ l, (w l).totalDegree < k) →
        (∫ x in K.closedInterior,
          ∑ l, polynomialEvalₗ ι (v.val l) x * polynomialEvalₗ ι (w l) x ∂μ) =
        ∫ x in K.closedInterior, ∑ l, u x l * polynomialEvalₗ ι (w l) x ∂μ) →
      (∫ x in K.closedInterior, ‖u x‖ ∂μ) ≤ B →
      (∀ i, (∫ x in (K.faceOpposite i).closedInterior, ‖g i x‖ ∂μHE[d - 1]) ≤ B) →
      ‖φ v‖ ≤ C * B := by
  obtain ⟨q, w, he⟩ := K.exists_dual_eq_sum_raviartThomas_moments μ hK φ
  choose A hA hF using fun i ↦ K.exists_bound_facet_moment i (q i)
  obtain ⟨D, hD, hw⟩ := K.exists_bound_eval_field fun l ↦ (w l).val
  refine ⟨(∑ i, A i) + D, add_nonneg (Finset.sum_nonneg fun i _ ↦ hA i) hD,
    fun v u g B hi hg hf hc hu hn ↦ ?_⟩
  rw [he, add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)) ?_)
  · rw [hf i _ (q i).property]
    exact (hF i _ (hg i)).trans (mul_le_mul_of_nonneg_left (hn i) (hA i))
  · by_cases hk : k = 0
    · have hz (l : ι) : (w l).val = 0 := by
        simpa [hk, totalDegreeLT_zero] using (w l).property
      have hB := (integral_nonneg fun x ↦ norm_nonneg _).trans hu
      simpa [hz] using mul_nonneg hD hB
    have ht (l : ι) : (w l).val.totalDegree < k := by
      rcases mem_totalDegreeLT.mp (w l).property with h | h
      · simpa [h] using Nat.pos_of_ne_zero hk
      exact h
    rw [hc _ ht]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hD)
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.norm.const_mul _) ?_
    filter_upwards [ae_restrict_mem K.isCompact_closedInterior.measurableSet] with x hx
    let W : E := WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (w l) x
    have h := (norm_inner_le_norm (𝕜 := ℝ) W (u x)).trans
      (mul_le_mul_of_nonneg_right (hw x hx) (norm_nonneg _))
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, W, PiLp.toLp_apply] using h

include hK in
/-- Any Raviart–Thomas field matching integrable cell and normal data with L¹ norms
at most `B` is bounded by `C * B` on the closed simplex. For existence and uniqueness,
see `existsUnique_raviartThomas_of_moments`. -/
theorem exists_norm_le_of_raviartThomas_moments :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : raviartThomas ι ℝ k) (u : E → E)
      (g : Fin (d + 1) → E → ℝ) (B : ℝ), IntegrableOn u K.closedInterior μ →
      (∀ i, IntegrableOn (g i) (K.faceOpposite i).closedInterior μHE[d - 1]) →
      (∀ i, ∀ q ∈ restrictTotalDegree ι ℝ k,
        (∫ x in (K.faceOpposite i).closedInterior,
          normalComp v.val (K.facetNormal i) x * polynomialEvalₗ ι q x ∂μHE[d - 1]) =
        ∫ x in (K.faceOpposite i).closedInterior, g i x * polynomialEvalₗ ι q x ∂μHE[d - 1]) →
      (∀ w : ι → MvPolynomial ι ℝ, (∀ l, (w l).totalDegree < k) →
        (∫ x in K.closedInterior,
          ∑ l, polynomialEvalₗ ι (v.val l) x * polynomialEvalₗ ι (w l) x ∂μ) =
        ∫ x in K.closedInterior, ∑ l, u x l * polynomialEvalₗ ι (w l) x ∂μ) →
      (∫ x in K.closedInterior, ‖u x‖ ∂μ) ≤ B →
      (∀ i, (∫ x in (K.faceOpposite i).closedInterior, ‖g i x‖ ∂μHE[d - 1]) ≤ B) →
      ∀ x ∈ K.closedInterior,
        ‖(WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι
          (v.val l) x : E)‖ ≤ C * B := by
  let b := Module.finBasis ℝ (raviartThomas ι ℝ k)
  choose A hA ha using fun j ↦ K.exists_bound_dual_interpolant μ hK k (b.coord j)
  choose D hD hd using fun j ↦ K.exists_bound_eval_field (b j).val
  refine ⟨∑ j, A j * D j, Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA j) (hD j),
    fun v u g B hi hg hf hc hu hn x hx ↦ ?_⟩
  -- Evaluate a basis expansion pointwise, so no norm on the coefficient space is needed.
  let ev : raviartThomas ι ℝ k →ₗ[ℝ] E :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap ∘ₗ
      ((LinearMap.proj x ∘ₗ polynomialEvalₗ ι).compLeft ι) ∘ₗ (raviartThomas ι ℝ k).subtype
  have hev (v : raviartThomas ι ℝ k) :
      ev v = WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (v.val l) x := by
    ext l
    simp [ev]
  have hv : ev v = ∑ j, b.coord j v • ev (b j) := by
    simp only [Basis.coord_apply, ← map_smul, ← map_sum, b.sum_repr]
  rw [← hev, hv, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, hev (b j), mul_right_comm (A j)]
  exact mul_le_mul (ha j v u g B hi hg hf hc hu hn) (hd j x hx) (norm_nonneg _)
    ((norm_nonneg _).trans (ha j v u g B hi hg hf hc hu hn))

/-- A common L¹ bound for the field on the cell and its normal components on individual
facets controls the interpolant everywhere on the closed simplex. -/
theorem exists_norm_raviartThomasInterpolant_le_of_integral_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : C(E, E)) (B : ℝ),
      (∫ x in K.closedInterior, ‖u x‖ ∂μ) ≤ B →
      (∀ i, (∫ x in (K.faceOpposite i).closedInterior, ‖⟪u x, K.facetNormal i⟫‖ ∂μHE[d - 1]) ≤ B) →
      ∀ x ∈ K.closedInterior,
        ‖(WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι
          ((K.raviartThomasInterpolant μ hK k u).val l) x : E)‖ ≤ C * B := by
  obtain ⟨C, hC, h⟩ := K.exists_norm_le_of_raviartThomas_moments μ hK k
  refine ⟨C, hC, fun u B hu hn ↦ h _ u (fun i x ↦ ⟪u x, K.facetNormal i⟫) B
    (u.continuous.continuousOn.integrableOn_compact K.isCompact_closedInterior) (fun i ↦ ?_)
    (K.integral_normalComp_raviartThomasInterpolant μ hK k u)
    (K.integral_raviartThomasInterpolant_mul μ hK k u) hu hn⟩
  exact (K.faceOpposite i).integrableOn_euclideanHausdorffMeasure_of_continuousOn_closedInterior
    (u.continuous.inner continuous_const).continuousOn

/-- Supremum stability of canonical Raviart–Thomas interpolation on a fixed simplex.
The input bound is required only on the closed cell. -/
theorem exists_norm_raviartThomasInterpolant_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : C(E, E)) (B : ℝ), (∀ y ∈ K.closedInterior, ‖u y‖ ≤ B) →
      ∀ x ∈ K.closedInterior,
        ‖(WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι
          ((K.raviartThomasInterpolant μ hK k u).val l) x : E)‖ ≤ C * B := by
  obtain ⟨C, hC, h⟩ := K.exists_norm_raviartThomasInterpolant_le_of_integral_le μ hK k
  let area (i : Fin (d + 1)) :=
    (μHE[d - 1] : Measure E).real (K.faceOpposite i).closedInterior
  have ha (i) : 0 ≤ area i := measureReal_nonneg
  let D := μ.real K.closedInterior + ∑ i, area i
  have hs := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ ha i
  refine ⟨C * D, mul_nonneg hC (add_nonneg measureReal_nonneg hs), fun u B hu x hx ↦ ?_⟩
  have hB := (norm_nonneg _).trans (hu _ hx)
  have bound {ν : Measure E} {s : Set E} {f : E → ℝ}
      (hfin : ν s < ⊤) (hm : ν.real s ≤ D) (hf : ∀ y ∈ s, ‖f y‖ ≤ B) :
      (∫ y in s, f y ∂ν) ≤ D * B := by
    refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const hfin hf).trans ?_)
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_right hm hB
  rw [mul_assoc]
  refine h u (D * B) ?_ ?_ x hx
  · refine bound K.isCompact_closedInterior.measure_lt_top (le_add_of_nonneg_right hs) ?_
    simpa only [norm_norm] using hu
  · intro i
    have hai := Finset.single_le_sum (fun j _ ↦ ha j) (Finset.mem_univ i)
    refine bound (Measure.euclideanHausdorffMeasure_lt_top_iff.2
      ((K.faceOpposite i).hausdorffMeasure_closedInterior_lt_top le_rfl))
      (hai.trans (le_add_of_nonneg_left measureReal_nonneg)) ?_
    intro y hy
    rw [norm_norm]
    refine (norm_inner_le_norm (𝕜 := ℝ) (u y) (K.facetNormal i)).trans ?_
    rw [K.norm_facetNormal, mul_one]
    exact hu y (K.closedInterior_faceOpposite_subset_closedInterior i hy)

end Affine.Simplex
