/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.CoherentSheaf.HarderNarasimhan
public import TauCeti.AlgebraicGeometry.Curves.SheafClass.Polygon
import TauCeti.CategoryTheory.GrothendieckGroup.HNFiltration

/-!
# The Harder–Narasimhan polygon bounds the subsheaves

Let `X` be a curve over a field `k` and let `F` be a coherent sheaf on `X`. Plot every coherent
subsheaf `G` of `F` as the point `(rk G, deg G)`. All these points lie on or below the polygon of
the Harder–Narasimhan type of `F`.

The proof compares, for a fixed slope `t`, the numbers `deg G - t rk G`. The largest of them is the
excess `∑ max (dᵢ - t rᵢ) 0` of the type of `F`, where `(rᵢ, dᵢ)` are the classes of the quotients
of the filtration: it is attained by the last step of the filtration whose quotients have slope
larger than `t`, and it is an upper bound because `deg - t rk` is additive and is at most
`max (d - t r) 0` on the subsheaves of a semistable sheaf of class `(r, d)`.

## Main results

* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.isGreatest_excess_hnType`: the excess of the
  type of `F` over `t` is the largest value of `deg G - t rk G` for the coherent subsheaves `G` of
  `F`.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.polygon_hnType_genericRank`: the polygon ends at
  the point `(rk F, deg F)`.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.degree_le_polygon_hnType`: coherent subsheaves
  lie on or below the polygon.

## References

* S. S. Shatz, *The decomposition and specialization of algebraic families of vector bundles*,
  Compositio Math. 35 (1977), §§1–3.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

open CurveSheafClass (HNType)

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [IsLocallyNoetherian X] {F G : FinitelyPresentedSheaf X}

/-- The polygon of the type of `F` ends at the point `(rk F, deg F)`. -/
@[simp]
theorem polygon_hnType_genericRank (F : FinitelyPresentedSheaf X) :
    (hnType k F).polygon ((toModules X).obj F).genericRank =
      ((toModules X).obj F).eulerDegree k := by
  simpa only [total_hnType, rank_curveSheafClass, degree_curveSheafClass] using
    (hnType k F).polygon_rank_total

/-- The homomorphism `deg - t rk` on `K₀`. -/
private noncomputable def excessHom (t : ℚ) :
    AbelianK0.{u + 1} (FinitelyPresentedSheaf X) →+ ℚ :=
  (Int.castAddHom ℚ).comp (degreeHom k X) -
    (AddMonoidHom.mulLeft t).comp ((Int.castAddHom ℚ).comp (rankHom X))

private lemma excessHom_of (t : ℚ) (F : FinitelyPresentedSheaf X) :
    excessHom k t (AbelianK0.of F) =
      (curveSheafClass k F).degree - t * (curveSheafClass k F).rank := by
  simp [excessHom]

private lemma excess_hnType_eq_sum (F : FinitelyPresentedSheaf X) (t : ℚ) :
    (hnType k F).excess t = ∑ i ∈ Finset.range (hnFiltration k F).n,
      max (excessHom k t (AbelianK0.of ((hnFiltration k F).factor i))) 0 := by
  simp only [HNType.excess_def, classes_hnType_eq_ofFn k (hnFiltration k F), List.map_ofFn,
    List.sum_ofFn, Finset.sum_range, excessHom_of, Function.comp_apply]

private lemma excessHom_nonneg_of_le_slope {t : ℚ} (h : t ≤ slope k F) :
    0 ≤ excessHom k t (AbelianK0.of F) := by
  by_cases hF : IsZero F
  · rw [AbelianK0.of_eq_zero_of_isZero hF, map_zero]
  · rw [excessHom_of, sub_nonneg]
    rw [slope_def] at h
    exact ((isNonzeroEffective_curveSheafClass_iff k).2 hF).coe_le_slope_iff.1 h

/-- A subsheaf `G` of a semistable sheaf `F` has `deg G - t rk G` at most the positive part of
`deg F - t rk F`. -/
private lemma excessHom_le_max_of_isSemistable (hF : IsSemistable k F) (t : ℚ) (i : G ⟶ F)
    [Mono i] : excessHom k t (AbelianK0.of G) ≤ max (excessHom k t (AbelianK0.of F)) 0 := by
  rw [le_max_iff, or_iff_not_imp_right, not_le]
  intro h
  have hG : ¬ IsZero G := fun h0 ↦ by simp [AbelianK0.of_eq_zero_of_isZero h0] at h
  have ht : t ≤ slope k F := by
    refine le_trans ?_ (hF.slope_le_of_mono i hG)
    rw [excessHom_of, sub_pos] at h
    rw [slope_def]
    exact ((isNonzeroEffective_curveSheafClass_iff k).2 hG).coe_le_slope_iff.2 h.le
  -- Since `t ≤ μ(F)`, it is at most the slope of `F / G`.
  rw [AbelianK0.of_eq_add_of_cokernel i, map_add, le_add_iff_nonneg_right]
  by_cases hQ : IsZero (cokernel i)
  · rw [AbelianK0.of_eq_zero_of_isZero hQ, map_zero]
  · exact excessHom_nonneg_of_le_slope k
      (ht.trans (((isSemistable_iff_quotients k).1 hF).2 (cokernel.π i) hQ))

/-- **The excess is attained by a subsheaf and bounds all of them.** For a coherent sheaf `F` on a
curve and a rational number `t`, the excess of the Harder–Narasimhan type of `F` over `t` is the
largest value of `deg G - t rk G` for the coherent subsheaves `G` of `F`. -/
theorem isGreatest_excess_hnType (F : FinitelyPresentedSheaf X) (t : ℚ) :
    IsGreatest {d : ℚ | ∃ (G : FinitelyPresentedSheaf X) (i : G ⟶ F), Mono i ∧
      (curveSheafClass k G).degree - t * (curveSheafClass k G).rank = d}
      ((hnType k F).excess t) := by
  let H := hnFiltration k F
  rw [excess_hnType_eq_sum]
  constructor
  · obtain ⟨m, hm, h⟩ := H.exists_lt_iff_lt_phase_factor (t : WithTop ℚ)
    refine ⟨(H.chain m : FinitelyPresentedSheaf X), (H.chain m).arrow, inferInstance, ?_⟩
    rw [← excessHom_of, H.abelianK0_of_chain_eq_sum_factor, map_sum,
      ← Finset.sum_subset (Finset.range_subset_range.2 hm) fun i hi him ↦ ?_]
    · refine Finset.sum_congr rfl fun i hi ↦ (max_eq_left ?_).symm
      have him := Finset.mem_range.1 hi
      exact excessHom_nonneg_of_le_slope k ((h i (him.trans_le hm)).1 him).le
    · rw [Finset.mem_range] at hi him
      have hle := not_lt.1 (mt (h i hi).2 him)
      rw [slope_def, CurveSheafClass.slope_le_coe_iff] at hle
      rw [max_eq_right_iff, excessHom_of, sub_nonpos]
      exact hle.2
  · rintro _ ⟨G, i, _, rfl⟩
    rw [← excessHom_of]
    exact H.map_of_le_sum_of_mono _
      (fun j hj _ f _ ↦ excessHom_le_max_of_isSemistable k (H.isSemistable_factor j hj) t f) i

/-- **Subsheaves lie below the polygon.** For a coherent subsheaf `G` of a coherent sheaf `F` on a
curve, the point `(rk G, deg G)` lies on or below the Harder–Narasimhan polygon of `F`. -/
theorem degree_le_polygon_hnType (i : G ⟶ F) [Mono i] :
    (curveSheafClass k G).degree ≤ (hnType k F).polygon (curveSheafClass k G).rank := by
  have hrank : (curveSheafClass k G).rank ≤ (hnType k F).total.rank := by
    rw [total_hnType, curveSheafClass_eq_add_of_cokernel k i]
    exact Nat.le_add_right _ _
  obtain ⟨t, ht⟩ := ((hnType k F).isLeast_polygon (Nat.cast_nonneg _) (Nat.cast_le.2 hrank)).1
  rw [← ht, ← sub_le_iff_le_add']
  exact (isGreatest_excess_hnType k F t).2 ⟨G, i, inferInstance, rfl⟩

end TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf
