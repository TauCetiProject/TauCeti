/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.Analysis.Normed.Module.AffinePacking

/-!
# Archimedean packing of number-field tuples

If a common denominator clears all pairwise differences of a family of number-field tuples,
their archimedean images are separated, even after changing the real coordinates. The separation
is controlled by the house of the denominator and the inverse operator norm of the coordinate
change. In a bounded affine family of frame vectors, this gives a packing bound with the
dimension of the space of frame differences, rather than the number of ambient coordinates.

The separation and packing argument for frame images is from
`New.Filling.encard_image_frameImage_le` in `grh/src/New/Spanning/Unfolding/Packing.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh).
-/

public section

open NumberField NumberField.mixedEmbedding Set

namespace ContinuousLinearEquiv

variable {K E ι : Type*} [Field K] [NumberField K] [Fintype ι]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Classical in
/-- If a nonzero `d` clears the denominators of the coordinate differences of two distinct
number-field tuples, their distance after the mixed embedding and a real change of coordinates,
times the house of `d` and the inverse operator norm, is at least one. -/
theorem one_le_house_mul_norm_symm_mul_dist_of_isIntegral_sub
    (e : (ι → mixedSpace K) ≃L[ℝ] E) {d : K} (hd : d ≠ 0) {x y : ι → K} (hxy : x ≠ y)
    (hint : ∀ i, IsIntegral ℤ (d * (x i - y i))) :
    1 ≤ (house d * ‖e.symm.toContinuousLinearMap‖) *
      dist (e (fun i ↦ mixedEmbedding K (x i))) (e (fun i ↦ mixedEmbedding K (y i))) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  let u := e (fun j ↦ mixedEmbedding K (x j))
  let v := e (fun j ↦ mixedEmbedding K (y j))
  have he : (e.symm.toContinuousLinearMap (u - v)) i = mixedEmbedding K (x i - y i) := by
    simp [u, v]
  calc
    1 ≤ house (d * (x i - y i)) :=
      one_le_house_of_isIntegral (hint i) (mul_ne_zero hd (sub_ne_zero.mpr hi))
    _ ≤ house d * ‖(e.symm.toContinuousLinearMap (u - v)) i‖ := by
      rw [he, ← TauCeti.NumberField.norm_mixedEmbedding, map_mul,
        ← TauCeti.NumberField.norm_mixedEmbedding d]
      exact norm_mul_le _ _
    _ ≤ house d * (‖e.symm.toContinuousLinearMap‖ * ‖u - v‖) := by
      refine mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ i).trans ?_) (house_nonneg _)
      exact e.symm.toContinuousLinearMap.le_opNorm _
    _ = _ := by rw [dist_eq_norm, mul_assoc]

open scoped Classical in
/-- Count number-field tuples of bounded archimedean diameter after a real change of coordinates.
A common multiplier `d ≠ 0` makes every coordinate of every pairwise difference integral. If the
transformed differences lie in `V`, the packing bound uses only the real dimension of `V`. -/
theorem finite_and_ncard_le_of_isIntegral_sub
    (e : (ι → mixedSpace K) ≃L[ℝ] E) (V : Submodule ℝ E)
    {S : Set (ι → K)} {d : K} (hd : d ≠ 0) (R : NNReal)
    (hint : ∀ x ∈ S, ∀ y ∈ S, ∀ i, IsIntegral ℤ (d * (x i - y i)))
    (hV : ∀ x ∈ S, ∀ y ∈ S,
      e (fun i ↦ mixedEmbedding K (x i)) - e (fun i ↦ mixedEmbedding K (y i)) ∈ V)
    (hR : ∀ x ∈ S, ∀ y ∈ S,
      dist (e (fun i ↦ mixedEmbedding K (x i))) (e (fun i ↦ mixedEmbedding K (y i))) ≤ R) :
    S.Finite ∧ (S.ncard : ℝ) ≤
      (1 + 2 * R * (house d * ‖e.symm.toContinuousLinearMap‖)) ^ Module.finrank ℝ V := by
  let C := house d * ‖e.symm.toContinuousLinearMap‖
  let f (x : ι → K) := e (fun i ↦ mixedEmbedding K (x i))
  have hsep (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hne : x ≠ y) :
      1 ≤ C * dist (f x) (f y) :=
    e.one_le_house_mul_norm_symm_mul_dist_of_isIntegral_sub hd hne (hint x hx y hy)
  by_cases hC : 0 < C
  · have : FiniteDimensional ℝ E := e.toLinearEquiv.finiteDimensional
    have hf : Function.Injective f := fun x y h ↦
      funext fun i ↦ (mixedEmbedding_injective K) (congrFun (e.injective h) i)
    obtain ⟨hfin, hcount⟩ := V.finite_and_ncard_le_of_dist_bounds (S := f '' S)
      (R := R) (inv_pos.mpr hC)
      (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact hV x hx y hy)
      (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact hR x hx y hy)
      (by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
        exact (inv_le_iff_one_le_mul₀ hC).mpr
          (by simpa only [mul_comm C] using hsep x hx y hy (ne_of_apply_ne f hne)))
    refine ⟨Set.Finite.of_finite_image hfin hf.injOn, ?_⟩
    simpa only [hf.injOn.ncard_image, div_inv_eq_mul, C] using hcount
  · have hzero : C = 0 :=
      le_antisymm (le_of_not_gt hC) (mul_nonneg (house_nonneg _) (norm_nonneg _))
    have hs : S.Subsingleton := fun x hx y hy ↦ by
      by_contra hne
      have h := hsep x hx y hy hne
      rw [hzero, zero_mul] at h
      exact zero_lt_one.not_ge h
    refine ⟨hs.finite, ?_⟩
    have hop : house d * ‖e.symm.toContinuousLinearMap‖ = 0 := hzero
    rw [hop, mul_zero, add_zero, one_pow]
    exact_mod_cast (Set.ncard_le_one hs.finite).mpr hs

end ContinuousLinearEquiv
