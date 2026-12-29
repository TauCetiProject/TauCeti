/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.PowersetCard
public import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Convex.MixedVolume.Minkowski
import TauCeti.Analysis.Convex.Topology
import TauCeti.Data.Fintype.EmbeddingFiber

/-!
# The volume of a zonotope

Let `E` be a real inner product space of finite dimension `d` and let `a` be a finite family of
vectors of `E`, of any length. The zonotope `∑ i, [0, a i]` is Mathlib's `parallelepiped ℝ a`. Its
volume is the sum, over the `d`-element subsets `s` of the index set, of the volumes of the
parallelepipeds spanned by the vectors `a i` with `i ∈ s`, each of which is the square root of a
Gram determinant:

  `vol (∑ i, [0, a i]) = ∑_{#s = d} √(det (⟪a i, a j⟫)_{i, j ∈ s})`.

For a family of exactly `d` vectors this is the volume formula for a parallelepiped
(`TauCeti.volume_parallelepiped`); for fewer than `d` vectors both sides are `0`.

Such a sum is the volume of a Minkowski sum of segments, so Minkowski's theorem expresses it through
the mixed volumes of `d` of the segments, and the mixed volume of `d` segments is the volume of the
parallelepiped they span (`TauCeti.mixedVolume_segment_zero`).

## Main results

* `TauCeti.volume_real_parallelepiped_eq_sum_powersetCard`: the volume of the zonotope
  `∑ i, [0, a i]`.
* `TauCeti.volume_real_sum_segment`: the volume of a Minkowski sum `∑ i, [x i, y i]` of segments.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, (14.35), p. 614,
  and (14.39), p. 615, for the intrinsic volumes of zonoids and zonotopes, of which the volume is
  the top one.
-/

public section

open Bornology MeasureTheory Module Set
open scoped Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- `d!` times the volume of the zonotope spanned by the family `a` is the sum of the volumes of the
parallelepipeds spanned by the `d`-tuples of members of `a`, repetitions allowed. -/
private theorem factorial_mul_volume_real_parallelepiped (a : ι → E) :
    (finrank ℝ E).factorial * volume.real (parallelepiped ℝ a) =
      ∑ w : Fin (finrank ℝ E) → ι, volume.real (parallelepiped ℝ (a ∘ w)) := by
  -- Read `E` in the coordinates of an orthonormal basis, which preserve volume.
  let e : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) :=
    (stdOrthonormalBasis ℝ E).repr.toContinuousLinearEquiv.trans (EuclideanSpace.equiv _ ℝ)
  have he : MeasurePreserving e :=
    (PiLp.volume_preserving_ofLp _).comp (stdOrthonormalBasis ℝ E).measurePreserving_repr
  have hvol (S : Set E) : volume.real (e '' S) = volume.real S := by
    rw [measureReal_def, measureReal_def,
      ← he.measure_preimage_emb e.toHomeomorph.measurableEmbedding, preimage_image_eq _ e.injective]
  have h := factorial_mul_volume_sum_smul (P := fun i ↦ segment ℝ 0 (e (a i))) (c := fun _ ↦ 1)
    (fun i ↦ convex_segment _ _) (fun i ↦ ⟨0, left_mem_segment ℝ _ _⟩)
    (fun i ↦ (isCompact_segment ℝ _ _).isBounded) fun _ ↦ zero_le_one
  simp only [one_smul, Finset.prod_const_one, one_mul, ← parallelepiped_eq_sum_segment] at h
  have ha : e '' parallelepiped ℝ a = parallelepiped ℝ (fun i ↦ e (a i)) :=
    image_parallelepiped e.toLinearMap a
  have haw (w : Fin (finrank ℝ E) → ι) :
      e '' parallelepiped ℝ (a ∘ w) = parallelepiped ℝ (fun k ↦ e (a (w k))) :=
    image_parallelepiped e.toLinearMap (a ∘ w)
  rw [← hvol, ha, h]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← hvol, haw, ← mixedVolume_segment_zero, Function.comp_def]

/-- The volume of the parallelepiped spanned by a `d`-tuple is the square root of its Gram
determinant. -/
private theorem volume_real_parallelepiped_fin (v : Fin (finrank ℝ E) → E) :
    volume.real (parallelepiped ℝ v) = √(Matrix.gram ℝ v).det := by
  rw [measureReal_def, volume_parallelepiped v (Fintype.card_fin _),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- **The volume of a zonotope.** For a finite family `a` of vectors in a real inner product space
of dimension `d`, the volume of the zonotope `∑ i, [0, a i]`, which is `parallelepiped ℝ a`, is the
sum over the `d`-element sets `s` of indices of the square root of the Gram determinant of the
`a i` with `i ∈ s`. -/
theorem volume_real_parallelepiped_eq_sum_powersetCard [DecidableEq ι] (a : ι → E) :
    volume.real (parallelepiped ℝ a) = ∑ s : Set.powersetCard ι (finrank ℝ E),
      √(Matrix.gram ℝ fun i : s.val ↦ a i).det := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (finrank ℝ E).factorial_ne_zero) ?_
  rw [factorial_mul_volume_real_parallelepiped, ← nsmul_eq_mul,
    ← Set.powersetCard.sum_comp_ofFinEmb,
    ← Fintype.sum_subtype_add_sum_subtype (fun w : Fin (finrank ℝ E) → ι ↦ Function.Injective w)]
  -- A tuple with a repeated index spans a null parallelepiped.
  have hzero (w : {w : Fin (finrank ℝ E) → ι // ¬ Function.Injective w}) :
      volume.real (parallelepiped ℝ (a ∘ w.val)) = 0 := by
    rw [volume_real_parallelepiped_fin, Real.sqrt_eq_zero']
    by_contra hdet
    exact w.property
      (Matrix.linearIndependent_of_det_gram_ne_zero (not_le.1 hdet).ne').injective.of_comp
  rw [Finset.sum_eq_zero fun w _ ↦ hzero w, add_zero]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  -- An injective tuple enumerates its image, and the Gram determinant ignores the order.
  let f : Fin (finrank ℝ E) ↪ ι := ⟨w.val, w.property⟩
  let σ : Fin (finrank ℝ E) ≃ (Set.powersetCard.ofFinEmb _ ι f).val :=
    Equiv.ofBijective (fun k ↦ ⟨f k, by simp⟩)
      ⟨fun k l h ↦ f.injective (congrArg Subtype.val h), fun i ↦ by
        obtain ⟨k, hk⟩ := (Set.powersetCard.mem_ofFinEmb_iff_mem_range _ _ f i).1 i.property
        exact ⟨k, Subtype.ext hk⟩⟩
  rw [volume_real_parallelepiped_fin, ← Matrix.det_submatrix_equiv_self σ, Matrix.submatrix_gram]
  simp only [Function.comp_def, σ, f, Equiv.ofBijective_apply, Function.Embedding.coeFn_mk]

/-- **The volume of a Minkowski sum of segments.** In a real inner product space of dimension `d`,
the volume of `∑ i, [x i, y i]` is the sum over the `d`-element sets `s` of indices of the square
root of the Gram determinant of the differences `y i - x i` with `i ∈ s`. -/
theorem volume_real_sum_segment [DecidableEq ι] (x y : ι → E) :
    volume.real (∑ i, segment ℝ (x i) (y i)) = ∑ s : Set.powersetCard ι (finrank ℝ E),
      √(Matrix.gram ℝ fun i : s.val ↦ y i - x i).det := by
  have hseg (i : ι) : segment ℝ (x i) (y i) = {x i} + segment ℝ 0 (y i - x i) := by
    rw [singleton_add, segment_translate_image, add_zero, add_sub_cancel]
  have hsum : ∑ i, segment ℝ (x i) (y i) = {∑ i, x i} + parallelepiped ℝ fun i ↦ y i - x i := by
    simp only [hseg, Finset.sum_add_distrib, parallelepiped_eq_sum_segment,
      ← coe_singletonAddMonoidHom, map_sum]
  rw [hsum, singleton_add, image_add_left, measureReal_def, measure_preimage_add,
    ← measureReal_def, volume_real_parallelepiped_eq_sum_powersetCard]

end TauCeti
