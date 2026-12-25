/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Completion
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Fibre

import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.VerticalGeneralization

/-!
# The fibre of an affinoid adic spectrum over a point

Let `A` be a Tate ring, `(B, B⁺)` a Huber pair over `A` and `x` a point of `Spa (A, A⁺)` with
completed residue pair `(K, K⁺)`. The projection from `Spa ((B, B⁺) ⊗̂_A (K, K⁺))` to
`Spa (B, B⁺)` is an embedding. Its image is the preimage of the image of `Spa (K, K⁺)`. When `x`
has rank at most one, this is the fibre over `x`. The main theorem is
`isEmbedding_and_range_spaComap_completedTensor_residueField`;
`range_spaComap_residueFieldCompletionHom` computes the image of `Spa (K, K⁺)`, and
`dense_setOf_mul_residueFieldCompletionMap_eq` is the density of fractions in `K`.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, (1.2.4).
-/

public section

namespace TauCeti.ValuationSpectrum

open Topology TauCeti.Huber

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- Fractions `a / s` of elements of `A` are dense in the completed residue field of a point. -/
theorem dense_setOf_mul_residueFieldCompletionMap_eq (v : Spv A) :
    Dense {k : (residueFieldValuation v).Completion |
      ∃ a s : A, IsUnit (residueFieldCompletionMap v s) ∧
        k * residueFieldCompletionMap v s = residueFieldCompletionMap v a} := by
  refine UniformSpace.Completion.denseRange_coe.mono ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨a', s', hs', h⟩ := IsFractionRing.div_surjective (A := A ⧸ v.supp) w.ofVal
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s'
  have hs : residueFieldCompletionMap v s ≠ 0 := by
    rw [Ne, ← RingHom.mem_ker, ker_residueFieldCompletionMap, ← Ideal.Quotient.eq_zero_iff_mem]
    exact nonZeroDivisors.ne_zero hs'
  refine ⟨a, s, isUnit_iff_ne_zero.mpr hs, ?_⟩
  rw [residueFieldCompletionMap_apply, residueFieldCompletionMap_apply,
    ← UniformSpace.Completion.coe_mul]
  congr 1
  apply WithVal.ofVal_injective
  have hne : algebraMap (A ⧸ v.supp) v.supp.ResidueField (Ideal.Quotient.mk _ s) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero hs')
  simp only [WithVal.ofVal_mul, WithVal.algebraMap_right_apply, WithVal.ofVal_toVal,
    IsScalarTower.algebraMap_apply A (A ⧸ v.supp) v.supp.ResidueField,
    Ideal.Quotient.algebraMap_eq]
  rw [← h, div_mul_cancel₀ _ hne]

/-- A point of rank at most one over a Tate ring is the only point in the image of the spectrum
of its completed residue pair. -/
theorem range_spaComap_residueFieldCompletionHom [IsTateRing A] (P : Pair A) (x : spa P.plus)
    [IsHuberRing (residueFieldValuation x.val).Completion]
    (hx : @ValuativeRel.IsRankLeOne A _ x.val.toValuativeRel) :
    Set.range (residueFieldCompletionHom P x).spaComap = {x} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨_, residueFieldCompletionHom_spaComap_point P x⟩)
  rintro _ ⟨y, rfl⟩
  set z := (residueFieldCompletionHom P x).spaComap y
  have h : z.val ⤳ x.val :=
    (residueFieldCompletionHom_spaComap_specializes P x y).map continuous_subtypeVal
  have hz : z.val.IsContinuous := ((mem_spa_iff _ _).mp z.property).1
  have hsupp := hz.supp_eq_of_specializes (isAnalyticPoint_of_isTateRing x.val) h
  refine Subtype.ext (eq_of_specializes_of_isRankLeOne h hsupp hx ?_)
  rintro ⟨p, hp⟩
  have hopen := (trivialSection_mem_spa_iff P.plus p).mp (hp ▸ z.property)
  rw [← supp_trivialSection p, hp, hsupp] at hopen
  exact (isAnalyticPoint_def _).mp (isAnalyticPoint_of_isTateRing x.val) hopen

variable [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [Algebra A B] [IsAdicHom (algebraMap A B)]

/-- **The fibre of an affinoid adic spectrum over a point of rank at most one** (Huber (1.2.4),
affinoid case over a Tate ring). Let the completed residue field `κ(x)` be an `A`-algebra through
the canonical map, and let this map be adic. Then the projection from `Spa ((B, B⁺) ⊗̂_A κ(x))` is
an embedding with image the fibre of `Spa (B, B⁺)` over `x`. -/
theorem isEmbedding_and_range_spaComap_completedTensor_residueField [IsTateRing A]
    (P : Pair A) (S : Pair B) (x : spa P.plus)
    [IsHuberRing (residueFieldValuation x.val).Completion]
    [Algebra A (residueFieldValuation x.val).Completion]
    [IsAdicHom (algebraMap A (residueFieldValuation x.val).Completion)]
    (halg : algebraMap A (residueFieldValuation x.val).Completion =
      residueFieldCompletionMap x.val)
    (hx : @ValuativeRel.IsRankLeOne A _ x.val.toValuativeRel) :
    IsEmbedding (Pair.completedTensor.inl A S (residueFieldCompletionPair x.val)).spaComap ∧
      Set.range (Pair.completedTensor.inl A S (residueFieldCompletionPair x.val)).spaComap =
        {y | comap (algebraMap A B) y.val = x.val} := by
  refine ⟨isEmbedding_spaComap_completedTensor_inl S _ ?_, ?_⟩
  · simpa only [halg] using dense_setOf_mul_residueFieldCompletionMap_eq x.val
  have hrange : (Set.range fun y : spa (residueFieldCompletionPair x.val).plus ↦
      comap (algebraMap A (residueFieldValuation x.val).Completion) y.val) = {x.val} := by
    have h := congrArg (Subtype.val '' ·) (range_spaComap_residueFieldCompletionHom P x hx)
    simp only [← Set.range_comp, Set.image_singleton] at h
    simpa only [Function.comp_def, Pair.Hom.spaComap_val, residueFieldCompletionHom_toRingHom,
      halg] using h
  rw [range_spaComap_completedTensor_inl, hrange]
  simp only [Set.mem_singleton_iff]

end TauCeti.ValuationSpectrum

end
