/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Completion
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Fibre.Basic

/-!
# The fibre of an affinoid adic spectrum over a point

Let `A` be a Tate ring, `(B, B⁺)` a Huber pair over `A` and `x` a point of `Spa (A, A⁺)` with
completed residue pair `(K, K⁺)`. The projection from `Spa ((B, B⁺) ⊗̂_A (K, K⁺))` to
`Spa (B, B⁺)` is an embedding. Its image consists of the points lying over generizations of `x`.
When `x` has rank at most one, this is the fibre over `x`. The main theorem is
`isEmbedding_and_range_spaComap_completedTensor_residueFieldCompletionPair`, and
`range_spaComap_completedTensor_residueFieldCompletionPair_of_isRankLeOne` is the rank one case.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, (1.2.4).
-/

public section

namespace TauCeti.ValuationSpectrum

open Topology TauCeti.Huber

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

variable [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [Algebra A B] [IsAdicHom (algebraMap A B)]

/-- **The preimage of the generizations of a point** (Huber (1.2.4), affinoid case over a Tate
ring). Let the completed residue field `κ(x)` be an `A`-algebra through the canonical map, and let
this map be adic. Then the projection from `Spa ((B, B⁺) ⊗̂_A κ(x))` is an embedding whose image
consists of the points of `Spa (B, B⁺)` lying over generizations of `x`. -/
theorem isEmbedding_and_range_spaComap_completedTensor_residueFieldCompletionPair [IsTateRing A]
    (P : Pair A) (S : Pair B) (x : spa P.plus)
    [IsHuberRing (residueFieldValuation x.val).Completion]
    [Algebra A (residueFieldValuation x.val).Completion]
    [IsAdicHom (algebraMap A (residueFieldValuation x.val).Completion)]
    (halg : algebraMap A (residueFieldValuation x.val).Completion =
      residueFieldCompletionMap x.val) :
    IsEmbedding (Pair.completedTensor.inl A S (residueFieldCompletionPair x.val)).spaComap ∧
      Set.range (Pair.completedTensor.inl A S (residueFieldCompletionPair x.val)).spaComap =
        {y | comap (algebraMap A B) y.val ⤳ x.val} := by
  refine ⟨isEmbedding_spaComap_completedTensor_inl S _ ?_, ?_⟩
  · simpa only [halg] using dense_setOf_mul_residueFieldCompletionMap_eq x.val
  rw [range_spaComap_completedTensor_inl]
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    have h := (residueFieldCompletionHom_spaComap_specializes P x w).map continuous_subtypeVal
    rwa [Pair.Hom.spaComap_val, residueFieldCompletionHom_toRingHom, ← halg, hw] at h
  · intro h
    have hc : (comap (algebraMap A B) y.val).IsContinuous :=
      ((mem_spa_iff _ _).mp y.property).1.comap
        (IsAdicHom.continuous (inferInstance : IsAdicHom (algebraMap A B)))
    obtain ⟨w, hw⟩ := exists_comap_residueFieldCompletionMap_eq x.val
      (isAnalyticPoint_of_isTateRing x.val) hc h
    exact ⟨w, by rw [halg]; exact hw⟩

/-- Over a Tate ring, the image of the projection from `Spa ((B, B⁺) ⊗̂_A κ(x))` at a point `x` of
rank at most one is the fibre of `Spa (B, B⁺)` over `x`. -/
theorem range_spaComap_completedTensor_residueFieldCompletionPair_of_isRankLeOne [IsTateRing A]
    (P : Pair A) (S : Pair B) (x : spa P.plus)
    [IsHuberRing (residueFieldValuation x.val).Completion]
    [Algebra A (residueFieldValuation x.val).Completion]
    [IsAdicHom (algebraMap A (residueFieldValuation x.val).Completion)]
    (halg : algebraMap A (residueFieldValuation x.val).Completion =
      residueFieldCompletionMap x.val)
    (hx : @ValuativeRel.IsRankLeOne A _ x.val.toValuativeRel) :
    Set.range (Pair.completedTensor.inl A S (residueFieldCompletionPair x.val)).spaComap =
      {y | comap (algebraMap A B) y.val = x.val} := by
  have hrange : (Set.range fun y : spa (residueFieldCompletionPair x.val).plus ↦
      comap (algebraMap A (residueFieldValuation x.val).Completion) y.val) = {x.val} := by
    have h := congrArg (Subtype.val '' ·)
      (range_spaComap_residueFieldCompletionHom_of_isRankLeOne P x
        (isAnalyticPoint_of_isTateRing x.val) hx)
    simp only [← Set.range_comp, Set.image_singleton] at h
    simpa only [Function.comp_def, Pair.Hom.spaComap_val, residueFieldCompletionHom_toRingHom,
      halg] using h
  rw [range_spaComap_completedTensor_inl, hrange]
  simp only [Set.mem_singleton_iff]

end TauCeti.ValuationSpectrum

end
