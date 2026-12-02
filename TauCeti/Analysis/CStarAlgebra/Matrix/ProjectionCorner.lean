/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
public import TauCeti.Analysis.CStarAlgebra.Matrix.EuclideanCLM
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.RangeProjection

/-!
# Full matrix algebras as projection corners

For a projection of rank `r` in a full matrix algebra, an orthonormal basis of its range identifies
the supported corner with `M_r(ℂ)`. Compression into that basis is completely positive and
extension by zero embeds `M_r(ℂ)` as the corner by a star homomorphism.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder

namespace CStarMatrix

open ContinuousLinearMap

variable {n : Type*} [Fintype n] {Q : CStarMatrix n n ℂ}

/-- A rank-`r` projection `Q` determines a corner embedding of `M_r(ℂ)` with a completely positive
compression in the other direction. Embedding the compression is the operation `X ↦ Q X Q`. -/
theorem exists_projectionCorner (hQ : IsStarProjection Q) :
    let r := (ofMatrix.symm Q).rank
    ∃ (ι : CStarMatrix (Fin r) (Fin r) ℂ →⋆ₙₐ[ℂ] CStarMatrix n n ℂ)
      (κ : CStarMatrix n n ℂ →CP CStarMatrix (Fin r) (Fin r) ℂ),
      Function.Injective ι ∧ ι 1 = Q ∧ κ Q = 1 ∧ ∀ X, ι (κ X) = Q * X * Q := by
  classical
  intro r
  let P := toEuclideanCLM Q
  let U := P.range
  have hdim : Module.finrank ℂ U = r := finrank_range_toEuclideanCLM Q
  let b := (stdOrthonormalBasis ℂ U).reindex (finCongr hdim)
  let V := U.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  have hVrange : V.toContinuousLinearMap.range = U := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (b.repr.symm y).property
    · intro hx
      exact ⟨b.repr ⟨x, hx⟩, by simp [V]⟩
  obtain ⟨_, hP⟩ : ∃ _ : U.HasOrthogonalProjection, P = U.starProjection :=
    isStarProjection_iff_eq_starProjection_range.mp (hQ.map toEuclideanCLM)
  have hVV : V.toContinuousLinearMap ∘L V.toContinuousLinearMap.adjoint = P := by
    rw [comp_adjoint_eq_starProjection_range V.isometry, hP, Submodule.starProjection_inj]
    exact hVrange
  let ι := toEuclideanCLM.symm.toNonUnitalStarAlgHom.comp
    (V.cornerNonUnitalStarAlgHom.comp toEuclideanCLM.toNonUnitalStarAlgHom)
  let κ := (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap
    (toEuclideanCLM (n := Fin r)).symm.toNonUnitalStarAlgHom).comp
    (V.toContinuousLinearMap.conjAdjoint.comp
      (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap
        (toEuclideanCLM (n := n)).toNonUnitalStarAlgHom))
  have hinj : Function.Injective ι := fun X Y h ↦ by simpa [ι] using h
  have hι (X : CStarMatrix (Fin r) (Fin r) ℂ) :
      toEuclideanCLM (ι X) = V.cornerEmbedding (toEuclideanCLM X) := by
    simp [ι]
  have hκ (X : CStarMatrix n n ℂ) :
      toEuclideanCLM (κ X) = (toEuclideanCLM X).compression V.toContinuousLinearMap := by
    simp [κ, compression_def]
  have hι1 : ι 1 = Q := by
    refine EquivLike.injective toEuclideanCLM ?_
    rw [hι, map_one, V.cornerEmbedding_one, hVV]
  have hcorner (X : CStarMatrix n n ℂ) : ι (κ X) = Q * X * Q := by
    refine EquivLike.injective toEuclideanCLM ?_
    rw [hι, hκ, V.cornerEmbedding_compression, hVV, map_mul, map_mul, compression_def]
    have hPs : star P = P := (hQ.isSelfAdjoint.map toEuclideanCLM).star_eq
    simp [← star_eq_adjoint, hPs, P, mul_def, comp_assoc]
  refine ⟨ι, κ, hinj, hι1, hinj ?_, hcorner⟩
  rw [hcorner, hι1, hQ.isIdempotentElem.eq, hQ.isIdempotentElem.eq]

end CStarMatrix
