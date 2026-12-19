/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.MorphismProperty
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Closed immersions are not étale local on the source

For the identity of a nonempty scheme `X`, consider the two commutative squares with étale
surjective vertical sides whose top arrows are the identity of `X` and the fold
`X ⨿ X ⟶ X`. The first top arrow is a closed immersion and the second is not, as it identifies the
two copies of a point. So the conclusion of
`CategoryTheory.MorphismProperty.iff_of_etale_surjective_commSq` fails for closed immersions, which
are not local at the source, not even for the Zariski topology: the fold is a closed immersion on
each member of the open cover of `X ⨿ X` by its two summands. We record this for the affine line
over `ℤ`.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- The fold `X ⨿ X ⟶ X` of a nonempty scheme is not a closed immersion: it is not injective. -/
theorem not_isClosedImmersion_coprodDesc_id (X : Scheme.{u}) [Nonempty X] :
    ¬ IsClosedImmersion (coprod.desc (𝟙 X) (𝟙 X)) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  refine inl_ne_inr X X x x
    ((coprod.desc (𝟙 X) (𝟙 X)).isClosedEmbedding.injective ?_)
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, coprod.inl_desc, coprod.inr_desc]

/-- Closed immersions are not local at the source for the Zariski topology, hence not for the
étale topology. -/
theorem not_isZariskiLocalAtSource_isClosedImmersion :
    ¬ IsZariskiLocalAtSource @IsClosedImmersion.{u} := by
  intro h
  let X : Scheme.{u} := Spec (.of (ULift.{u} ℤ))
  refine not_isClosedImmersion_coprodDesc_id X
    (IsZariskiLocalAtSource.of_openCover (coprodOpenCover.{u, 0} X X) fun i ↦ ?_)
  rcases i with _ | _
  · simpa [coprodOpenCover] using (inferInstance : IsClosedImmersion (𝟙 X))
  · simpa [coprodOpenCover] using (inferInstance : IsClosedImmersion (𝟙 X))

/-- Over the identity of a nonempty scheme `X`, the commutative square with étale surjective
vertical sides whose top arrow is the fold `X ⨿ X ⟶ X` has no closed immersion on top, while the
square whose top arrow is the identity has one. -/
theorem etale_surjective_commSq_coprodDesc_id (X : Scheme.{u}) [Nonempty X] :
    Etale (coprod.desc (𝟙 X) (𝟙 X)) ∧ Surjective (coprod.desc (𝟙 X) (𝟙 X)) ∧
    IsClosedImmersion (𝟙 X) ∧ ¬ IsClosedImmersion (coprod.desc (𝟙 X) (𝟙 X)) :=
  have : IsZariskiLocalAtSource (@Etale : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : Surjective (coprod.inl ≫ coprod.desc (𝟙 X) (𝟙 X)) := by
    rw [coprod.inl_desc]; infer_instance
  ⟨IsZariskiLocalAtSource.of_openCover (coprodOpenCover.{u, 0} X X) (by
      rintro (_ | _) <;> simpa [coprodOpenCover] using (inferInstance : Etale (𝟙 X))),
    Surjective.of_comp coprod.inl _, inferInstance, not_isClosedImmersion_coprodDesc_id X⟩

/-- The squares over the identity of the affine line `𝔸¹_ℤ = Spec ℤ[t]`. -/
example : ¬ IsClosedImmersion
    (coprod.desc (𝟙 (Spec (.of (Polynomial ℤ)))) (𝟙 (Spec (.of (Polynomial ℤ))))) :=
  (etale_surjective_commSq_coprodDesc_id _).2.2.2

end AlgebraicGeometry
