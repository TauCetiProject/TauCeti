/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.RingTheory.ReesAlgebra.BaseChange

/-!
# Base change of blowups of affine schemes

Let `I` be an ideal of a commutative ring `R` and let `S` be an `R`-algebra, with extended ideal
`IS = I.map (algebraMap R S)`. The blowup of `Spec R` along `V(I)` is `Proj R[It]`, with structure
morphism `Proj.toSpecCoeff` to `Spec R`. The base change of the Rees algebra
(`reesAlgebra.baseChangeGradedAlgHom`) is a surjective graded homomorphism
`S ⊗[R] R[It] ⟶ S[(IS)t]`, and `Proj` commutes with arbitrary extension of the coefficient ring
(`AlgebraicGeometry.Proj.baseChangeIso`). Together they give a comparison morphism over `Spec S`

`Proj S[(IS)t] ⟶ Spec S ×_{Spec R} Proj R[It]`

from the blowup of `Spec S` along the inverse image `V(IS)` of the centre to the base change of
the blowup of `Spec R`. It is always a closed immersion, and it is an isomorphism when `S` is flat
over `R`: then the blowup of `Spec S` along `V(IS)` is the base change of the blowup of `Spec R`
along `V(I)`. In particular blowing up commutes with localizations `R ⟶ R_f` and with étale
`R`-algebras.

Over a local ring `A`, let `I = (a, b)` with `b² ∈ a I`, so that the chart `Spec A[I/a]` is the
whole blowup. If the closed fibre of `A[I/a]` is a finite étale algebra over the residue field
`κ`, then the base change of the blowup to a field-valued point of the closed point of `Spec A`
is finite étale of rank `dim_κ (κ ⊗[A] A[I/a])`.

## Main definitions

* `TauCeti.AlgebraicGeometry.affineBlowupBaseChangeHom I S`: the comparison morphism from the
  blowup of `Spec S` along `V(IS)` to the base change of the blowup of `Spec R` along `V(I)`.

## Main results

* `TauCeti.AlgebraicGeometry.affineBlowupBaseChangeHom_snd`: the comparison lies over `Spec S`.
* `TauCeti.AlgebraicGeometry.isClosedImmersion_affineBlowupBaseChangeHom`: the comparison is a
  closed immersion.
* `TauCeti.AlgebraicGeometry.isIso_affineBlowupBaseChangeHom_of_injective` and
  `TauCeti.AlgebraicGeometry.isPullback_affineBlowup_of_injective`: injectivity of the Rees
  algebra comparison gives an isomorphism of blowups and a cartesian square.
* `TauCeti.AlgebraicGeometry.isIso_affineBlowupBaseChangeHom`: for flat `S`, it is an isomorphism.
* `TauCeti.AlgebraicGeometry.isPullback_affineBlowup_of_flat`: for flat `S`, the square formed by
  the two blowups over `Spec S ⟶ Spec R` is cartesian.
* `TauCeti.AlgebraicGeometry.etale_isFinite_finrank_of_isPullback_toSpecCoeff`: when a single
  chart is the whole blowup of a local ring and its closed fibre is finite étale, the base change
  of the blowup to a field-valued point of the closed point is finite étale of the same rank.

## References

* [The Stacks Project, Section *Blowing up*](https://stacks.math.columbia.edu/tag/01OF), the
  lemma comparing the blowup of the inverse image of the centre with the base change of the
  blowup: it is a closed subscheme, equal to it after flat base change.
-/

public section

open CategoryTheory CategoryTheory.Limits reesAlgebra

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {R : Type u} [CommRing R] (I : Ideal R) (S : Type u) [CommRing S] [Algebra R S]

/-- **The comparison of blowups under base change.** The morphism from the blowup `Proj S[(IS)t]`
of `Spec S` along `V(IS)` to the base change `Spec S ×_{Spec R} Proj R[It]` of the blowup of
`Spec R` along `V(I)`, induced by the base change `S ⊗[R] R[It] ⟶ S[(IS)t]` of Rees algebras.
It is a closed immersion (`isClosedImmersion_affineBlowupBaseChangeHom`), and an isomorphism for
flat `S` (`isIso_affineBlowupBaseChangeHom`). -/
noncomputable def affineBlowupBaseChangeHom :
    Proj (grade (I.map (algebraMap R S))) ⟶
      pullback (Proj.toSpecCoeff (grade I)) (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Proj.map (baseChangeGradedAlgHom I S).toGradedRingHom
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (baseChangeGradedAlgHom_surjective I S)) ≫
    (Proj.baseChangeIso (grade I) S).hom

/-- The projection of the comparison to the blowup of `Spec R` is the morphism of projective
spectra induced by the base change of Rees algebras, followed by the coefficient projection. -/
@[reassoc (attr := simp)]
theorem affineBlowupBaseChangeHom_fst :
    affineBlowupBaseChangeHom I S ≫ pullback.fst _ _ =
      Proj.map (baseChangeGradedAlgHom I S).toGradedRingHom
          (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (baseChangeGradedAlgHom_surjective I S)) ≫
        Proj.baseChangeProjection (grade I) S := by
  simp [affineBlowupBaseChangeHom]

/-- The comparison of blowups is a morphism over `Spec S`. -/
@[reassoc (attr := simp)]
theorem affineBlowupBaseChangeHom_snd :
    affineBlowupBaseChangeHom I S ≫ pullback.snd _ _ =
      Proj.toSpecCoeff (grade (I.map (algebraMap R S))) := by
  rw [affineBlowupBaseChangeHom, Category.assoc, Proj.baseChangeIso_hom_snd]
  refine Proj.map_toSpecCoeff _ _ _ fun s ↦ Subtype.ext ?_
  simpa using (baseChangeHom I S).commutes s

/-- **The blowup of the inverse image of the centre is a closed subscheme of the base change of
the blowup**: the comparison `Proj S[(IS)t] ⟶ Spec S ×_{Spec R} Proj R[It]` is a closed
immersion, for every `R`-algebra `S`. -/
instance isClosedImmersion_affineBlowupBaseChangeHom :
    IsClosedImmersion (affineBlowupBaseChangeHom I S) := by
  have := Proj.isClosedImmersion_map (baseChangeGradedAlgHom I S).toGradedRingHom
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (baseChangeGradedAlgHom_surjective I S))
    (baseChangeGradedAlgHom_surjective I S)
  rw [affineBlowupBaseChangeHom]
  infer_instance

/-- **Blowing up commutes with base change when the comparison of Rees algebras is injective**:
the comparison `Proj S[(IS)t] ⟶ Spec S ×_{Spec R} Proj R[It]` is an isomorphism whenever
`reesAlgebra.baseChangeHom I S` is injective. -/
theorem isIso_affineBlowupBaseChangeHom_of_injective
    (hinj : Function.Injective (reesAlgebra.baseChangeHom I S)) :
    IsIso (affineBlowupBaseChangeHom I S) := by
  have := (Proj.mapIso (reesAlgebra.baseChangeGradedAlgHom I S).toGradedRingHom
    (reesAlgebra.baseChangeGradedAlgHomSymmOfInjective I S hinj).toGradedRingHom
    (reesAlgebra.baseChangeGradedAlgHom_rightInverse_of_injective I S hinj)
    (reesAlgebra.baseChangeGradedAlgHom_leftInverse_of_injective I S hinj)).isIso_hom
  rw [Proj.mapIso_hom] at this
  rw [affineBlowupBaseChangeHom]
  infer_instance

/-- **Blowing up commutes with flat base change**: for flat `S`, the comparison
`Proj S[(IS)t] ⟶ Spec S ×_{Spec R} Proj R[It]` is an isomorphism. -/
instance isIso_affineBlowupBaseChangeHom [Module.Flat R S] :
    IsIso (affineBlowupBaseChangeHom I S) :=
  isIso_affineBlowupBaseChangeHom_of_injective I S (reesAlgebra.baseChangeHom_injective I S)

/-- **The blowup of `Spec S` along `V(IS)` is the base change of the blowup of `Spec R` along
`V(I)`** whenever the comparison of Rees algebras is injective: the square formed by the projection
of the comparison to `Proj R[It]` and the structure morphisms over `Spec S ⟶ Spec R` is
cartesian. -/
theorem isPullback_affineBlowup_of_injective
    (hinj : Function.Injective (reesAlgebra.baseChangeHom I S)) :
    IsPullback (affineBlowupBaseChangeHom I S ≫ pullback.fst _ _)
      (Proj.toSpecCoeff (grade (I.map (algebraMap R S)))) (Proj.toSpecCoeff (grade I))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  have := isIso_affineBlowupBaseChangeHom_of_injective I S hinj
  refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (affineBlowupBaseChangeHom I S)) rfl
    (affineBlowupBaseChangeHom_snd I S)
  rw [← affineBlowupBaseChangeHom_snd, Category.assoc, Category.assoc, pullback.condition]

/-- **The blowup of `Spec S` along `V(IS)` is the base change of the blowup of `Spec R` along
`V(I)`**, for flat `S`: the square formed by the projection of the comparison to `Proj R[It]`
and the structure morphisms of the two blowups over `Spec S ⟶ Spec R` is cartesian. -/
theorem isPullback_affineBlowup_of_flat [Module.Flat R S] :
    IsPullback (affineBlowupBaseChangeHom I S ≫ pullback.fst _ _)
      (Proj.toSpecCoeff (grade (I.map (algebraMap R S)))) (Proj.toSpecCoeff (grade I))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  isPullback_affineBlowup_of_injective I S (reesAlgebra.baseChangeHom_injective I S)

section ClosedPoint

open IsLocalRing
open scoped TensorProduct

variable {A L : Type u} [CommRing A] [IsLocalRing A] [Field L] [Algebra A L]
  [IsLocalHom (algebraMap A L)]

/-- Let `I = (a, b)` with `b² ∈ a I`, so that the chart `Spec A[I/a]` is the whole blowup of
`Spec A` along `V(I)`. If the closed fibre `κ ⊗[A] A[I/a]` is a finite étale `κ`-algebra, then the
base change of the blowup along a field-valued point of the closed point of `Spec A` is finite
étale, of the same rank. -/
theorem etale_isFinite_finrank_of_isPullback_toSpecCoeff {I : Ideal A} {a b : A}
    (hI : I = Ideal.span {a, b}) (hb : b ^ 2 ∈ Ideal.span {a} * I)
    [Algebra.Etale (ResidueField A) (ResidueField A ⊗[A] I.affineBlowup a (Localization.Away a))]
    [Module.Finite (ResidueField A) (ResidueField A ⊗[A] I.affineBlowup a (Localization.Away a))]
    {P : Scheme.{u}} {fst : P ⟶ Proj (grade I)} {snd : P ⟶ Spec (.of L)}
    (h : IsPullback fst snd (Proj.toSpecCoeff (grade I))
      (Spec.map (CommRingCat.ofHom (algebraMap A L)))) :
    Etale snd ∧ IsFinite snd ∧ ∀ y, snd.finrank y = Module.finrank (ResidueField A)
      (ResidueField A ⊗[A] I.affineBlowup a (Localization.Away a)) := by
  have ha : a ∈ I := hI ▸ Ideal.subset_span (Set.mem_insert _ _)
  have := isIso_affineBlowupι_of_sq_mem (Localization.Away a) ha hI.symm hb
  refine etale_isFinite_finrank_of_isPullback_SpecMap (fst := fst ≫ inv (affineBlowupι _ ha)) ?_
  refine h.of_iso (Iso.refl _) (asIso (affineBlowupι _ ha)).symm (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) ?_ (by simp)
  simp

end ClosedPoint

end TauCeti.AlgebraicGeometry
