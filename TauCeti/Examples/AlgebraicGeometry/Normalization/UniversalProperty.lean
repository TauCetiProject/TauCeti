/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Normalization.UniversalProperty
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Normal

/-!
# Checks for the universal property of normalization

* The only endomorphism of the normalization over the scheme is the identity, also when the scheme
  is not reduced.
* The lift of the normalization morphism to the normalization is the identity.
* Normalization commutes with smooth morphisms to a scheme locally of finite type over a field.
* A scheme which is integral over `J` and through which `f : X ⟶ J` factors need not be the relative
  normalization of `J` in `X`: a disjoint copy of `J` can be added
  (`TauCeti.NormalizationExample.not_isIso_normalizationDesc_coprod_inl`).
-/

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.NormalizationExample

variable (Y : Scheme.{u}) [QuasiCompact Y.fromGenericPointScheme]

-- **Check.** The only endomorphism of the normalization over `Y` is the identity.
example (l : Y.fromGenericPointScheme.normalization ⟶ Y.fromGenericPointScheme.normalization)
    (hl : l ≫ Y.fromGenericPointScheme.fromNormalization =
      Y.fromGenericPointScheme.fromNormalization) : l = 𝟙 _ :=
  Scheme.hom_ext_fromNormalization_fromGenericPointScheme (hl.trans (Category.id_comp _).symm)
    (hl.symm ▸ Y.isMaximallyDominating_fromNormalization_fromGenericPointScheme)

-- **Check.** The lift of the normalization morphism to the normalization is the identity.
example : Y.isMaximallyDominating_fromNormalization_fromGenericPointScheme.normalizationLift =
    𝟙 _ := by
  simp

-- **Check.** Normalization commutes with smooth morphisms to a scheme `X` locally of finite type
-- over a field.
example (k : Type u) [Field k] {X X' : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian X']
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (c : X' ⟶ X) [Smooth c] :
    IsPullback c.isMaximallyDominating_of_flat.normalizationMap
      X'.fromGenericPointScheme.fromNormalization X.fromGenericPointScheme.fromNormalization c := by
  let η := X.fromGenericPointScheme.fromNormalization
  have : IsFinite η := X.isFinite_fromNormalization_fromGenericPointScheme_of_locallyOfFiniteType p
  have : IsNormalScheme (pullback η c) := .of_smooth (pullback.fst η c)
  exact c.isPullback_normalizationMap_of_flat

/-- The disjoint union of the normalization with a copy of `J` is integral over `J`, and `f` factors
through it, but the morphism from the normalization is not an isomorphism. -/
theorem not_isIso_normalizationDesc_coprod_inl {X J : Scheme.{u}} (f : X ⟶ J) [QuasiCompact f]
    [QuasiSeparated f] [Nonempty J] :
    ¬ IsIso (f.normalizationDesc (f.toNormalization ≫ coprod.inl)
      (coprod.desc f.fromNormalization (𝟙 J)) (by simp)) := by
  have h : f.normalizationDesc (f.toNormalization ≫ coprod.inl)
      (coprod.desc f.fromNormalization (𝟙 J)) (by simp) = coprod.inl :=
    Scheme.Hom.normalization.hom_ext f _ _ (coprod.desc f.fromNormalization (𝟙 J))
      (by simp) (by simp) (by simp)
  rw [h]
  intro _
  obtain ⟨y⟩ := ‹Nonempty J›
  obtain ⟨x, hx⟩ := (coprod.inl : f.normalization ⟶ f.normalization ⨿ J).surjective
    ((coprod.inr : J ⟶ f.normalization ⨿ J) y)
  exact inl_ne_inr _ _ x y hx

end TauCeti.NormalizationExample
