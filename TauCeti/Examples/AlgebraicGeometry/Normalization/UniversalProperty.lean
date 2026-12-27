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
example [QuasiCompact Y.fromGenericPointScheme.normalization.fromGenericPointScheme] :
    Y.isMaximallyDominating_fromNormalization_fromGenericPointScheme.normalizationLift = 𝟙 _ := by
  have h := Y.isMaximallyDominating_fromNormalization_fromGenericPointScheme
  refine Scheme.hom_ext_fromNormalization_fromGenericPointScheme ?_ ?_
  · rw [h.normalizationLift_fromNormalization, Category.id_comp]
  · rwa [h.normalizationLift_fromNormalization]

-- **Check.** Normalization commutes with smooth morphisms to a scheme `X` locally of finite type
-- over a field.
example (k : Type u) [Field k] {X X' : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian X']
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (c : X' ⟶ X) [Smooth c] :
    IsPullback c.isMaximallyDominating_of_flat.normalizationMap
      X'.fromGenericPointScheme.fromNormalization X.fromGenericPointScheme.fromNormalization c := by
  let η := X.fromGenericPointScheme.fromNormalization
  have : IsFinite η := X.isFinite_fromNormalization_fromGenericPointScheme_of_locallyOfFiniteType p
  have : IsNormalScheme (pullback η c) := .of_smooth (pullback.fst η c)
  have : IsLocallyNoetherian (pullback η c) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd η c)
  exact c.isMaximallyDominating_of_flat.isPullback_normalizationMap

end TauCeti.NormalizationExample
