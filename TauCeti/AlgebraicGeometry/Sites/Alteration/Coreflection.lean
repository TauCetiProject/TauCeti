/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.DominantPart
public import TauCeti.AlgebraicGeometry.Sites.Alteration.Basic

/-!
# Alteration objects from the maximally dominating part

A finite-type scheme over a locally noetherian base with finite generic fibres gives an
alteration object by taking its reduced generic-fibre closure. This removes its vertical
components and nilpotents; properness and surjectivity are not required.

## References

* F. Orgogozo, *Topologies adaptées à l'uniformisation locale*, Exposé II,
  Proposition 1.2.5, in *Travaux de Gabber*, Astérisque **363–364** (2014).
-/

public section

universe u

namespace AlgebraicGeometry.Scheme.FiniteType

variable {S : Scheme.{u}} [IsLocallyNoetherian S]

/-- A finite-type scheme with finite generic fibres gives an alteration object by discarding
its vertical components and nilpotents. Properness and surjectivity are not required. -/
noncomputable abbrev dominantPartAlt (X : S.FiniteType)
    (hX : X.hom.IsFiniteOverGenericPoints) : S.Alt :=
  Alt.mk X.hom.dominantPartHom
    ((reducedMaximallyDominatingProperty_iff S _).mp X.dominantPart.property).2
    (X.hom.isFiniteOverGenericPoints_dominantPartHom hX)

/-- The underlying scheme of the alteration object is the reduced generic-fibre closure. -/
@[simp]
lemma dominantPartAlt_left (X : S.FiniteType) (hX : X.hom.IsFiniteOverGenericPoints) :
    (X.dominantPartAlt hX).left = X.hom.dominantPart := (rfl)

/-- The alteration object retains the structure map of the maximally dominating part. -/
@[simp]
lemma dominantPartAlt_hom (X : S.FiniteType) (hX : X.hom.IsFiniteOverGenericPoints) :
    (X.dominantPartAlt hX).hom = X.hom.dominantPartHom := (rfl)

end AlgebraicGeometry.Scheme.FiniteType
