/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Locus
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.LocallyConstant

/-!
# Degree decomposition of the Picard scheme

The Picard scheme of a proper smooth family of curves over a locally Noetherian base
decomposes into clopen degree loci. Each locus represents its degree component, and the
zero locus represents the degree-zero Picard fppf sheaf for geometrically connected fibres.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [IsLocallyNoetherian S] [HasPicardScheme f]

/-- The degree of the universal relative Picard section is locally constant. -/
theorem isLocallyConstant_picardSchemeDegree :
    IsLocallyConstant (picardSchemeDegree f) := by
  rw [picardSchemeDegree_eq]
  have := SmoothOfRelativeDimension.smooth 1 f
  exact isLocallyConstant_relativePicardFppfSheafDegree f
    ((picardSchemeRepresentableBy f).homEquiv (𝟙 _))

/-- For a proper smooth family of curves over a locally Noetherian base with a Picard scheme,
every degree component is representable. -/
instance (d : ℤ) : HasPicardComponent f d :=
  hasPicardComponent_of_isLocallyConstant f d (isLocallyConstant_picardSchemeDegree f)

end

end TauCeti.AlgebraicGeometry
