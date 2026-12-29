/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic

/-!
# Reducedness of glued finite group quotients

The glued quotient of a reduced scheme by a finite group is reduced
(`TauCeti.InvariantQuotient.isReduced_quotient`). No invariant affine cover of the source is
required, since the invariant spectra always cover the glued scheme.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.InvariantQuotient

universe u v

variable {X : Scheme.{u}} {G : Type v} [Group G] [Finite G]

/-- The glued quotient of a reduced scheme by a finite group is reduced. -/
instance isReduced_quotient (σ : G →* Aut X) [IsReduced X] : IsReduced (quotient σ) := by
  refine @isReduced_of_isReduced_stalk _ fun y ↦ ?_
  obtain ⟨U, z, rfl⟩ := chartι_jointly_surjective y
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  have : _root_.IsReduced (_root_.FixedPoints.subring Γ(X, U.val) G) :=
    isReduced_of_injective _ (_root_.FixedPoints.subring Γ(X, U.val) G).subtype_injective
  have : IsReduced ((chartDiagram σ).obj U) :=
    inferInstanceAs (IsReduced (Spec (.of (_root_.FixedPoints.subring Γ(X, U.val) G))))
  exact isReduced_of_injective ((chartι σ U).stalkMap z).hom
    (asIso ((chartι σ U).stalkMap z)).commRingCatIsoToRingEquiv.injective

end TauCeti.InvariantQuotient
