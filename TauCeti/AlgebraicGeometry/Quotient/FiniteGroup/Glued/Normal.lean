/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.RingTheory.Invariant.Normal.Finite

/-!
# Normality of glued finite group quotients

The glued quotient of a normal scheme by a finite group is normal
(`TauCeti.InvariantQuotient.isNormalScheme_quotient`). No invariant affine cover of the
source is required, since the invariant spectra always cover the glued scheme.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace TauCeti.InvariantQuotient

universe u v

variable {X : Scheme.{u}} {G : Type v} [Group G] [Finite G]

/-- The glued quotient of a normal scheme by a finite group is normal.
Only the charts of the quotient need to cover, so no cover hypothesis on X is required. -/
instance isNormalScheme_quotient (σ : G →* Aut X) [IsNormalScheme X] :
    IsNormalScheme (quotient σ) := by
  refine IsNormalScheme.of_forall_exists_isOpenImmersion fun y ↦ ?_
  obtain ⟨U, z, rfl⟩ := chartι_jointly_surjective y
  refine ⟨_, chartι σ U, inferInstance, ?_, z, rfl⟩
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  let A := Γ(X, U.val)
  have hA := (isNormalScheme_Spec_iff_forall_localization A).mp
    (isNormalScheme_iff_forall_affineOpens.mp ‹IsNormalScheme X› ⟨U.val, U.property.1⟩)
  exact (isNormalScheme_Spec_iff_forall_localization (.of (_root_.FixedPoints.subring A G))).mpr
    (FixedPoints.forall_isDomain_and_isIntegrallyClosed_subring_of_finite A G hA)

end TauCeti.InvariantQuotient
