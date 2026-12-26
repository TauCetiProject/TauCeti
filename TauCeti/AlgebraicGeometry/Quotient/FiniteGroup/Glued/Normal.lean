/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic
public import TauCeti.AlgebraicGeometry.Quotient.Normal
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# Normality of glued finite group quotients

On an invariant affine open of a locally Noetherian normal scheme, Serre's criterion gives
integral closedness in the total ring of fractions, even when the open has several components.
The invariant spectrum is therefore normal. These spectra cover the glued scheme.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace TauCeti.InvariantQuotient

universe u v

variable {X : Scheme.{u}} {G : Type v} [Group G] [Finite G]

/-- The glued quotient of a locally Noetherian normal scheme by a finite group is normal.
Only the charts of the quotient need to cover, so no cover hypothesis on X is required. -/
instance isNormalScheme_quotient (σ : G →* Aut X) [IsLocallyNoetherian X] [IsNormalScheme X] :
    IsNormalScheme (quotient σ) := by
  refine IsNormalScheme.of_forall_exists_isOpenImmersion fun y ↦ ?_
  obtain ⟨U, z, rfl⟩ := chartι_jointly_surjective y
  refine ⟨_, chartι σ U, inferInstance, ?_, z, rfl⟩
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  let A := Γ(X, U.val)
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U.val, U.property.1⟩
  have hA := (isNormalScheme_Spec_iff_forall_localization A).mp
    (isNormalScheme_iff_forall_affineOpens.mp ‹IsNormalScheme X› ⟨U.val, U.property.1⟩)
  obtain ⟨hR, hS⟩ :=
    forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.mp hA
  have : IsIntegrallyClosed A :=
    isIntegrallyClosed_of_satisfiesSerreR_one_of_satisfiesSerreS_two hR hS
  exact AffineInvariantQuotient.isNormalScheme_quotient A G

end TauCeti.InvariantQuotient
