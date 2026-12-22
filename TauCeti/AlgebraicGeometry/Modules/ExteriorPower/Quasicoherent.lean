/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Restriction
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Restriction
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

/-!
# Exterior powers of quasi-coherent modules

The exterior powers of a quasi-coherent module sheaf on an arbitrary scheme are quasi-coherent,
with no finiteness or flatness assumptions
(`AlgebraicGeometry.Scheme.Modules.isQuasicoherent_exteriorPower`). Over a spectrum this is
the isomorphism `⋀ⁿ M~ ≅ (⋀ⁿ M)~` (`TauCeti.AlgebraicGeometry.tildeExteriorPowerIso`), and the
general case follows because exterior powers commute with restriction to affine opens.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_exteriorPower`: exterior powers of
  quasi-coherent modules are quasi-coherent.

The proof is the one for symmetric powers in
`TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Quasicoherent`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- Exterior powers of quasi-coherent modules on a spectrum are quasi-coherent. -/
private theorem isQuasicoherent_exteriorPower_spec {R : CommRingCat.{u}} (n : ℕ)
    (M : (Spec R).Modules) [M.IsQuasicoherent] :
    ((SheafOfModules.exteriorPower (Spec R).sheaf n).obj M).IsQuasicoherent := by
  let eΓ := @asIso _ _ _ _ M.fromTildeΓ
    (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := R) M)
  let e := tildeExteriorPowerIso n ((moduleSpecΓFunctor (R := R)).obj M) ≪≫
    (SheafOfModules.exteriorPower (Spec R).sheaf n).mapIso eΓ
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso e inferInstance

private theorem isQuasicoherent_exteriorPower_affine {X : Scheme.{u}} [IsAffine X]
    (n : ℕ) (M : X.Modules) [M.IsQuasicoherent] :
    ((SheafOfModules.exteriorPower X.sheaf n).obj M).IsQuasicoherent := by
  have : (Scheme.Modules.restrict ((SheafOfModules.exteriorPower X.sheaf n).obj M)
      X.isoSpec.inv).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec Γ(X, ⊤)).ringCatSheaf).prop_of_iso
      ((restrictExteriorPowerIso X.isoSpec.inv n).app M)
      (isQuasicoherent_exteriorPower_spec n (M.restrict X.isoSpec.inv))
  exact (Scheme.Modules.isQuasicoherent_restrict_iff_of_isIso _ X.isoSpec.inv).1 this

/-- **Exterior powers of quasi-coherent sheaves are quasi-coherent**, on an arbitrary scheme and
without finiteness or flatness assumptions. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.isQuasicoherent_exteriorPower
    {X : Scheme.{u}} (n : ℕ) (M : X.Modules) [M.IsQuasicoherent] :
    ((SheafOfModules.exteriorPower X.sheaf n).obj M : X.Modules).IsQuasicoherent := by
  refine (Scheme.Modules.isQuasicoherent_iff_forall_affineOpens _).2 fun U ↦ ?_
  have : IsAffine U.val.toScheme := U.property
  exact (SheafOfModules.isQuasicoherent U.val.toScheme.ringCatSheaf).prop_of_iso
    ((restrictExteriorPowerIso U.val.ι n).app M)
    (isQuasicoherent_exteriorPower_affine n (M.restrict U.val.ι))

end TauCeti.AlgebraicGeometry
