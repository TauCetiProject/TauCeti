/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Restriction
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Endofunctor

/-!
# Exterior powers of quasi-coherent modules

The exterior powers of a quasi-coherent module sheaf on an arbitrary scheme are quasi-coherent,
with no finiteness or flatness assumptions
(`AlgebraicGeometry.Scheme.Modules.isQuasicoherent_exteriorPower`). Over a spectrum this is
the isomorphism `⋀ⁿ M~ ≅ (⋀ⁿ M)~` (`TauCeti.AlgebraicGeometry.tildeExteriorPowerIso`), and the
general case follows because exterior powers commute with restriction along open immersions
(`AlgebraicGeometry.Scheme.Modules.isQuasicoherent_obj_of_restrictFunctorIso`).

## Main results

* `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_exteriorPower`: exterior powers of
  quasi-coherent modules are quasi-coherent.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- **Exterior powers of quasi-coherent sheaves are quasi-coherent**, on an arbitrary scheme and
without finiteness or flatness assumptions. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.isQuasicoherent_exteriorPower
    {X : Scheme.{u}} (n : ℕ) (M : X.Modules) [M.IsQuasicoherent] :
    ((SheafOfModules.exteriorPower X.sheaf n).obj M : X.Modules).IsQuasicoherent :=
  Scheme.Modules.isQuasicoherent_obj_of_restrictFunctorIso.{u}
    (fun X ↦ SheafOfModules.exteriorPower X.sheaf n) (fun f ↦ restrictExteriorPowerIso f n)
    (fun {R} M ↦ (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
      (tildeExteriorPowerIso n M) inferInstance) M

end TauCeti.AlgebraicGeometry
