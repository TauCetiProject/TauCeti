/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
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

For a morphism `f : Y ⟶ X` and a quasi-coherent module `E` on `X`, the pullback of `⋀ᵏ E` taken as
a quasi-coherent sheaf is identified with `⋀ᵏ f^* E`
(`AlgebraicGeometry.Scheme.Hom.pullbackExteriorPowerQuasicoherentIso`).

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.pullbackExteriorPowerQuasicoherentIso f E k`: the identification
  `f^* ⋀ᵏ E ≅ ⋀ᵏ f^* E`, with the pullback of `⋀ᵏ E` taken as a quasi-coherent sheaf.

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

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory Modules TauCeti.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) [E.IsQuasicoherent] (k : ℕ)

/-- The identification of the pullback of `⋀ᵏ E`, as a quasi-coherent sheaf, with `⋀ᵏ f^* E`: the
identification with the pullback of the underlying module, followed by `f^* ⋀ᵏ E ≅ ⋀ᵏ f^* E`. -/
noncomputable def pullbackExteriorPowerQuasicoherentIso :
    Iso (C := Y.Modules)
      ((QuasicoherentSheaf.pullback f).obj ⟨(exteriorPower k).obj E, inferInstance⟩).obj
      ((exteriorPower k).obj ((Modules.pullback f).obj E)) :=
  ((QuasicoherentSheaf.pullbackCompιIso f).app ⟨(exteriorPower k).obj E, inferInstance⟩ :
      Iso (C := Y.Modules)
        ((QuasicoherentSheaf.pullback f).obj ⟨(exteriorPower k).obj E, inferInstance⟩).obj
        ((Modules.pullback f).obj ((exteriorPower k).obj E))) ≪≫
    E.pullbackExteriorPowerIso f k

/-- The identification `f.pullbackExteriorPowerQuasicoherentIso E k` is the identification of the
underlying module of the quasi-coherent pullback followed by `f^* ⋀ᵏ E ≅ ⋀ᵏ f^* E`. -/
theorem pullbackExteriorPowerQuasicoherentIso_hom :
    (f.pullbackExteriorPowerQuasicoherentIso E k).hom =
      (QuasicoherentSheaf.pullbackCompιIso f).hom.app ⟨(exteriorPower k).obj E, inferInstance⟩ ≫
        (E.pullbackExteriorPowerIso f k).hom :=
  (rfl)

/-- Read on the pullback of the underlying module, the identification
`f.pullbackExteriorPowerQuasicoherentIso E k` is `f^* ⋀ᵏ E ≅ ⋀ᵏ f^* E`. -/
@[reassoc]
theorem pullbackCompιIso_inv_app_pullbackExteriorPowerQuasicoherentIso_hom :
    ((QuasicoherentSheaf.pullbackCompιIso f).inv.app ⟨(exteriorPower k).obj E, inferInstance⟩ :
        (Modules.pullback f).obj ((exteriorPower k).obj E) ⟶
          ((QuasicoherentSheaf.pullback f).obj ⟨(exteriorPower k).obj E, inferInstance⟩).obj) ≫
        (f.pullbackExteriorPowerQuasicoherentIso E k).hom =
      (E.pullbackExteriorPowerIso f k).hom := by
  rw [pullbackExteriorPowerQuasicoherentIso_hom]
  -- `pullbackCompιIso` is an isomorphism of functors to `SheafOfModules Y.ringCatSheaf`, while the
  -- composite is formed in `Y.Modules`; the two categories agree only up to unfolding.
  erw [Iso.inv_hom_id_app_assoc]

/-- The identification `f.pullbackExteriorPowerQuasicoherentIso E k` is an epimorphism of
`𝒪_Y`-modules. Instance search does not find this from `Iso.isIso_hom`: the source of the
identification is stated as a sheaf of modules over `Y.ringCatSheaf`, which is `Y.Modules` only up
to unfolding. -/
theorem epi_pullbackExteriorPowerQuasicoherentIso_hom :
    Epi (C := Y.Modules) (f.pullbackExteriorPowerQuasicoherentIso E k).hom :=
  have := Iso.isIso_hom (C := Y.Modules) (f.pullbackExteriorPowerQuasicoherentIso E k)
  IsIso.epi_of_iso (C := Y.Modules) _

end AlgebraicGeometry.Scheme.Hom
