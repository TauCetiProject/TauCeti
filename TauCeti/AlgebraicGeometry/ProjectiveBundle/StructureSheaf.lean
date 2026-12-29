/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Algebra.RegularFunctions
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Pushforward
import TauCeti.AlgebraicGeometry.ProjectiveBundle.TwistingSheaf
import TauCeti.CategoryTheory.Monoidal.Mon.Unit

/-!
# The canonical structure sheaf map for a projective bundle

For a vector bundle of everywhere positive rank the canonical map
`𝒪_S ⟶ π_* 𝒪` is an isomorphism. This map starts the sequence of connecting
morphisms in the projective bundle Koszul complex. Without the condition on the rank it is an
epimorphism.

The degree-zero symmetric-power formula supplies an isomorphism of the underlying
modules. The unit of the algebra of regular functions is then an isomorphism by
`CategoryTheory.Iso.isIso_monObj_one`.

The degree-zero isomorphism of modules is adapted from Richard Eager's unpublished
Lean formalization of Grassmannians.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry

variable {S : Scheme.{u}}

/-- For a finite locally free sheaf of everywhere positive, possibly varying rank, the
canonical map `𝒪_S ⟶ π_* 𝒪` is an isomorphism of `𝒪_S`-modules. -/
theorem isIso_unitToPushforwardObjUnit_projection (E : FiniteLocallyFreeSheaf S)
    (hE : ∀ x, E.rank x ≠ 0) :
    IsIso (_root_.SheafOfModules.unitToPushforwardObjUnit
      (projection S E.obj).toRingCatSheafHom) := by
  rw [← (projection S E.obj).pushforwardStructureAlgebra_one]
  refine Iso.isIso_monObj_one
    (M := (projection S E.obj).pushforwardStructureAlgebra.X) ?_
  rw [Scheme.Hom.pushforwardStructureAlgebra_X]
  have : IsIso (symmetricPowerToTwistingSheaf S E.obj (Nat.cast_zero (R := ℤ))) :=
    (isIso_symmetricPowerToTwistingSheaf_iff E Nat.cast_zero).mpr (fun _ ↦ hE)
  exact eqToIso (TauCeti.SheafOfModules.tensorUnit_eq S.sheaf) ≪≫
    ((_root_.SheafOfModules.symmetricPowerZeroIso S.sheaf).app E.obj).symm ≪≫
    asIso (symmetricPowerToTwistingSheaf S E.obj Nat.cast_zero) ≪≫
    (pushforward (projection S E.obj)).mapIso
      ((unitIsoTwistingSheafZero S E.obj).symm ≪≫
        eqToIso (TauCeti.SheafOfModules.tensorUnit_eq (projectiveBundle S E.obj).sheaf).symm)

/-- For a finite locally free sheaf, whose rank may be zero at some points, the canonical map
`𝒪_S ⟶ π_* 𝒪` is an epimorphism of `𝒪_S`-modules. -/
theorem epi_unitToPushforwardObjUnit_projection (E : FiniteLocallyFreeSheaf S) :
    @Epi S.Modules _ (𝟙_ S.Modules)
      ((Scheme.Modules.pushforward (projection S E.obj)).obj
        (𝟙_ (projectiveBundle S E.obj).Modules))
      (_root_.SheafOfModules.unitToPushforwardObjUnit
        (projection S E.obj).toRingCatSheafHom) := by
  -- An epimorphism of modules `𝒪_S ⟶ π_* 𝒪` is given by the degree-zero symmetric-power formula.
  let ψ : 𝟙_ S.Modules ⟶ (Scheme.Modules.pushforward (projection S E.obj)).obj (𝟙_ _) :=
    ((_root_.SheafOfModules.symmetricPowerZeroIso S.sheaf).app E.obj).inv ≫
      symmetricPowerToTwistingSheaf S E.obj (Nat.cast_zero (R := ℤ)) ≫
        (Scheme.Modules.pushforward (projection S E.obj)).map
          (tensorUnitIsoTwistingSheafZero S E.obj).inv.hom
  have hψ : Epi ψ := epi_comp' (Iso.isIso_inv
    ((_root_.SheafOfModules.symmetricPowerZeroIso S.sheaf).app E.obj)).epi_of_iso
      (epi_comp' (epi_symmetricPowerToTwistingSheaf E Nat.cast_zero) inferInstance)
  refine Scheme.Modules.Hom.epi_of_surjective_on_affineOpens _ fun U hU ↦ ?_
  -- On sections over `U`, the canonical map is the structure map of a `Γ(S, U)`-algebra.
  let _ : Algebra Γ(S, U) Γ(projectiveBundle S E.obj, projection S E.obj ⁻¹ᵁ U) :=
    ((projection S E.obj).app U).hom.toAlgebra
  let φ : Γ(S, U) →ₗ[Γ(S, U)] Γ(projectiveBundle S E.obj, projection S E.obj ⁻¹ᵁ U) :=
    (Scheme.Modules.pushforwardUnitSectionsLinearEquiv (projection S E.obj) U).toLinearMap ∘ₗ
      ψ.appₗ U
  have hφ : Function.Surjective φ :=
    (Scheme.Modules.pushforwardUnitSectionsLinearEquiv (projection S E.obj) U).surjective.comp
      (ψ.appₗ_surjective_of_epi_of_isAffineOpen U hU)
  intro y
  obtain ⟨a, ha⟩ := surjective_algebraMap_of_linearMap φ hφ
    (Scheme.Modules.pushforwardUnitSectionsLinearEquiv (projection S E.obj) U y)
  rw [RingHom.algebraMap_toAlgebra, Scheme.Modules.pushforwardUnitSectionsLinearEquiv_apply] at ha
  -- The map of `toRingCatSheafHom` on sections over `U` is `(projection S E.obj).app U` by
  -- definition.
  exact ⟨a, (_root_.SheafOfModules.unitToPushforwardObjUnit_val_app_apply
    (projection S E.obj).toRingCatSheafHom a).trans ha⟩

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
