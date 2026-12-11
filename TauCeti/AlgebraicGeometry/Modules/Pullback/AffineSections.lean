/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange

/-!
# The scalar extension equivalence for pullback sections on affine opens

For a morphism of schemes and affine opens on the source and target, with the source open
contained in the inverse image of the target open, the sections of a pulled-back quasi-coherent
module are obtained by extending scalars. The equivalence implements
`Scheme.Hom.isBaseChange_pullbackSectionsLE` with the canonical coordinate-ring map and is
natural in the coefficient module.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

universe u

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (N : X.Modules) [N.IsQuasicoherent]
  (U : X.affineOpens) (V : Y.affineOpens) (hVU : (V : Y.Opens) ≤ g ⁻¹ᵁ U)

/-- If an affine open of the source lies over an affine open of the target, the sections of a
pulled-back quasi-coherent sheaf there are obtained by extending scalars along the map of
coordinate rings. -/
noncomputable def pullbackSectionsLEEquiv :
    let : Algebra Γ(X, U) Γ(Y, V) := (g.appLE U V hVU).hom.toAlgebra
    Γ(Y, V) ⊗[Γ(X, U)] ((sectionsFunctor (U : X.Opens)).obj N) ≃ₗ[Γ(Y, V)]
      ((sectionsFunctor (V : Y.Opens)).obj ((pullback g).obj N)) :=
  letI : Algebra Γ(X, U) Γ(Y, V) := (g.appLE U V hVU).hom.toAlgebra
  letI : Module Γ(X, U) Γ((pullback g).obj N, V) :=
    Module.compHom _ (algebraMap Γ(X, U) Γ(Y, V))
  letI : IsScalarTower Γ(X, U) Γ(Y, V) Γ((pullback g).obj N, V) :=
    IsScalarTower.of_compHom _ _ _
  (g.isBaseChange_pullbackSectionsLE N U.property V.property hVU (fun _ ↦ rfl)
    { toFun := g.pullbackSectionsLE N U V hVU
      map_add' := map_add _
      map_smul' := (g.pullbackSectionsLE N U V hVU).map_smulₛₗ }
    (fun _ ↦ rfl)).equiv

/-- The affine scalar extension comparison sends a pure tensor to a scalar multiple of the
pulled-back section. -/
@[simp]
theorem pullbackSectionsLEEquiv_tmul
    (r : Γ(Y, V)) (s : (sectionsFunctor (U : X.Opens)).obj N) :
    let : Algebra Γ(X, U) Γ(Y, V) := (g.appLE U V hVU).hom.toAlgebra
    g.pullbackSectionsLEEquiv N U V hVU (r ⊗ₜ s) = r • g.pullbackSectionsLE N U V hVU s :=
  (rfl)

/-- Under the affine scalar extension comparison, a pullback map on sections is extension of
scalars of the original map. -/
theorem pullbackSectionsLEEquiv_naturality {M : X.Modules} [M.IsQuasicoherent] (f : N ⟶ M) :
    let : Algebra Γ(X, U) Γ(Y, V) := (g.appLE U V hVU).hom.toAlgebra
    ((sectionsFunctor (V : Y.Opens)).map ((pullback g).map f)).hom.comp
        (g.pullbackSectionsLEEquiv N U V hVU).toLinearMap =
      (g.pullbackSectionsLEEquiv M U V hVU).toLinearMap.comp
        (((sectionsFunctor (U : X.Opens)).map f).hom.baseChange Γ(Y, V)) := by
  intro _
  let : Module Γ(X, U) ((sectionsFunctor (V : Y.Opens)).obj ((pullback g).obj M)) :=
    Module.compHom _ (algebraMap Γ(X, U) Γ(Y, V))
  let : IsScalarTower Γ(X, U) Γ(Y, V)
      ((sectionsFunctor (V : Y.Opens)).obj ((pullback g).obj M)) :=
    IsScalarTower.of_compHom _ _ _
  apply TensorProduct.AlgebraTensorModule.ext
  intro r s
  have hl := g.pullbackSectionsLEEquiv_tmul N U V hVU r s
  have hr := g.pullbackSectionsLEEquiv_tmul M U V hVU r
    (((sectionsFunctor (U : X.Opens)).map f).hom s)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul]
  exact (congrArg (((sectionsFunctor (V : Y.Opens)).map ((pullback g).map f)).hom) hl).trans
    ((((sectionsFunctor (V : Y.Opens)).map ((pullback g).map f)).hom.map_smul r _).trans
      ((congrArg (r • ·) (g.pullbackSectionsLE_naturality N U V hVU f s)).trans hr.symm))

end AlgebraicGeometry.Scheme.Hom
