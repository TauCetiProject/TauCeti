/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import TauCeti.Algebra.Homology.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic
import TauCeti.Algebra.Homology.Monoidal.KFlat.ProjectionFormula

/-!
# Extension of scalars preserves K-flat complexes

For a homomorphism `f : R → S` of commutative rings, an `R`-module `X` and an `S`-module `N`, the
projection formula is the isomorphism `(S ⊗_R X) ⊗_S N ≅ X ⊗_R N` of `R`-modules
(`ModuleCat.extendScalarsTensorIso`), natural in both modules. Since restriction of scalars is
faithful and exact and preserves coproducts, it follows that degreewise extension of scalars
preserves K-flat complexes (`TauCeti.isKFlat_complexBaseChange_obj`).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct ChangeOfRings

universe u

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

namespace ModuleCat

/-- The `R`-linear equivalence `(S ⊗[R] X) ⊗[S] N ≃ X ⊗[R] N`, `(s ⊗ x) ⊗ n ↦ x ⊗ (s • n)`, where
`R` acts through `f`. -/
private def extendScalarsTensorLinearEquiv (X : ModuleCat.{u} R) (N : ModuleCat.{u} S) :
    (restrictScalars f).obj ((extendScalars f).obj X ⊗ N) ≃ₗ[R]
      (X ⊗ (restrictScalars f).obj N : ModuleCat R) :=
  letI := f.toAlgebra
  letI : Module R N := Module.compHom N f
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  (TensorProduct.comm S (S ⊗[R] X) N).restrictScalars R ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S N X).restrictScalars R ≪≫ₗ
      TensorProduct.comm R N X

/-- **Projection formula for modules.** For `f : R →+* S`, an `R`-module `X` and an `S`-module `N`,
there is an isomorphism `(S ⊗[R] X) ⊗[S] N ≅ X ⊗[R] N` of `R`-modules, natural in both, sending
`(s ⊗ x) ⊗ n` to `x ⊗ (s • n)`. -/
def extendScalarsTensorIso :
    (extendScalars.{u, u, u} f).prod (𝟭 (ModuleCat.{u} S)) ⋙ tensor _ ⋙ restrictScalars.{u} f ≅
      (𝟭 (ModuleCat.{u} R)).prod (restrictScalars.{u} f) ⋙ tensor _ :=
  (NatIso.ofComponents (fun X ↦ (extendScalarsTensorLinearEquiv f X.1 X.2).toModuleIso.symm)
    fun _ ↦ by apply MonoidalCategory.tensor_ext; intros; rfl).symm

/-- The inverse of `ModuleCat.extendScalarsTensorIso` sends `x ⊗ n` to `(1 ⊗ x) ⊗ n`. -/
@[simp]
theorem extendScalarsTensorIso_inv_app_tmul (X : ModuleCat.{u} R) (N : ModuleCat.{u} S) (x : X)
    (n : (restrictScalars f).obj N) :
    (Hom.hom : (X ⊗ (restrictScalars f).obj N ⟶
        (restrictScalars f).obj ((extendScalars f).obj X ⊗ N)) → _)
        ((extendScalarsTensorIso f).inv.app (X, N))
        (TensorProduct.tmul R (M := X) (N := (restrictScalars f).obj N) x n) =
      TensorProduct.tmul S (M := (extendScalars f).obj X) (N := N) ((1 : S) ⊗ₜ[R, f] x) n :=
  (rfl)

/-- The isomorphism `ModuleCat.extendScalarsTensorIso` sends `(s ⊗ x) ⊗ n` to `x ⊗ (s • n)`. -/
@[simp]
theorem extendScalarsTensorIso_hom_app_tmul (X : ModuleCat.{u} R) (N : ModuleCat.{u} S) (s : S)
    (x : X) (n : N) :
    (Hom.hom : ((restrictScalars f).obj ((extendScalars f).obj X ⊗ N) ⟶
        X ⊗ (restrictScalars f).obj N) → _) ((extendScalarsTensorIso f).hom.app (X, N))
        (TensorProduct.tmul S (M := (extendScalars f).obj X) (N := N) (s ⊗ₜ[R, f] x) n) =
      TensorProduct.tmul R (M := X) (N := (restrictScalars f).obj N) x (s • n) :=
  (rfl)

end ModuleCat

namespace TauCeti

/-- Degreewise extension of scalars along a homomorphism of commutative rings preserves K-flat
complexes. -/
instance isKFlat_complexBaseChange_obj (K : CochainComplex (ModuleCat.{u} R) ℤ) [K.IsKFlat] :
    ((complexBaseChange f).obj K).IsKFlat :=
  (ModuleCat.extendScalars f).isKFlat_mapHomologicalComplex_obj_of_projectionFormula
    (ModuleCat.restrictScalars f) (ModuleCat.extendScalarsTensorIso f) K

end TauCeti
