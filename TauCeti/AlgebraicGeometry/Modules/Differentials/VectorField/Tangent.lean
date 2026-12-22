/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.VectorField
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Global vector fields as sections of the relative tangent sheaf

A section of the dual of the sheaf of relative differentials determines a derivation of the
structure sheaf by evaluation on universal differentials. Over the base ring this identifies
the global sections of the tangent sheaf with the module of global vector fields.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace AlgebraicGeometry.Scheme

universe u

variable {k : Type u} [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The relative tangent sheaf is the sheaf of linear functionals on relative differentials. -/
abbrev relativeTangentSheaf (X : Scheme.{u}) (k : Type u) [CommRing k]
    [X.Over (Spec (.of k))] : X.Modules :=
  (ihom (X.relativeDifferentials k)).obj (𝟙_ X.Modules)

namespace VectorField

private def sectionsDualEquiv :
    Γ(X.relativeTangentSheaf k, ⊤) ≃ X.VectorField k :=
  ((X.relativeTangentSheaf k).unitHomEquivTop.symm.trans
    (curryHomEquiv' (C := X.Modules)).symm).trans
    (X.relativeDifferentialsHomEquiv k (𝟙_ X.Modules))

private theorem sectionsDualEquiv_app (s : Γ(X.relativeTangentSheaf k, ⊤))
    (U : X.Opens) (a : Γ(X, U)) :
    (sectionsDualEquiv s).app U a =
      ((X.relativeDifferentials k).ihomObjEquiv (𝟙_ X.Modules) ⊤ s).val.app (op (Over.mk U.leTop))
        ((X.universalDerivation k).d a) := by
  let M := X.relativeDifferentials k
  let u : 𝟙_ X.Modules ⟶ (ihom M).obj (𝟙_ X.Modules) :=
    (X.relativeTangentSheaf k).unitHomEquivTop.symm s
  let ev := (ihom.ev M).app (𝟙_ X.Modules)
  let m : Γ(M, U) := (X.universalDerivation k).d a
  have he : uncurry' (C := X.Modules) u = tensorWithSection M s ≫ ev :=
    calc
      _ = (ρ_ M).inv ≫ uncurry u := rfl
      _ = (ρ_ M).inv ≫ (M ◁ u) ≫ ev := congrArg ((ρ_ M).inv ≫ ·) (uncurry_eq u)
      _ = ((ρ_ M).inv ≫ M ◁ u) ≫ ev := (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ ev) (tensorWithSection_def M s).symm
  simp only [sectionsDualEquiv, Equiv.trans_apply, Scheme.relativeDifferentialsHomEquiv_apply,
    app_apply]
  -- The postcomposition of the universal derivation applies the uncurried map on each open.
  change (uncurry' (C := X.Modules) u).app U m = _
  calc
    _ = (tensorWithSection M s ≫ ev).app U m :=
      congrArg (fun f : M ⟶ 𝟙_ X.Modules ↦ f.app U m) he
    _ = ev.app U ((tensorWithSection M s).app U m) :=
      ConcreteCategory.congr_hom (Scheme.Modules.Hom.comp_app (tensorWithSection M s) ev (U := U)) m
    _ = ev.app U (tmulRight M (((ihom M).obj (𝟙_ X.Modules)).presheaf.map U.leTop.op s) m) :=
      congrArg (ev.app U) (tensorWithSection_app_apply M s U m)
    _ = _ := by
      rw [tmulRight_apply]
      refine (SheafOfModules.ihom_ev_app_tmul M (𝟙_ X.Modules) U _ _).trans ?_
      exact SheafOfModules.ihomObjEquiv_map_app M (𝟙_ X.Modules) s U.leTop (𝟙 U) m

attribute [local instance] Scheme.algebraOfOver

/-- A global section of the dual of the sheaf of relative differentials gives a vector field
by evaluation on the universal differential of each local function. -/
def sectionsDualLinearEquiv :
    Γ(X.relativeTangentSheaf k, ⊤) ≃ₗ[k] X.VectorField k where
  toEquiv := sectionsDualEquiv
  map_add' s t := by
    apply VectorField.ext
    intro U
    apply Derivation.ext
    intro a
    simp only [Equiv.toFun_as_coe, app_add, add_apply, sectionsDualEquiv_app]
    exact SheafOfModules.ihomObjEquiv_add_app (X.relativeDifferentials k) (𝟙_ X.Modules)
      ⊤ s t U.leTop _
  map_smul' c s := by
    apply VectorField.ext
    intro U
    apply Derivation.ext
    intro a
    simp only [Equiv.toFun_as_coe, RingHom.id_apply, app_smul, _root_.smul_apply,
      sectionsDualEquiv_app]
    rw [base_smul_globalSections_eq_baseRingToStructurePresheaf_smul]
    let value : Γ(X, U) :=
      ((X.relativeDifferentials k).ihomObjEquiv (𝟙_ X.Modules) ⊤ s).val.app
        (op (Over.mk U.leTop)) ((X.universalDerivation k).d a)
    refine (SheafOfModules.ihomObjEquiv_smul_app (X.relativeDifferentials k) (𝟙_ X.Modules)
      ⊤ _ s U.leTop _).trans ?_
    exact congrArg (fun r : Γ(X, U) ↦ r • value)
      (Scheme.presheaf_map_algebraMap (k := k) U.leTop c)

/-- The vector field corresponding to a global dual section acts on a local function by
applying the restricted section to its universal differential. -/
@[simp]
theorem sectionsDualLinearEquiv_app (s : Γ(X.relativeTangentSheaf k, ⊤))
    (U : X.Opens) (a : Γ(X, U)) :
    (sectionsDualLinearEquiv s).app U a =
      ((X.relativeDifferentials k).ihomObjEquiv (𝟙_ X.Modules) ⊤ s).val.app (op (Over.mk U.leTop))
        ((X.universalDerivation k).d a) :=
  sectionsDualEquiv_app s U a

end VectorField

end AlgebraicGeometry.Scheme
