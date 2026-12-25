/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections

/-!
# Generators of the graded symmetric algebra over affine opens

Let `F` be a quasi-coherent sheaf on a scheme `X` and `U` an affine open. The comparison
`Sym Γ(F, U) ≅ ⨁ n, Γ(Symⁿ F, U)`
(`TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom`) sends the generator of
`Sym Γ(F, U)` attached to a section `m` of `F` to the image of `m` under the sheaf isomorphism
`F ≅ Sym¹ F` (`TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom_ι`). This rests on
the same statement for the single symmetric power `Sym¹`
(`AlgebraicGeometry.Scheme.Modules.symmetricPowerSectionsIso_one_hom_ι`).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]

/-- Over an affine open `U`, the comparison `Sym¹ Γ(M, U) ≅ Γ(Sym¹ M, U)` sends the generator
attached to a section `m` to the image of `m` under `M ≅ Sym¹ M`. -/
theorem symmetricPowerSectionsIso_one_hom_ι {U : X.Opens} (hU : IsAffineOpen U) (m : Γ(M, U)) :
    (M.symmetricPowerSectionsIso hU 1).hom
        ⟨SymmetricAlgebra.ι _ _ m, TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _ m⟩ =
      Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app M) U m := by
  let S₁ : X.Modules := (SheafOfModules.symmetricPower X.sheaf 1).obj M
  let e : S₁ ≅ M := (SheafOfModules.symmetricPowerOneIso X.sheaf).app M
  let x : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (.op U)).symmetricPower 1 :=
    ⟨SymmetricAlgebra.ι _ _ m, TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _ m⟩
  have h := congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := X.presheaf) α (.op U))
    (TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
      (R := X.ringCatSheaf) (M := M)
      ((PresheafOfModulesOfCommRing.symmetricPowerOneIso X.presheaf).hom.app M.val))
  have hx := ConcreteCategory.congr_hom h x
  have hm : e.hom.app U ((M.symmetricPowerSectionsIso hU 1).hom x) = m := by
    refine Eq.trans ?_ (hx.trans ?_)
    · rw [symmetricPowerSectionsIso_hom_apply]
      refine (congrArg (fun f : (SheafOfModules.symmetricPower X.sheaf 1).obj M ⟶ M ↦
        Hom.app f U _) (SheafOfModules.symmetricPowerOneIso_hom_app M)).trans ?_
      let P : X.Modules := (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
        ((PresheafOfModulesOfCommRing.symmetricPower (R := X.presheaf) 1).obj M.val)
      let i : S₁ ≅ P := SheafOfModules.symmetricPowerIso 1 M
      let c : P ⟶ M := (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
          ((PresheafOfModulesOfCommRing.symmetricPowerOneIso X.presheaf).hom.app M.val) ≫
        (TauCeti.SheafOfModules.sheafificationIso X.ringCatSheaf M).hom
      exact congrArg (c.app U) (i.modules_inv_hom_id_app_apply U _)
    · refine (ConcreteCategory.congr_hom
        (PresheafOfModulesOfCommRing.symmetricPowerOneIso_hom_app_app M.val (.op U)) x).trans ?_
      exact SymmetricAlgebra.ι_injective Γ(X, U) Γ(M, U)
        (ModuleCat.symmetricPower.ι_iso₁_hom_apply _ x)
  exact (e.modules_hom_inv_id_app_apply U _).symm.trans (congrArg (e.inv.app U) hm)

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} (F : QuasicoherentSheaf X)

/-- **The comparison of symmetric algebras on generators.** Over an affine open `U`, the
identification of `Sym Γ(F, U)` with the graded ring of sections of `Sym F` sends the generator
attached to a section `m` to the image of `m` under `F ≅ Sym¹ F`, in degree one. -/
theorem gradedSymmetricAlgebraSectionsGradedHom_ι {U : X.Opens} (hU : IsAffineOpen U)
    (m : Γ(F.obj, U)) :
    gradedSymmetricAlgebraSectionsGradedHom F hU
        (SymmetricAlgebra.ι Γ(X, U) ((Scheme.Modules.sectionsFunctor U).obj F.obj) m) =
      DirectSum.of _ 1 ((gradedSymmetricAlgebraXOneIso F).inv.app U m) := by
  let x : TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, U)
      ((Scheme.Modules.sectionsFunctor U).obj F.obj) 1 :=
    ⟨SymmetricAlgebra.ι Γ(X, U) ((Scheme.Modules.sectionsFunctor U).obj F.obj) m,
      TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule Γ(X, U)
        ((Scheme.Modules.sectionsFunctor U).obj F.obj) m⟩
  refine (gradedSymmetricAlgebraSectionsGradedHom_apply F hU _).trans <|
    (gradedSymmetricAlgebraSectionsEquiv_homogeneous F hU 1 x).trans ?_
  refine congrArg (DirectSum.of _ 1) ?_
  refine (congrArg _ (Scheme.Modules.symmetricPowerSectionsIso_one_hom_ι F.obj hU m)).trans ?_
  exact (congrArg (fun f : F.obj ⟶ _ ↦ Scheme.Modules.Hom.app f U m)
    (gradedSymmetricAlgebraXOneIso_inv F)).symm

end TauCeti.AlgebraicGeometry
