/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comp
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import TauCeti.Algebra.Category.AlgCat.FilteredColimits
import TauCeti.Algebra.Category.CommAlgCat.FilteredColimits
import TauCeti.CategoryTheory.Filtered.Under

/-!
# Scalar extension along a filtered colimit of rings

After restriction to a starting ring, the module obtained by extending scalars along a
filtered ring colimit is the colimit of the extensions along the transition maps.
Mathlib's `Limits.IsColimit.underPost` gives the coefficient cocone under the starting ring,
and tensoring with the source module preserves its colimit.
-/

public noncomputable section

universe u v w

open CategoryTheory Limits MonoidalCategory
open scoped ChangeOfRings TensorProduct

open ModuleCat

namespace CommRingCat

/-- The coefficient-module functor regards a ring under `R` as an `R`-module. -/
noncomputable abbrev underToModuleCat (R : CommRingCat.{u}) : Under R ⥤ ModuleCat.{u} R :=
  (commAlgCatEquivUnder R).inverse ⋙ forget₂ (CommAlgCat R) (AlgCat R) ⋙
    forget₂ (AlgCat R) (ModuleCat R)

/-- The coefficient module is the ring regarded as a module by restriction of scalars. -/
theorem underToModuleCat_obj (R : CommRingCat.{u}) (A : Under R) :
    (R.underToModuleCat).obj A =
      (ModuleCat.restrictScalars A.hom.hom).obj (ModuleCat.of A.right A.right) := (rfl)

/-- The coefficient-module functor applies the underlying ring homomorphism on elements. -/
@[simp↓]
theorem underToModuleCat_map_apply (R : CommRingCat.{u}) {A B : Under R}
    (f : A ⟶ B) (s : A.right) : (R.underToModuleCat.map f) s = f.right s := (rfl)

/-- Tensoring the coefficient-module functor on the right applies the ring map to the coefficient
of a pure tensor. -/
theorem underToModuleCat_tensorRight_map_tmul (R : CommRingCat.{u}) {A B : Under R}
    (f : A ⟶ B) (N : ModuleCat.{u} R) (s : A.right) (n : N) :
    ((R.underToModuleCat ⋙ tensorRight N).map f) (s ⊗ₜ[R, A.hom.hom] n) =
      (f.right s) ⊗ₜ[R, B.hom.hom] n := by
  calc
    _ = (R.underToModuleCat.map f ⊗ₘ 𝟙 N)
        ((s : R.underToModuleCat.obj A) ⊗ₜ[R] n) := by
      rw [Functor.comp_map, Functor.flip_obj_map, curriedTensor_map_app, tensorHom_id]
      -- The two tensor notations use the same R-module structure on A.right by restriction.
      rfl
    _ = (R.underToModuleCat.map f s) ⊗ₜ[R] ((𝟙 N) n) :=
      ModuleCat.MonoidalCategory.tensorHom_tmul (R.underToModuleCat.map f) (𝟙 N) s n
    _ = _ := congrArg₂ (TensorProduct.tmul R)
      (R.underToModuleCat_map_apply f s) (ModuleCat.id_apply N n)

end CommRingCat

variable {J : Type v} [Category.{w} J] {D : J ⥤ CommRingCat.{u}} {i : J}

namespace CategoryTheory.Functor

/-- The diagram of stage extensions of `N`, restricted to the starting ring. -/
abbrev scalarExtensionDiagram (D : J ⥤ CommRingCat.{u}) (i : J)
    (N : ModuleCat.{u} (D.obj i)) : Under i ⥤ ModuleCat.{u} (D.obj i) :=
  Under.post D ⋙ (D.obj i).underToModuleCat ⋙ tensorRight N

/-- A stage of the diagram is the scalar extension along its transition from `i`,
restricted back to the ring at `i`. -/
theorem scalarExtensionDiagram_obj (D : J ⥤ CommRingCat.{u})
    (N : ModuleCat.{u} (D.obj i)) (j : Under i) :
    (D.scalarExtensionDiagram i N).obj j =
      (restrictScalars (D.map j.hom).hom).obj ((extendScalars (D.map j.hom).hom).obj N) := (rfl)

/-- The diagram transition applies the ring homomorphism to the coefficient of a pure tensor. -/
@[simp↓]
theorem scalarExtensionDiagram_map_tmul (D : J ⥤ CommRingCat.{u})
    (N : ModuleCat.{u} (D.obj i)) {j k : Under i}
    (a : j ⟶ k) (s : D.obj j.right) (n : N) :
    ((D.scalarExtensionDiagram i N).map a) (s ⊗ₜ[D.obj i, (D.map j.hom).hom] n) =
      (D.map a.right s) ⊗ₜ[D.obj i, (D.map k.hom).hom] n :=
  (D.obj i).underToModuleCat_tensorRight_map_tmul ((Under.post D).map a) N s n

end CategoryTheory.Functor

namespace CategoryTheory.Limits.Cocone

/-- The scalar extensions at the stages under `i` map to the extension along the leg at `i`. -/
@[reducible, expose]
def scalarExtensionCocone (c : Cocone D) (N : ModuleCat.{u} (D.obj i)) :
    Cocone (D.scalarExtensionDiagram i N) :=
  { pt := (restrictScalars (c.ι.app i).hom).obj ((extendScalars (c.ι.app i).hom).obj N)
    ι := (((D.obj i).underToModuleCat ⋙ tensorRight N).mapCocone (c.underPost i)).ι }

/-- The cocone leg applies the corresponding ring homomorphism to the coefficient. -/
@[simp↓]
theorem scalarExtensionCocone_ι_app_tmul (c : Cocone D) (N : ModuleCat.{u} (D.obj i))
    (j : Under i) (s : D.obj j.right) (n : N) :
    let leg : D.obj j.right →+* c.pt := (c.ι.app j.right).hom
    let baseLeg : D.obj i →+* c.pt := (c.ι.app i).hom
    ((c.scalarExtensionCocone N).ι.app j)
      (s ⊗ₜ[D.obj i, (D.map j.hom).hom] n) = (leg s) ⊗ₜ[D.obj i, baseLeg] n :=
  (D.obj i).underToModuleCat_tensorRight_map_tmul ((c.underPost i).ι.app j) N s n

private theorem scalarExtensionCocone_ι_app_comp_tensorIso
    (c : Cocone D) (N : ModuleCat.{u} (D.obj i)) (j : Under i) :
    letI : Algebra (D.obj i) (D.obj j.right) := (D.map j.hom).hom.toAlgebra
    letI : Algebra (D.obj i) c.pt := (c.ι.app i).hom.toAlgebra
    ∀ (q : D.obj j.right →ₐ[D.obj i] c.pt),
      (q : D.obj j.right →+* c.pt) = (c.ι.app j.right).hom →
      ((c.scalarExtensionCocone N).ι.app j).hom.comp
          ((restrictScalars (D.map j.hom).hom).map
            (extendScalarsAlgebraMapIso (S := D.obj j.right) N).inv).hom =
        ((restrictScalars (c.ι.app i).hom).map
          (extendScalarsAlgebraMapIso (S := c.pt) N).inv).hom ∘ₗ
          q.toLinearMap.rTensor N := by
  intro q hq
  let : Algebra (D.obj i) (D.obj j.right) := (D.map j.hom).hom.toAlgebra
  let : Algebra (D.obj i) c.pt := (c.ι.app i).hom.toAlgebra
  apply TensorProduct.ext'
  intro x n
  have hx : q x = (c.ι.app j.right).hom x := DFunLike.congr_fun hq x
  -- Restriction leaves the two inverse maps' functions on elements unchanged.
  change (c.scalarExtensionCocone N).ι.app j
      ((extendScalarsAlgebraMapIso (S := D.obj j.right) N).inv (x ⊗ₜ[D.obj i] n)) =
    (extendScalarsAlgebraMapIso (S := c.pt) N).inv
      (q.toLinearMap.rTensor N (x ⊗ₜ[D.obj i] n))
  simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hx]
  have hsource := congrArg ((c.scalarExtensionCocone N).ι.app j)
    (extendScalarsAlgebraMapIso_inv_tmul N x n)
  have htarget := extendScalarsAlgebraMapIso_inv_tmul (S := c.pt) N ((c.ι.app j.right).hom x) n
  exact hsource.trans ((c.scalarExtensionCocone_ι_app_tmul N j x n).trans htarget.symm)

/-- Under the scalar-extension composition isomorphism a cocone leg is the adjunction unit. -/
@[reassoc]
theorem scalarExtensionCocone_ι_app_comp (c : Cocone D) (N : ModuleCat.{u} (D.obj i))
    (j : Under i) :
    let a := (D.map j.hom).hom
    let r := (c.ι.app j.right).hom
    let s := (c.ι.app i).hom
    let h := congrArg CommRingCat.Hom.hom (c.w j.hom).symm
    let e := extendScalarsComp' a r s h
    (c.scalarExtensionCocone N).ι.app j ≫
        (restrictScalars s).map (e.hom.app N) =
      (restrictScalars a).map ((extendRestrictScalarsAdj r).unit.app ((extendScalars a).obj N)) ≫
        (restrictScalarsComp'App a r s h _).inv := by
  dsimp only
  let : Algebra (D.obj i) (D.obj j.right) := (D.map j.hom).hom.toAlgebra
  let : Algebra (D.obj i) c.pt := (c.ι.app i).hom.toAlgebra
  let q : D.obj j.right →ₐ[D.obj i] c.pt :=
    { toRingHom := (c.ι.app j.right).hom
      commutes' := fun r ↦ congrArg (fun h : D.obj i ⟶ c.pt ↦ h r) (c.w j.hom) }
  let e := extendScalarsAlgebraMapIso (S := D.obj j.right) N
  have hleg := scalarExtensionCocone_ι_app_comp_tensorIso c N j q rfl
  apply ConcreteCategory.hom_ext
  intro y
  have hy : e.inv (e.hom y) = y := inv_hom_apply e y
  have hleg' : (c.scalarExtensionCocone N).ι.app j y =
      (extendScalarsAlgebraMapIso (S := c.pt) N).inv (q.toLinearMap.rTensor N (e.hom y)) := by
    have hEval := LinearMap.congr_fun hleg (e.hom y)
    -- The two composed linear maps evaluate on the unrestricted carriers.
    change (c.scalarExtensionCocone N).ι.app j (e.inv (e.hom y)) =
      (extendScalarsAlgebraMapIso (S := c.pt) N).inv (q.toLinearMap.rTensor N (e.hom y)) at hEval
    simpa only [hy] using hEval
  let φ := (extendScalarsComp' (D.map j.hom).hom (c.ι.app j.right).hom (c.ι.app i).hom
      (congrArg CommRingCat.Hom.hom (c.w j.hom).symm)).hom.app N
  have hφ := extendScalarsComp'_hom_app_extendScalarsAlgebraMapIso_inv_rTensor q N (e.hom y)
  rw [hy] at hφ
  have hunit := extendRestrictScalarsAdj_unit_app_apply
    (c.ι.app j.right).hom ((extendScalars (D.map j.hom).hom).obj N) y
  exact (congrArg φ hleg').trans (hφ.trans hunit.symm)

end CategoryTheory.Limits.Cocone

namespace CategoryTheory.Limits.IsColimit

/-- A filtered colimit of rings gives a colimit of the restricted scalar extensions when
the object and morphism universes of the index category are bounded by the module universe. -/
def scalarExtensionCocone [IsFiltered J] [UnivLE.{v, u}] [UnivLE.{w, u}]
    {c : Cocone D} (hc : IsColimit c) (N : ModuleCat.{u} (D.obj i)) :
    IsColimit (c.scalarExtensionCocone N) := by
  let F := (D.obj i).underToModuleCat ⋙ tensorRight N
  let : PreservesColimitsOfShape (Under i) F :=
    preservesColimitsOfShape_under_of_univLE.{u} i F
  exact isColimitOfPreserves F (hc.underPost i)

end CategoryTheory.Limits.IsColimit
