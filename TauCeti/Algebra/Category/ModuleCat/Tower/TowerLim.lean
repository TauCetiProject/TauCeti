/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import TauCeti.CategoryTheory.Preadditive.TowerLim

/-!
# `lim` and `lim¹` of towers of modules as kernel and cokernel

For a tower of modules `F : ℕᵒᵖ ⥤ ModuleCat R`, the categorical `lim` and `lim¹` of
`TauCeti.CategoryTheory.Preadditive.TowerLim`, the kernel and the cokernel of the product–difference
map of `∏ᶜ Fₙ`, are the concrete modules `TauCeti.ModuleTower.lim` and
`TauCeti.ModuleTower.limOne`: through `ModuleCat.piIsoPi`, the product–difference map is the shift
map `TauCeti.ModuleTower.shift` of `∀ n, Fₙ`.

## Main declarations

* `TauCeti.ModuleTower.towerDifference_comp_piIsoPi_hom`: the product–difference map corresponds
  to the shift map.
* `TauCeti.ModuleTower.towerLimIso`, `TauCeti.ModuleTower.towerLimOneIso`: the isomorphisms
  `towerLim F ≅ lim F` and `towerLimOne F ≅ lim¹ F`.
-/

public section

noncomputable section

namespace TauCeti

namespace ModuleTower

open CategoryTheory Limits Opposite

universe v u

variable {R : Type u} [Ring R] (F : ModuleTower.{v} R)

/-- Through `ModuleCat.piIsoPi`, the product–difference map of the tower is its shift map. -/
@[reassoc]
theorem towerDifference_comp_piIsoPi_hom :
    F.towerDifference ≫ (ModuleCat.piIsoPi fun n : ℕ ↦ F.obj (op n)).hom =
      (ModuleCat.piIsoPi fun n : ℕ ↦ F.obj (op n)).hom ≫ ModuleCat.ofHom F.shift := by
  have h (y : ↑(∏ᶜ fun n : ℕ ↦ F.obj (op n))) (k : ℕ) :
      (ModuleCat.piIsoPi fun n : ℕ ↦ F.obj (op n)).hom y k =
        Pi.π (fun n : ℕ ↦ F.obj (op n)) k y := by
    simpa using ModuleCat.piIsoPi_hom_ker_subtype_apply (fun n : ℕ ↦ F.obj (op n)) k y
  ext x n
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, h, shift_apply]
  rw [← ModuleCat.comp_apply, Functor.towerDifference_π]
  simp

/-- The categorical `lim` of a tower of modules, the kernel of its product–difference map, is the
module `lim F` of compatible families. -/
def towerLimIso : F.towerLim ≅ ModuleCat.of R F.lim :=
  kernel.mapIso _ (ModuleCat.ofHom F.shift) (ModuleCat.piIsoPi _) (ModuleCat.piIsoPi _)
    (F.towerDifference_comp_piIsoPi_hom) ≪≫ ModuleCat.kernelIsoKer _ ≪≫
    (LinearEquiv.ofEq _ _ F.lim_eq_ker.symm).toModuleIso

/-- The categorical `lim¹` of a tower of modules, the cokernel of its product–difference map, is
the module `lim¹ F`. -/
def towerLimOneIso : F.towerLimOne ≅ ModuleCat.of R F.limOne :=
  cokernel.mapIso _ (ModuleCat.ofHom F.shift) (ModuleCat.piIsoPi _) (ModuleCat.piIsoPi _)
    (F.towerDifference_comp_piIsoPi_hom) ≪≫ ModuleCat.cokernelIsoRangeQuotient _

end ModuleTower

end TauCeti
