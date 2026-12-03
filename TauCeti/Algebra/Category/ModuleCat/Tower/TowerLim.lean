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
public import TauCeti.Algebra.Category.ModuleCat.Products
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import TauCeti.CategoryTheory.Preadditive.Tower.Lim

/-!
# `lim` and `lim¹` of towers of modules as kernel and cokernel

For a tower of modules `F : ℕᵒᵖ ⥤ ModuleCat R`, the categorical `lim` and `lim¹` of
`TauCeti.CategoryTheory.Preadditive.Tower.Lim`, the kernel and the cokernel of the
product–difference map of `∏ᶜ Fₙ`, are the concrete modules `TauCeti.ModuleTower.lim` and
`TauCeti.ModuleTower.limOne`: through `ModuleCat.piIsoPi`, the product–difference map is the shift
map `TauCeti.ModuleTower.shift` of `∀ n, Fₙ`. In particular the shift map is a split epimorphism
when the transitions are, by the corresponding statement for the product–difference map.

## Main declarations

* `TauCeti.ModuleTower.towerDifference_comp_piIsoPi_hom`,
  `TauCeti.ModuleTower.piIsoPi_inv_comp_towerDifference`: the product–difference map corresponds
  to the shift map.
* `TauCeti.ModuleTower.towerLimIso`, `TauCeti.ModuleTower.towerLimOneIso`: the isomorphisms
  `towerLim F ≅ lim F` and `towerLimOne F ≅ lim¹ F`, with their values
  `TauCeti.ModuleTower.towerLimIso_hom_apply_coe` and `TauCeti.ModuleTower.π_towerLimOneIso_hom`.
* `TauCeti.ModuleTower.isSplitEpi_shift`: if the transitions are split epimorphisms, so is the
  shift map.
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
  ext x n
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, shift_apply]
  rw [ModuleCat.piIsoPi_hom_apply, ModuleCat.piIsoPi_hom_apply, ModuleCat.piIsoPi_hom_apply]
  rw [← ModuleCat.comp_apply, Functor.towerDifference_π]
  simp

/-- Through `ModuleCat.piIsoPi`, the shift map of the tower is its product–difference map. -/
@[reassoc, elementwise]
theorem piIsoPi_inv_comp_towerDifference :
    (ModuleCat.piIsoPi fun n : ℕ ↦ F.obj (op n)).inv ≫ F.towerDifference =
      ModuleCat.ofHom F.shift ≫ (ModuleCat.piIsoPi fun n : ℕ ↦ F.obj (op n)).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, towerDifference_comp_piIsoPi_hom, Iso.inv_hom_id_assoc]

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

/-- The `n`-th coordinate of the image in `lim F` of an element of `towerLim F` is its `n`-th
projection. -/
@[simp]
theorem towerLimIso_hom_apply_coe (x : F.towerLim) (n : ℕ) :
    (F.towerLimIso.hom x : ∀ n, F.obj (op n)) n =
      Pi.π (fun n : ℕ ↦ F.obj (op n)) n (kernel.ι F.towerDifference x) := by
  have key : kernel.map F.towerDifference (ModuleCat.ofHom F.shift) _ _
      F.towerDifference_comp_piIsoPi_hom ≫ (ModuleCat.kernelIsoKer _).hom ≫
        ModuleCat.ofHom (LinearMap.ker (ModuleCat.ofHom F.shift).hom).subtype ≫
          ModuleCat.ofHom (LinearMap.proj n) = kernel.ι F.towerDifference ≫ Pi.π _ n := by
    rw [reassoc_of% (ModuleCat.kernelIsoKer_hom_ker_subtype (ModuleCat.ofHom F.shift))]
    simp
  -- `towerLimIso` is this composite followed by `LinearEquiv.ofEq`, which keeps coordinates.
  exact congr(ModuleCat.Hom.hom $key x)

/-- The isomorphism `towerLimOne F ≅ lim¹ F` sends the class of an element of `∏ᶜ Fₙ` to the class
of the corresponding family. -/
@[reassoc (attr := simp)]
theorem π_towerLimOneIso_hom :
    cokernel.π F.towerDifference ≫ F.towerLimOneIso.hom =
      (ModuleCat.piIsoPi fun n : ℕ ↦ F.obj (op n)).hom ≫
        ModuleCat.ofHom (LinearMap.range F.shift).mkQ := by
  simp [towerLimOneIso]

/-- If every transition map of a tower is a split epimorphism, then so is its shift map: it is
the product–difference map up to `ModuleCat.piIsoPi`. -/
theorem isSplitEpi_shift (h : ∀ n, IsSplitEpi (F.map (homOfLE (Nat.le_succ n)).op)) :
    IsSplitEpi (ModuleCat.ofHom F.shift) := by
  have := Functor.isSplitEpi_towerDifference
    (fun n ↦ section_ (F.map (homOfLE (Nat.le_succ n)).op)) fun n ↦ IsSplitEpi.id _
  rw [← (Iso.inv_comp_eq _).2 F.towerDifference_comp_piIsoPi_hom]
  infer_instance

end ModuleTower

end TauCeti
