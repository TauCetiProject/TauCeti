/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import TauCeti.Algebra.Bialgebra.Module.Comm
public import TauCeti.Algebra.Category.HopfModuleCat.Monoidal

/-!
# Modules over a cocommutative bialgebra form a symmetric monoidal category

For a cocommutative bialgebra `H` over a field `k`, the flip `m ⊗ n ↦ n ⊗ m` is `H`-linear and makes
the monoidal category of all `H`-modules symmetric. The forgetful functor to `k`-modules is braided.
The finite-dimensional modules are treated in
`TauCeti.Algebra.Category.FiniteHopfModuleCat.Symmetric`.

Examples are representations of groups and of Lie algebras, and modules over distribution algebras.
A bialgebra that is not cocommutative can have a braiding given by an R-matrix (`TauCeti.RMatrix`).
That braiding depends on the R-matrix and is not treated here; for the R-matrix `1` of a
cocommutative bialgebra it is the flip.

## Main definitions

* `SymmetricCategory (TauCeti.HopfModuleCat k H)`: the symmetric structure.
* `TauCeti.HopfModuleCat.instForgetToModuleBraided`: the forgetful functor to `k`-modules is
  braided.

## Main results

* `TauCeti.HopfModuleCat.forgetToModule_map_comm`: the flip becomes the braiding of `k`-modules.
* `TauCeti.HopfModuleCat.braiding_hom_tmul`: the braiding exchanges the factors of a pure tensor.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, Chapter XIII.1.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti

open BialgebraModule

universe u v

variable (k : Type u) [Field k] (H : Type v) [Ring H] [Bialgebra k H] [Coalgebra.IsCocomm k H]

namespace HopfModuleCat

open Functor.LaxMonoidal in
/-- Under the tensor comparison of the forgetful functor to `k`-modules, the flip of `H`-modules is
the braiding of `k`-modules. -/
theorem forgetToModule_map_comm (M N : HopfModuleCat k H) :
    μ (forgetToModule k H) M N ≫ (forgetToModule k H).map (comm k H M N).toModuleIso.hom =
      (β_ ((forgetToModule k H).obj M) ((forgetToModule k H).obj N)).hom ≫
        μ (forgetToModule k H) N M := by
  -- `m` and `n` are elements of the underlying `k`-modules, so that `hμ` rewrites below.
  have hμ (M N : HopfModuleCat k H) (m : (forgetToModule k H).obj M)
      (n : (forgetToModule k H).obj N) :
      (μ (forgetToModule k H) M N).hom (m ⊗ₜ[k] n) = tmul (M := M) (N := N) k H m n := by
    rw [forgetToModule_μ]
    exact tensorEquiv_symm_tmul (M := M) (N := N) k H m n
  refine ModuleCat.hom_ext (TensorProduct.ext' fun m n => ?_)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.braiding_hom_apply, hμ, hμ]
  rw [forgetToModule_map_hom_apply, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap]
  exact comm_tmul (M := M) (N := N) k H m n

/-- Modules over a cocommutative bialgebra form a braided category. The braiding is the flip. -/
instance instBraidedCategory : BraidedCategory (HopfModuleCat k H) :=
  .ofFaithful (forgetToModule k H) (fun M N => (comm k H M N).toModuleIso)
    (forgetToModule_map_comm k H)

/-- The forgetful functor to `k`-modules is braided. -/
instance instForgetToModuleBraided : (forgetToModule k H).Braided where
  braided := forgetToModule_map_comm k H

/-- Modules over a cocommutative bialgebra form a symmetric monoidal category. -/
instance instSymmetricCategory : SymmetricCategory (HopfModuleCat k H) :=
  .ofFaithful (forgetToModule k H)

variable {k H}

/-- The braiding is the flip `BialgebraModule.comm`. -/
theorem braiding_hom_hom (M N : HopfModuleCat k H) :
    (β_ M N).hom.hom = (comm k H M N).toLinearMap := (rfl)

/-- The inverse braiding is the flip. -/
theorem braiding_inv_hom (M N : HopfModuleCat k H) :
    (β_ M N).inv.hom = (comm k H N M).toLinearMap := by
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding, braiding_hom_hom]

/-- The braiding exchanges the factors of a pure tensor. -/
@[simp]
theorem braiding_hom_tmul {M N : HopfModuleCat k H} (m : M) (n : N) :
    (β_ M N).hom.hom (tmul k H m n) = tmul k H n m :=
  (LinearMap.congr_fun (braiding_hom_hom M N) _).trans (comm_tmul k H m n)

/-- The inverse braiding exchanges the factors of a pure tensor. -/
@[simp]
theorem braiding_inv_tmul {M N : HopfModuleCat k H} (m : M) (n : N) :
    (β_ M N).inv.hom (tmul k H n m) = tmul k H m n :=
  (LinearMap.congr_fun (braiding_inv_hom M N) _).trans (comm_tmul k H n m)

end HopfModuleCat

end TauCeti
