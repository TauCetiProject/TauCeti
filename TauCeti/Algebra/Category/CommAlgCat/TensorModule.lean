/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Tensoring algebras with a module

For a commutative `V`-algebra `S` and a `V`-module `M`, `CommAlgCat.tensorModule V M` is the
functor `D ↦ D ⊗[V] M` from commutative `S`-algebras to `S`-modules, where `D` is a `V`-algebra
through `S`. These are the coefficient functors of almost descent.

* `CommAlgCat.baseAlgebra`, `CommAlgCat.eq_baseAlgebra`: an `S`-algebra is a `V`-algebra through
  `S`, and this is the only structure compatible with `S`.
* `CommAlgCat.tensorModule`: the functor `D ↦ D ⊗[V] M`.
* `CommAlgCat.tensorModule_map_tmul`: its value on a map, on pure tensors.
* `CommAlgCat.tensorModuleSelfIso`: for `V = S`, it is the functor `D ↦ D ⊗[S] M` on underlying
  modules, with identity components.

## Provenance

Adapted from `New.Variety.almostCoeff` in `src/Lib/PadicComparison/Descent/AlmostDescent.lean`
of `leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u

open CategoryTheory TensorProduct

namespace CommAlgCat

section BaseAlgebra

variable (V : Type*) {S : Type u} [CommRing V] [CommRing S] [Algebra V S]

/-- An `S`-algebra is a `V`-algebra through `S`. -/
noncomputable local instance baseAlgebra (D : CommAlgCat.{u} S) : Algebra V D :=
  Algebra.compHom D (algebraMap V S)

/-- The `V`-algebra structure of an `S`-algebra through `S` is compatible with `S`. -/
local instance baseScalarTower (D : CommAlgCat.{u} S) : IsScalarTower V S D :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The `V`-algebra structure of an `S`-algebra through `S` is the only one which is compatible with
`S`. -/
theorem eq_baseAlgebra (D : CommAlgCat.{u} S) (i : Algebra V D) [IsScalarTower V S D] :
    i = baseAlgebra V D :=
  -- the structure map of `baseAlgebra V D` is the composite `V → S → D` by definition
  Algebra.algebra_ext _ _ (IsScalarTower.algebraMap_apply V S D)

end BaseAlgebra

attribute [local instance] baseAlgebra baseScalarTower

variable (V : Type u) {S : Type u} [CommRing V] [CommRing S] [Algebra V S]

/-- Tensoring with a fixed `V`-module, `D ↦ D ⊗[V] M`, as a functor from commutative `S`-algebras
to `S`-modules; `D` is a `V`-algebra through `S`. -/
@[expose] noncomputable def tensorModule (M : ModuleCat.{u} V) :
    CommAlgCat.{u} S ⥤ ModuleCat.{u} S where
  obj D := ModuleCat.of S (D ⊗[V] M)
  map f := ModuleCat.ofHom (AlgebraTensorModule.rTensor V M f.hom.toLinearMap)
  map_id _ := ModuleCat.hom_ext <| AlgebraTensorModule.ext fun _ _ ↦ rfl
  map_comp _ _ := ModuleCat.hom_ext <| AlgebraTensorModule.ext fun _ _ ↦ rfl

/-- `CommAlgCat.tensorModule V M` maps `d ⊗ₜ x` to `f d ⊗ₜ x`. -/
@[simp]
theorem tensorModule_map_tmul (M : ModuleCat.{u} V) {D E : CommAlgCat.{u} S} (f : D ⟶ E) (d : D)
    (x : M) : ((tensorModule V M).map f).hom (d ⊗ₜ[V] x) = f.hom d ⊗ₜ[V] x :=
  rfl

/-- For `V = S`, tensoring with `M` is tensoring the underlying `S`-module with `M`. The components
are identities: the `S`-algebra structure of `D` through `S` is its own up to unfolding
`RingHom.id`. -/
noncomputable def tensorModuleSelfIso (M : ModuleCat.{u} S) :
    tensorModule S M ≅ forget₂ (CommAlgCat.{u} S) (AlgCat.{u} S) ⋙
      forget₂ (AlgCat.{u} S) (ModuleCat.{u} S) ⋙ MonoidalCategory.tensorRight M :=
  NatIso.ofComponents (fun D ↦ Iso.refl (ModuleCat.of S (D ⊗[S] M))) fun _ ↦
    ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl

/-- The components of `CommAlgCat.tensorModuleSelfIso` are identities. -/
@[simp]
theorem tensorModuleSelfIso_hom_app_apply (M : ModuleCat.{u} S) (D : CommAlgCat.{u} S)
    (x : D ⊗[S] M) :
    ModuleCat.Hom.hom (B := MonoidalCategoryStruct.tensorObj (ModuleCat.of S D) M)
      ((tensorModuleSelfIso M).hom.app D) x = x :=
  (rfl)

/-- The components of the inverse of `CommAlgCat.tensorModuleSelfIso` are identities. -/
@[simp]
theorem tensorModuleSelfIso_inv_app_apply (M : ModuleCat.{u} S) (D : CommAlgCat.{u} S)
    (x : D ⊗[S] M) :
    ModuleCat.Hom.hom (A := MonoidalCategoryStruct.tensorObj (ModuleCat.of S D) M)
      ((tensorModuleSelfIso M).inv.app D) x = x :=
  (rfl)

end CommAlgCat
