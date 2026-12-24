/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Tensoring algebras with a module

For a commutative `V`-algebra `S` and a `V`-module `M`, `CommAlgCat.tensorModule V M` is the
functor `D ↦ D ⊗[V] M` from commutative `S`-algebras to `S`-modules, where `D` is a `V`-algebra
through `S`. These are the coefficient functors of almost descent.

* `CommAlgCat.tensorModule`: the functor `D ↦ D ⊗[V] M`.
* `CommAlgCat.tensorModule_map_tmul`: its value on a map, on pure tensors.

## Provenance

Adapted from `New.Variety.almostCoeff` in `src/Lib/PadicComparison/Descent/AlmostDescent.lean`
of `leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u

open CategoryTheory TensorProduct

namespace CommAlgCat

variable (V : Type u) {S : Type u} [CommRing V] [CommRing S] [Algebra V S]

/-- An `S`-algebra is a `V`-algebra through `S`. -/
noncomputable local instance baseAlgebra (D : CommAlgCat.{u} S) : Algebra V D :=
  Algebra.compHom D (algebraMap V S)

/-- The `V`-algebra structure of an `S`-algebra through `S` is compatible with `S`. -/
local instance baseScalarTower (D : CommAlgCat.{u} S) : IsScalarTower V S D :=
  IsScalarTower.of_algebraMap_eq' rfl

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

end CommAlgCat
