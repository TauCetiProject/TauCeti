/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Monoidal.Basic
public import TauCeti.Algebra.Category.HopfModuleCat.Symmetric

/-!
# Finite-dimensional modules over a cocommutative bialgebra form a symmetric monoidal category

For a cocommutative bialgebra `H` over a field `k`, the finite-dimensional `H`-modules form a full
monoidal subcategory of all `H`-modules. It inherits the symmetric structure whose braiding is the
flip `m ⊗ n ↦ n ⊗ m`, and the inclusion into all `H`-modules is braided.

## Main definitions

* `SymmetricCategory (TauCeti.FiniteHopfModuleCat k H)`: the symmetric structure.
* `TauCeti.FiniteHopfModuleCat.instToHopfModuleCatBraided`: the inclusion into all modules is
  braided.

## Main results

* `TauCeti.FiniteHopfModuleCat.braiding_hom_tmul`: the braiding exchanges the factors of a pure
  tensor.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, Chapter XIII.1.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti

open BialgebraModule

universe u v

variable (k : Type u) [Field k] (H : Type v) [Ring H] [Bialgebra k H] [Coalgebra.IsCocomm k H]

namespace FiniteHopfModuleCat

/-- Finite-dimensional modules over a cocommutative bialgebra form a symmetric monoidal category,
the full subcategory of all modules. -/
instance instSymmetricCategory : SymmetricCategory (FiniteHopfModuleCat k H) :=
  ObjectProperty.fullSymmetricSubcategory (HopfModuleCat.isFinite k H)

/-- The inclusion of the finite-dimensional modules into all modules is braided. -/
instance instToHopfModuleCatBraided : (toHopfModuleCat k H).Braided :=
  inferInstanceAs (HopfModuleCat.isFinite k H).ι.Braided

variable {k H}

/-- The braiding is the flip `BialgebraModule.comm`. -/
theorem braiding_hom_hom (M N : FiniteHopfModuleCat k H) :
    (β_ M N).hom.hom.hom = (comm k H M N).toLinearMap :=
  HopfModuleCat.braiding_hom_hom M.obj N.obj

/-- The inverse braiding is the flip. -/
theorem braiding_inv_hom (M N : FiniteHopfModuleCat k H) :
    (β_ M N).inv.hom.hom = (comm k H N M).toLinearMap :=
  HopfModuleCat.braiding_inv_hom M.obj N.obj

/-- The braiding exchanges the factors of a pure tensor. -/
@[simp]
theorem braiding_hom_tmul {M N : FiniteHopfModuleCat k H} (m : M) (n : N) :
    (β_ M N).hom.hom.hom (tmul k H m n) = tmul k H n m :=
  HopfModuleCat.braiding_hom_tmul (M := M.obj) (N := N.obj) m n

/-- The inverse braiding exchanges the factors of a pure tensor. -/
@[simp]
theorem braiding_inv_tmul {M N : FiniteHopfModuleCat k H} (m : M) (n : N) :
    (β_ M N).inv.hom.hom (tmul k H n m) = tmul k H m n :=
  HopfModuleCat.braiding_inv_tmul (M := M.obj) (N := N.obj) m n

end FiniteHopfModuleCat

end TauCeti
