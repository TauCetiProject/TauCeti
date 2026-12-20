/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-!
# Free abelian groups

The free abelian group `FreeAddCommGroup α` is isomorphic to the group `α →₀ ℤ` of finitely
supported integer-valued functions (`FreeAddCommGroup.equivFinsupp`), so it has unique division:
`n • a = n • b` with `n ≠ 0` forces `a = b`. In particular it is torsion-free.

Mathlib identifies the free commutative group `FreeCommGroup α` with `FreeAddCommGroup α` in two
directions, by `FreeCommGroup.freeCommGroupEquivMultiplicative` and by the inverse of
`FreeAddCommGroup.freeAddCommGroupEquivAdditive`; these two identifications agree.

## Main results
* `FreeCommGroup.equivFinsupp` identifies the multiplicative group with finitely supported
  integer functions. `FreeCommGroup.equivFinsupp_of` sends each generator to its unit vector.

* `FreeAddCommGroup.instHasUniqueDiv`: a free abelian group has unique division.
* `FreeAddCommGroup.freeAddCommGroupEquivAdditive_symm_ofMul`: the two identifications of
  `FreeCommGroup α` with `FreeAddCommGroup α` agree.
-/

public section

/-- A free abelian group has unique division: `n • a = n • b` with `n ≠ 0` forces `a = b`. -/
instance FreeAddCommGroup.instHasUniqueDiv {α : Type*} : HasUniqueDiv (FreeAddCommGroup α) :=
  (FreeAddCommGroup.equivFinsupp α).injective.hasUniqueDiv
    (FreeAddCommGroup.equivFinsupp α).toAddMonoidHom

/-- The two identifications of the free commutative group `FreeCommGroup α` with the free abelian
group `FreeAddCommGroup α` agree: the inverse of
`FreeAddCommGroup.freeAddCommGroupEquivAdditive` is `FreeCommGroup.freeCommGroupEquivMultiplicative`
written additively. -/
theorem FreeAddCommGroup.freeAddCommGroupEquivAdditive_symm_ofMul {α : Type*}
    (x : FreeCommGroup α) :
    freeAddCommGroupEquivAdditive.symm (Additive.ofMul x) =
      (FreeCommGroup.freeCommGroupEquivMultiplicative x).toAdd := by
  induction x using FreeCommGroup.induction_on with
  | one => simp
  | of i => simp
  | inv i h => simp [h]
  | mul x y hx hy => simp [hx, hy]

namespace FreeCommGroup

/-- Equivalence between `FreeCommGroup ι` and `Multiplicative (ι →₀ ℤ)`. -/
noncomputable def equivFinsupp (ι : Type*) : FreeCommGroup ι ≃* Multiplicative (ι →₀ ℤ) :=
  FreeCommGroup.freeCommGroupEquivMultiplicative.trans
    (AddEquiv.toMultiplicative (FreeAddCommGroup.equivFinsupp ι))

@[simp]
theorem equivFinsupp_of {ι : Type*} (i : ι) :
    equivFinsupp ι (FreeCommGroup.of i) = Multiplicative.ofAdd (Finsupp.single i 1) := by
  simp [equivFinsupp]

end FreeCommGroup
