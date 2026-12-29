/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.Algebra.Group.Submonoid.Finiteness

/-!
# The monoid of dominant weights

The dominant weights of a root pairing with a base form an additive submonoid of the weight module.
For an integral root pairing with finitely generated weight lattice this monoid is finitely
generated. The roots need not span: the weights that are orthogonal to all coroots are dominant, and
finitely many generators account for them too. Applied to `P.flip` and `b.flip`, the results
describe the dominant coweights.

Finite generation is used to find tensor generators. Suppose that the finite-dimensional
representations of an affine group scheme form a semisimple category, that its simple objects are
indexed by the dominant weights, and that the simple object of weight `μ + ν` occurs in the tensor
product of the simple objects of weights `μ` and `ν`. Then every simple object occurs in a tensor
product of simple objects whose weights are in a finite generating set. So the direct sum of the
simple objects of these weights is a tensor generator, and the group scheme is of finite type. This
is `TauCeti.IsCartanFamily.finiteType`. That a nonzero dominant weight has pairwise distinct
multiples gives connectedness, by `TauCeti.IsCartanFamily.geometricallyConnected`.

## Main definitions

* `RootPairing.dominantWeights`: the additive submonoid of dominant weights.

## Main results

* `RootPairing.fg_dominantWeights`: for a root pairing over `ℤ` with finitely generated weight
  lattice, the monoid of dominant weights is finitely generated.
* `RootPairing.nsmul_left_injective_dominantWeights`: over `ℤ`, the multiples of a nonzero dominant
  weight are pairwise distinct.

## References

* P. Deligne and J. S. Milne, *Tannakian categories*, Proposition 2.20, for the criterion
  that an affine group scheme over a field is algebraic if and only if its category of
  finite-dimensional representations has a tensor generator.
* W. Fulton, *Introduction to Toric Varieties*, §1.2, Proposition 1, for Gordan's lemma.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

section Defs

variable [Preorder R] [IsOrderedAddMonoid R] (P : RootPairing ι R M N) (b : P.Base)

/-- The additive submonoid of dominant weights: the weights on which every simple coroot is
nonnegative. -/
def dominantWeights : AddSubmonoid M where
  carrier := P.dominantChamber b
  zero_mem' := P.zero_mem_dominantChamber b
  add_mem' := P.add_mem_dominantChamber b

/-- The dominant weights are the elements of the closed dominant chamber. -/
@[simp]
theorem coe_dominantWeights : (P.dominantWeights b : Set M) = P.dominantChamber b :=
  (rfl)

/-- A weight is dominant if and only if every simple coroot is nonnegative on it. -/
@[simp]
theorem mem_dominantWeights {x : M} :
    x ∈ P.dominantWeights b ↔ ∀ i ∈ b.support, 0 ≤ P.coroot' i x :=
  P.mem_dominantChamber b x

end Defs

/-- **The monoid of dominant weights is finitely generated**, for a root pairing over `ℤ` with a
base and a finitely generated weight lattice. -/
theorem fg_dominantWeights [Module.Finite ℤ M] (P : RootPairing ι ℤ M N) (b : P.Base) :
    (P.dominantWeights b).FG := by
  have : AddMonoid.FG M :=
    AddGroup.fg_iff_addMonoid_fg.mp (Module.Finite.iff_addGroup_fg.mp inferInstance)
  convert AddSubmonoid.fg_iInf_comap_nonneg fun i : b.support ↦ (P.coroot' i).toAddMonoidHom
  ext x
  simp [AddSubmonoid.mem_iInf]

/-- The dominant weights of a root pairing over `ℤ` with a finitely generated weight lattice form a
finitely generated monoid. -/
instance [Module.Finite ℤ M] (P : RootPairing ι ℤ M N) (b : P.Base) :
    IsAddFG (P.dominantWeights b) :=
  (AddMonoid.fg_iff_addSubmonoid_fg _).2 (P.fg_dominantWeights b)

/-- The multiples of a nonzero dominant weight of a root pairing over `ℤ` are pairwise distinct,
since the weight lattice is torsion-free. -/
theorem nsmul_left_injective_dominantWeights (P : RootPairing ι ℤ M N) (b : P.Base)
    {x : P.dominantWeights b} (hx : x ≠ 0) : Function.Injective fun n : ℕ ↦ n • x := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have : HasUniqueDiv M := Module.isTorsionFree_int_iff_hasUniqueDiv.1 inferInstance
  have h := IsAddTorsionFree.nsmul_left_injective (Subtype.coe_ne_coe.2 hx : (x : M) ≠ 0)
  exact .of_comp (f := Subtype.val) (by simpa [Function.comp_def] using h)

end RootPairing
