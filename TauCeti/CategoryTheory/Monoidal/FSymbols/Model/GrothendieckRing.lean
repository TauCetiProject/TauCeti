/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Split.Zero
public import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.GrothendieckRing
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.FusionBasis
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Linear

/-!
# The split Grothendieck ring of the model of F-symbols

For pre-F-symbols `P` over a nontrivial commutative ring, the classes of the simple objects are a
`ℤ`-basis of the split Grothendieck group of the model of `P`, and the coordinate of the class of an
object at the label `a` is the number of its basis vectors in grade `a`. If `P` are F-symbols, so
that the model is monoidal, then the class of the unit label is `1` and the structure constants of
the ring in this basis are the fusion multiplicities. So the ring does not depend on the
F-matrices. Over the zero ring, every object of the model is zero and the group is trivial.

## Main definitions

* `TauCeti.FSymbols.Model.splitK0Basis`: the classes of the simple objects, as a basis of the split
  Grothendieck group of the model.

## Main results

* `TauCeti.FSymbols.Model.splitK0Basis_repr_of`: the coordinates of the class of an object.
* `TauCeti.FSymbols.Model.splitK0Basis_mul_splitK0Basis`: the structure constants of the split
  Grothendieck ring of the model.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Section 4.5, for the
  Grothendieck ring of a multitensor category over a field.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace TauCeti.FSymbols.Model

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommRing R] {N : FusionRules ι}

/-- Over the zero ring, the split Grothendieck group of the model is trivial. -/
instance {P : PreFSymbols R N} [Subsingleton R] : Subsingleton (SplitK0.{max u v} (Model P)) :=
  SplitK0.subsingleton_of_forall_isZero fun X ↦
    (IsZero.iff_id_eq_zero X).2 (Subsingleton.elim _ _)

variable [Nontrivial R]

section PreFSymbols

variable (P : PreFSymbols R N)

/-- **The classes of the simple objects are a basis of the split Grothendieck group of the
model**, over a nontrivial commutative ring. -/
def splitK0Basis : Module.Basis ι ℤ (SplitK0.{max u v} (Model P)) :=
  (isSplitSimpleFamily_simple (P := P)).splitK0Basis

/-- The basis vector of the label `a` is the class of `simple a`. -/
@[simp]
theorem splitK0Basis_apply (a : ι) : splitK0Basis P a = SplitK0.of (simple P a) :=
  isSplitSimpleFamily_simple.splitK0Basis_apply a

/-- The coordinate at `a` of the class of `X` is the number of basis vectors of `X` in grade `a`. -/
@[simp]
theorem splitK0Basis_repr_of (X : Model P) (a : ι) :
    (splitK0Basis P).repr (SplitK0.of X) a = Fintype.card (X.basis a) := by
  rw [splitK0Basis, IsSplitSimpleFamily.splitK0Basis_repr_of, (simpleHomEquiv X a).finrank_eq,
    Module.finrank_fintype_fun_eq_card]

end PreFSymbols

variable (P : FSymbols R N)

/-- The basis vector of the unit label is `1`. -/
theorem splitK0Basis_unit : splitK0Basis P.toPreFSymbols N.unit = 1 :=
  P.standardFusionBasis.splitK0Basis_unit isSplitSimpleFamily_simple

/-- The coordinates of a product of two basis vectors are the fusion multiplicities. -/
theorem splitK0Basis_repr_splitK0Basis_mul_splitK0Basis (a b c : ι) :
    (splitK0Basis P.toPreFSymbols).repr
      (splitK0Basis P.toPreFSymbols a * splitK0Basis P.toPreFSymbols b) c = N.N a b c :=
  P.standardFusionBasis.splitK0Basis_repr_splitK0Basis_mul_splitK0Basis
    isSplitSimpleFamily_simple a b c

/-- **The split Grothendieck ring of the model has the fusion multiplicities as its structure
constants**, in the basis of the classes of the simple objects. -/
theorem splitK0Basis_mul_splitK0Basis (a b : ι) :
    splitK0Basis P.toPreFSymbols a * splitK0Basis P.toPreFSymbols b =
      ∑ c, (N.N a b c : ℤ) • splitK0Basis P.toPreFSymbols c :=
  P.standardFusionBasis.splitK0Basis_mul_splitK0Basis isSplitSimpleFamily_simple a b

end TauCeti.FSymbols.Model
