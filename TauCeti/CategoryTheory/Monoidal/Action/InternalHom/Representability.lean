/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.Finite.Adjunction
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint

/-!
# Represented internal Homs for finite linear actions

For finite linear abelian categories with a left monoidal action, right exactness and linearity
of the action in the acting variable produce its right adjoint. This constructs the internal
Hom existence for every module object. Use `Functor.rightAdjoint` and
`Adjunction.ofIsLeftAdjoint` after installing the finite-category existence theorem.
The natural Hom equivalence is
`Adjunction.homEquiv`. In particular, the presheaf sending `c` to morphisms `c ⊙ m ⟶ n`
is representable.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.1.
-/

public section

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v u v' u'

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Abelian C]
  [CategoryTheory.Linear k C] [MonoidalCategory C]
  {M : Type u'} [Category.{v'} M] [Abelian M] [CategoryTheory.Linear k M]
  [MonoidalLeftAction C M] (hC : TauCeti.IsFiniteLinear k C)
  (hM : TauCeti.IsFiniteLinear k M) (m : M)
  [(actionRight C m).Linear k] [PreservesFiniteColimits (actionRight C m)]

include hC hM in
/-- For a finite linear action, morphisms into `n` from `c ⊙ m` form a representable presheaf. -/
theorem isRepresentable_actionRight_op_comp_yoneda_obj (n : M) :
    ((actionRight C m).op ⋙ yoneda.obj n).IsRepresentable := by
  let _ := hC.isLeftAdjoint_of_preservesFiniteColimits hM (actionRight C m)
  exact Functor.rightAdjointObjIsDefined_of_adjunction
    (Adjunction.ofIsLeftAdjoint (actionRight C m)) n

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
