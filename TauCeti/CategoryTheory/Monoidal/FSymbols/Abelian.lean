/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model
public import TauCeti.CategoryTheory.Semisimple.EndRing
public import TauCeti.CategoryTheory.Semisimple.SplitSimpleFamily
public import TauCeti.LinearAlgebra.Matrix.Idempotent.Monoid

/-!
# The model category of F-symbols over a field is abelian

The model category `TauCeti.FSymbols.Model P` of F-symbols `P` over a commutative ring `R` has as
objects `ι`-graded finite bases and as morphisms grade-wise matrices. Over a field `k` it is an
abelian category, and finite semisimple, whose simple classes are exactly the one-point objects
`TauCeti.FSymbols.Model.simple a`. This identifies the model with a finite semisimple category in
the sense of `TauCeti.IsFiniteSemisimpleCategory`, whose simple classes are indexed by `ι`.

The abelian structure comes from Jannsen's criterion (`TauCeti.abelianOfIsSemisimpleRingEnd`):
the model is additive, its idempotents split, and its endomorphism rings are semisimple.

* The endomorphism ring of an object `X` is the opposite of the product of the matrix rings
  `Matrix (X.basis a) (X.basis a) R` over the grades `a`, which is semisimple whenever `R` is.
* Over a field, an idempotent matrix `e` factors as `e = x * y` with `y * x = 1`, the identity
  matrix of size the rank of `e` (`IsIdempotentElem.idempotentEquivalent_one`). Doing this in every
  grade splits an idempotent endomorphism of the model.

The field is needed: over `ℤ` the model is not abelian, since the morphism `2` of `simple a` is
a monomorphism and an epimorphism but not an isomorphism. Over a field, the comparison of split
simple families with finite semisimple categories (`TauCeti.isSplitSimpleFamily_iff`) shows that
the model is finite semisimple, with simple classes indexed by `ι`
(`TauCeti.FSymbols.Model.simpleClassesEquiv`).

## Main declarations

* `TauCeti.FSymbols.Model.instIsSemisimpleRingEnd`: endomorphism rings of the model over a
  semisimple ring are semisimple.
* `TauCeti.FSymbols.Model.instIsIdempotentComplete`: over a field, idempotents split.
* `TauCeti.FSymbols.Model.instAbelian`: over a field, the model is abelian, with its given
  addition of morphisms.
* `TauCeti.FSymbols.Model.instIsFiniteSemisimpleCategory` and
  `TauCeti.FSymbols.Model.instSimpleSimple`: the model is finite semisimple, and the objects
  `simple a` are simple.
* `TauCeti.FSymbols.Model.simpleClassesEquiv`: the simple classes of the model are indexed by `ι`,
  with `a` sent to the class of `simple a`.

## References

* U. Jannsen, *Motives, numerical equivalence, and semi-simplicity*, Invent. Math. **107** (1992),
  447–452, Lemma 2: the criterion for an additive category to be abelian and semisimple.
* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, Definition E.17: the category of graded vector spaces with chosen bases.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

namespace FSymbols

namespace Model

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

section CommRing

variable {R : Type v} [CommRing R] {N : FusionRules ι} {P : FSymbols R N}

/-- The endomorphism ring of an object of the model is the opposite of the product over the
grades of the matrix rings on its bases. The opposite appears because multiplication in `End X`
is composition in the reverse order. -/
private def endRingEquiv (X : Model P) :
    End X ≃+* (∀ a, Matrix (X.basis a) (X.basis a) R)ᵐᵒᵖ where
  toFun f := MulOpposite.op fun a ↦ f.asHom a
  invFun f := End.of fun a ↦ f.unop a
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' f g := MulOpposite.unop_injective <| funext fun a ↦ by simp [comp_apply]
  map_add' f g := MulOpposite.unop_injective <| funext fun a ↦ by simp [add_apply]

/-- Over a semisimple ring, the endomorphism rings of the model are semisimple: they are opposites
of finite products of matrix rings. -/
instance instIsSemisimpleRingEnd [IsSemisimpleRing R] (X : Model P) :
    IsSemisimpleRing (End X) :=
  (endRingEquiv X).symm.isSemisimpleRing

end CommRing

section Field

variable {k : Type v} [Field k] {N : FusionRules ι} {P : FSymbols k N}

/-- **Over a field, idempotents of the model split.** In each grade, an idempotent matrix of
rank `n` factors through the identity matrix of size `n`. -/
instance instIsIdempotentComplete : IsIdempotentComplete (Model P) := by
  refine ⟨fun X p hp ↦ ?_⟩
  have hpa (a : ι) : IsIdempotentElem (p a) := by
    rw [IsIdempotentElem, ← comp_apply, hp]
  -- In grade `a`, `p a = x a * y a` with `y a * x a = 1`, of size the rank of `p a`.
  choose x y hxy hyx using fun a ↦
    (Matrix.idempotentEquivalent_iff_exists_mul_eq (hpa a) .one).1 (hpa a).idempotentEquivalent_one
  refine ⟨⟨fun a ↦ ULift (Fin _)⟩, fun a ↦ (y a).submatrix ULift.down id,
    fun a ↦ (x a).submatrix id ULift.down, ?_, ?_⟩
  · ext1 a
    rw [comp_apply, id_apply, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hyx,
      Matrix.submatrix_one _ ULift.down_injective]
  · ext1 a
    rw [comp_apply, ← Matrix.submatrix_mul _ _ _ ULift.down _ Equiv.ulift.bijective, hxy,
      Matrix.submatrix_id_id]

/-- **Over a field, the model is abelian**, by Jannsen's criterion: it is additive, its
idempotents split, and its endomorphism rings are semisimple. Its addition of morphisms is the
given one, so the `k`-linear structure of the model is compatible with it. -/
instance instAbelian : Abelian (Model P) :=
  abelianOfIsSemisimpleRingEnd (Model P)

/-- Over a field, the one-point objects of the model are simple. -/
instance instSimpleSimple (a : ι) : Simple (simple P a) :=
  isSplitSimpleFamily_simple.simple a

/-- **Over a field, the model is a finite semisimple category.** -/
instance instIsFiniteSemisimpleCategory : IsFiniteSemisimpleCategory (Model P) :=
  isSplitSimpleFamily_simple.isFiniteSemisimpleCategory

/-- **The simple classes of the model over a field are indexed by `ι`**: `a` is sent to the class
of `simple a`, characterized by `TauCeti.FSymbols.Model.simpleClassesEquiv_eq_iff`. -/
def simpleClassesEquiv : ι ≃ SimpleClasses (Model P) :=
  isSplitSimpleFamily_simple.simpleClassesEquiv fun _ _ ⟨e⟩ ↦
    by_contra fun h ↦ (isEmpty_simple_iso h).false e

/-- The simple class indexed by `a` is the class of `simple a`. -/
theorem simpleClassesEquiv_eq_iff (a : ι) (T : SimpleClasses (Model P)) :
    simpleClassesEquiv a = T ↔ Nonempty (simple P a ≅ T.repr) :=
  isSplitSimpleFamily_simple.simpleClassesEquiv_eq_iff _ a T

end Field

end Model

end FSymbols

end TauCeti
