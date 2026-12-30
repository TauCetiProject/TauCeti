/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.PurelyInseparable.Tower

/-!
# Separable and inseparable degrees in towers

In a tower `K → E → L` of fields whose lower map `algebraMap K E` is onto, `E` carries no more
information over `K` than `K` itself does, so the degree of `L` is the same whichever of the two
it is measured over. This file records that for the separable and inseparable degrees; for
`Module.finrank` it is the special case of `Algebra.finrank_eq_of_equiv_equiv` along the ring
isomorphism `K ≃+* E` and the identity of `L`.

The hypothesis is surjectivity rather than bijectivity because a map of fields is automatically
injective; and it is stated for an arbitrary tower rather than for a specific construction, so
that a caller with any surjectively-presented intermediate field can use it.

The inseparable degree is a natural number that is zero for a transcendental extension
(`TauCeti.Field.isAlgebraic_of_finInsepDegree_ne_zero`), so Mathlib's tower law for the inseparable
degree over an algebraic lower step holds in every tower.

## Main results

* `TauCeti.Field.isAlgebraic_of_finInsepDegree_ne_zero`: an extension with `[L : K]_i ≠ 0` is
  algebraic.
* `TauCeti.Field.finInsepDegree_mul_finInsepDegree`: `[E : K]_i · [L : E]_i = [L : K]_i` in every
  tower.
* `Field.finSepDegree_eq_of_surjective`: `[L : E]_s = [L : K]_s`.
* `Field.finInsepDegree_eq_of_surjective`: `[L : E]_i = [L : K]_i`.
-/

public section

variable {K L : Type*} [Field K] [Field L]

namespace TauCeti

/-- **A transcendental extension has inseparable degree zero** (as a natural number): `L` then has
infinite degree over the separable closure of `K` in it. -/
theorem Field.isAlgebraic_of_finInsepDegree_ne_zero [Algebra K L]
    (h : Field.finInsepDegree K L ≠ 0) : Algebra.IsAlgebraic K L := by
  have : FiniteDimensional (separableClosure K L) L := .of_finrank_pos (Nat.pos_of_ne_zero h)
  have : Algebra.IsAlgebraic (separableClosure K L) L := .of_finite _ _
  exact .trans K (separableClosure K L) L

/-- **The tower law for the inseparable degree**, as a natural number, in an arbitrary tower
`K → E → L`. If `E / K` is transcendental, both sides are zero. -/
theorem Field.finInsepDegree_mul_finInsepDegree (E : Type*) [Field E] [Algebra K L] [Algebra K E]
    [Algebra E L] [IsScalarTower K E L] :
    Field.finInsepDegree K E * Field.finInsepDegree E L = Field.finInsepDegree K L := by
  by_cases hE : Algebra.IsAlgebraic K E
  · exact Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic K E L
  · rw [not_ne_iff.1 (mt Field.isAlgebraic_of_finInsepDegree_ne_zero hE), zero_mul, eq_comm]
    by_contra h
    have := Field.isAlgebraic_of_finInsepDegree_ne_zero h
    exact hE (.tower_bot K E L)

end TauCeti

/-- **The separable degree is unchanged by a surjective base change.** Use this to move a
separable degree between an intermediate field and a field presented as mapping onto it. -/
theorem Field.finSepDegree_eq_of_surjective {E : Type*} [Field E] [Algebra K L] [Algebra K E]
    [Algebra E L] [IsScalarTower K E L] (hsurj : Function.Surjective (algebraMap K E)) :
    Field.finSepDegree E L = Field.finSepDegree K L := by
  -- an `L`-embedding is `E`-linear exactly when it is `K`-linear, so the embedding sets agree
  unfold Field.finSepDegree
  exact Nat.card_congr (AlgHom.extendScalarsOfSurjective hsurj).symm

/-- **The inseparable degree is unchanged by a surjective base change.** The inseparable
counterpart of `Field.finSepDegree_eq_of_surjective`, for the same tower. -/
theorem Field.finInsepDegree_eq_of_surjective {E : Type*} [Field E] [Algebra K L] [Algebra K E]
    [Algebra E L] [IsScalarTower K E L] (hsurj : Function.Surjective (algebraMap K E)) :
    Field.finInsepDegree E L = Field.finInsepDegree K L := by
  -- `K → E` is an isomorphism, so the lower step has inseparable degree one and the tower law
  -- leaves the upper step alone
  have := Algebra.isIntegral_of_surjective hsurj
  rw [← Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic K E L,
    ← Field.finInsepDegree_eq_of_equiv K K E
      (.ofBijective (Algebra.ofId K E) ⟨(algebraMap K E).injective, hsurj⟩),
    Field.finInsepDegree_self, one_mul]
