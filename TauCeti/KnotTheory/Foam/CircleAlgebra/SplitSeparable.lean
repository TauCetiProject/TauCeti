/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
import TauCeti.RingTheory.AdjoinRoot.ChineseRemainder

/-!
# The split separable circle algebra

The circle algebra of a polynomial `P` over a commutative ring `R` is `R[x]/(P)`. When `P` is
split separable with roots `roots : Fin N → R`, that is `P = ∏ i, (X - C (roots i))` and the
differences `roots i - roots j` of distinct roots are units, evaluation at the roots is an
`R`-algebra isomorphism `R[x]/(P) ≃ R^N`. This is the Chinese remainder theorem for the pairwise
coprime linear factors, `AdjoinRoot.equivPiOfPairwiseIsUnitSub`. The preimages of the standard
idempotents of `R^N` are orthogonal idempotents `e i` with sum `1` and `x * e i = roots i • e i`.

## Main definitions

* `TauCeti.circleAlgebra P`: the circle algebra `R[x]/(P)`.
* `TauCeti.IsSplitSeparable N P roots`: `P` is split separable with roots `roots : Fin N → R`.
* `TauCeti.circleAlgebraEval h`: evaluation at the roots, `R[x]/(P) →ₐ[R] R^N`.
* `TauCeti.circleAlgebraEquiv h`: evaluation at the roots, as an `R`-algebra isomorphism.
* `TauCeti.circleAlgebraIdempotent h i`: the idempotent of `R[x]/(P)` at the root `roots i`.

## Main statements

* `TauCeti.circleAlgebraEval_bijective`: evaluation at the roots is bijective.
* `TauCeti.toAlgHom_circleAlgebraEquiv`: the isomorphism is the evaluation at the roots.
* `TauCeti.root_mul_circleAlgebraIdempotent`: `x * e i = roots i • e i`.

## References

The decomposition of the circle algebras of all labels, with symmetric Lagrange idempotents, is
in the following sources; this file treats the circle algebra `R[x]/(P)`.

* Robert and Wagner, *A closed formula for the evaluation of sl_N-foams*, Definition 4.5.
* Ehrig, Tubbenhauer and Wedrich, *Functoriality of colored link homologies*, Lemma 2.28.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

variable (N : ℕ) {R : Type*} [CommRing R]

/-- The circle algebra `R[x]/(P)` of a polynomial `P`. -/
abbrev circleAlgebra (P : R[X]) : Type _ := AdjoinRoot P

/-- `P` is split separable with roots `roots : Fin N → R`: it is the product of the
`X - C (roots i)`, and differences of distinct roots are units. -/
structure IsSplitSeparable (P : R[X]) (roots : Fin N → R) : Prop where
  eq_prod : P = ∏ i, (X - C (roots i))
  isUnit_sub : ∀ i j, i ≠ j → IsUnit (roots i - roots j)

variable {N} {P : R[X]} {roots : Fin N → R}

/-- A split separable polynomial vanishes at the tuple of its roots in `R^N`. -/
theorem IsSplitSeparable.aeval_eq_zero (h : IsSplitSeparable N P roots) : aeval roots P = 0 := by
  funext j
  simp [h.eq_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ j)]

/-- Evaluation at the roots, `R[x]/(P) →ₐ[R] R^N`, sending `x` to the tuple of roots. -/
def circleAlgebraEval (h : IsSplitSeparable N P roots) : circleAlgebra P →ₐ[R] (Fin N → R) :=
  AdjoinRoot.liftAlgHom P (Algebra.ofId R (Fin N → R)) roots (by
    simpa [aeval_def] using h.aeval_eq_zero)

/-- Evaluation at the roots sends `x` to the tuple of roots. -/
@[simp] theorem circleAlgebraEval_root (h : IsSplitSeparable N P roots) :
    circleAlgebraEval h (AdjoinRoot.root P) = roots :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Evaluation at the roots of a split separable polynomial, as an `R`-algebra isomorphism
`R[x]/(P) ≃ₐ[R] R^N`. -/
def circleAlgebraEquiv (h : IsSplitSeparable N P roots) : circleAlgebra P ≃ₐ[R] (Fin N → R) :=
  AdjoinRoot.equivPiOfPairwiseIsUnitSub (fun i j hij ↦ h.isUnit_sub i j hij)
    (Associated.of_eq h.eq_prod)

/-- The isomorphism `circleAlgebraEquiv` sends the class of `q` to its values at the roots. -/
@[simp] theorem circleAlgebraEquiv_mk (h : IsSplitSeparable N P roots) (q : R[X]) (i : Fin N) :
    circleAlgebraEquiv h (AdjoinRoot.mk P q) i = q.eval (roots i) :=
  AdjoinRoot.equivPiOfPairwiseIsUnitSub_mk _ _ q i

/-- The isomorphism `circleAlgebraEquiv` sends `x` to the tuple of roots. -/
@[simp] theorem circleAlgebraEquiv_root (h : IsSplitSeparable N P roots) :
    circleAlgebraEquiv h (AdjoinRoot.root P) = roots :=
  AdjoinRoot.equivPiOfPairwiseIsUnitSub_root _ _

/-- The isomorphism `circleAlgebraEquiv`, as an algebra map, is the evaluation at the roots. -/
theorem toAlgHom_circleAlgebraEquiv (h : IsSplitSeparable N P roots) :
    (circleAlgebraEquiv h : circleAlgebra P →ₐ[R] Fin N → R) = circleAlgebraEval h :=
  AdjoinRoot.algHom_ext (by simp)

/-- The isomorphism `circleAlgebraEquiv` is the evaluation at the roots. -/
theorem coe_circleAlgebraEquiv (h : IsSplitSeparable N P roots) :
    ⇑(circleAlgebraEquiv h) = circleAlgebraEval h := by
  rw [← toAlgHom_circleAlgebraEquiv, AlgEquiv.coe_toAlgHom]

/-- Evaluation at the roots sends the class of `q` to its values at the roots. -/
@[simp] theorem circleAlgebraEval_mk (h : IsSplitSeparable N P roots) (q : R[X]) (i : Fin N) :
    circleAlgebraEval h (AdjoinRoot.mk P q) i = q.eval (roots i) := by
  rw [← coe_circleAlgebraEquiv, circleAlgebraEquiv_mk]

/-- **The split separable circle algebra**: evaluation at the roots is a bijection
`R[x]/(P) → R^N`. -/
theorem circleAlgebraEval_bijective (h : IsSplitSeparable N P roots) :
    Function.Bijective (circleAlgebraEval h) := by
  rw [← coe_circleAlgebraEquiv]
  exact (circleAlgebraEquiv h).bijective

/-- The idempotent of the circle algebra at the root `roots i`: the element that evaluates to `1`
at `roots i` and to `0` at the other roots. -/
def circleAlgebraIdempotent (h : IsSplitSeparable N P roots) (i : Fin N) : circleAlgebra P :=
  (circleAlgebraEquiv h).symm (Pi.single i 1)

/-- The idempotent at `roots i` evaluates to `1` at `roots i` and to `0` at the other roots. -/
@[simp] theorem circleAlgebraEquiv_circleAlgebraIdempotent (h : IsSplitSeparable N P roots)
    (i : Fin N) : circleAlgebraEquiv h (circleAlgebraIdempotent h i) = Pi.single i 1 :=
  (circleAlgebraEquiv h).apply_symm_apply _

/-- Each `circleAlgebraIdempotent h i` is idempotent. -/
theorem isIdempotentElem_circleAlgebraIdempotent (h : IsSplitSeparable N P roots) (i : Fin N) :
    IsIdempotentElem (circleAlgebraIdempotent h i) :=
  (circleAlgebraEquiv h).injective <| by simp [← Pi.single_mul]

/-- The idempotents at distinct roots are orthogonal. -/
theorem circleAlgebraIdempotent_mul_of_ne (h : IsSplitSeparable N P roots) {i j : Fin N}
    (hij : i ≠ j) : circleAlgebraIdempotent h i * circleAlgebraIdempotent h j = 0 :=
  (circleAlgebraEquiv h).injective <| by
    rw [map_mul, map_zero, circleAlgebraEquiv_circleAlgebraIdempotent,
      circleAlgebraEquiv_circleAlgebraIdempotent, ← Pi.single_mul_left, Pi.single_eq_of_ne hij,
      mul_zero, Pi.single_zero]

/-- The idempotents at the roots sum to `1`. -/
theorem sum_circleAlgebraIdempotent (h : IsSplitSeparable N P roots) :
    ∑ i, circleAlgebraIdempotent h i = 1 :=
  (circleAlgebraEquiv h).injective <| by simp [Finset.univ_sum_single, Pi.one_def]

/-- Multiplication by `x` acts on the idempotent at `roots i` as the scalar `roots i`. -/
theorem root_mul_circleAlgebraIdempotent (h : IsSplitSeparable N P roots) (i : Fin N) :
    AdjoinRoot.root P * circleAlgebraIdempotent h i =
      roots i • circleAlgebraIdempotent h i :=
  (circleAlgebraEquiv h).injective <| by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]

end TauCeti
