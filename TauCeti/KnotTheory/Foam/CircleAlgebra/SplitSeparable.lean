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
split separable with roots `λ : Fin N → R`, that is `P = ∏ i, (X - C (λ i))` and the differences
`λ i - λ j` of distinct roots are units, evaluation at the roots is an `R`-algebra isomorphism
`R[x]/(P) ≃ R^N`. This is the Chinese remainder theorem for the pairwise coprime linear factors,
`AdjoinRoot.equivPiOfPairwiseIsUnitSub`.

## Main definitions

* `TauCeti.circleAlgebra P`: the circle algebra `R[x]/(P)`.
* `TauCeti.IsSplitSeparable N P λ`: `P` is split separable with roots `λ : Fin N → R`.
* `TauCeti.circleAlgebraEval h`: evaluation at the roots, `R[x]/(P) →ₐ[R] R^N`.
* `TauCeti.circleAlgebraEquiv h`: evaluation at the roots, as an `R`-algebra isomorphism.

## Main statements

* `TauCeti.circleAlgebraEval_bijective`: evaluation at the roots is bijective.
* `TauCeti.coe_circleAlgebraEquiv`: the isomorphism is the evaluation at the roots.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The circle algebra `R[x]/(P)` of a polynomial `P`. -/
abbrev circleAlgebra (P : R[X]) : Type _ := AdjoinRoot P

variable (N : ℕ)

/-- `P` is split separable with roots `roots : Fin N → R`: it is the product of the
`X - C (roots i)`, and differences of distinct roots are units. -/
structure IsSplitSeparable (P : R[X]) (roots : Fin N → R) : Prop where
  eq_prod : P = ∏ i, (X - C (roots i))
  isUnit_sub : ∀ i j, i ≠ j → IsUnit (roots i - roots j)

variable {N}

/-- A split separable polynomial vanishes at the tuple of its roots in `R^N`. -/
theorem IsSplitSeparable.aeval_eq_zero {P : R[X]} {roots : Fin N → R}
    (h : IsSplitSeparable N P roots) : aeval roots P = 0 := by
  funext j
  simp [h.eq_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ j)]

/-- Evaluation at the roots, `R[x]/(P) →ₐ[R] R^N`, sending `x` to the tuple of roots. -/
noncomputable def circleAlgebraEval {P : R[X]} {roots : Fin N → R}
    (h : IsSplitSeparable N P roots) : circleAlgebra P →ₐ[R] (Fin N → R) :=
  AdjoinRoot.liftAlgHom P (Algebra.ofId R (Fin N → R)) roots (by
    simpa [aeval_def] using h.aeval_eq_zero)

/-- Evaluation at the roots sends `x` to the tuple of roots. -/
@[simp] theorem circleAlgebraEval_root {P : R[X]} {roots : Fin N → R}
    (h : IsSplitSeparable N P roots) : circleAlgebraEval h (AdjoinRoot.root P) = roots :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Evaluation at the roots of a split separable polynomial, as an `R`-algebra isomorphism
`R[x]/(P) ≃ₐ[R] R^N`. -/
noncomputable def circleAlgebraEquiv {P : R[X]} {roots : Fin N → R}
    (h : IsSplitSeparable N P roots) : circleAlgebra P ≃ₐ[R] (Fin N → R) :=
  AdjoinRoot.equivPiOfPairwiseIsUnitSub (fun i j hij ↦ h.isUnit_sub i j hij)
    (Associated.of_eq h.eq_prod)

/-- The isomorphism `circleAlgebraEquiv` sends the class of `q` to its values at the roots. -/
@[simp] theorem circleAlgebraEquiv_mk {P : R[X]} {roots : Fin N → R}
    (h : IsSplitSeparable N P roots) (q : R[X]) :
    circleAlgebraEquiv h (AdjoinRoot.mk P q) = fun i ↦ q.eval (roots i) :=
  AdjoinRoot.equivPiOfPairwiseIsUnitSub_mk _ _ q

/-- The isomorphism `circleAlgebraEquiv` sends `x` to the tuple of roots. -/
@[simp] theorem circleAlgebraEquiv_root {P : R[X]} {roots : Fin N → R}
    (h : IsSplitSeparable N P roots) : circleAlgebraEquiv h (AdjoinRoot.root P) = roots :=
  AdjoinRoot.equivPiOfPairwiseIsUnitSub_root _ _

/-- The isomorphism `circleAlgebraEquiv` is the evaluation at the roots. -/
theorem coe_circleAlgebraEquiv {P : R[X]} {roots : Fin N → R}
    (h : IsSplitSeparable N P roots) : ⇑(circleAlgebraEquiv h) = circleAlgebraEval h := by
  have he : (circleAlgebraEquiv h : circleAlgebra P →ₐ[R] Fin N → R) = circleAlgebraEval h :=
    AdjoinRoot.algHom_ext (by simp)
  rw [← he, AlgEquiv.coe_toAlgHom]

/-- Evaluation at the roots sends the class of `q` to its values at the roots. -/
@[simp] theorem circleAlgebraEval_mk {P : R[X]} {roots : Fin N → R}
    (h : IsSplitSeparable N P roots) (q : R[X]) :
    circleAlgebraEval h (AdjoinRoot.mk P q) = fun i ↦ q.eval (roots i) := by
  rw [← coe_circleAlgebraEquiv, circleAlgebraEquiv_mk]

/-- **The split separable circle algebra**: evaluation at the roots is a bijection
`R[x]/(P) → R^N`. -/
theorem circleAlgebraEval_bijective {P : R[X]} {roots : Fin N → R}
    (h : IsSplitSeparable N P roots) : Function.Bijective (circleAlgebraEval h) := by
  rw [← coe_circleAlgebraEquiv]
  exact (circleAlgebraEquiv h).bijective

end TauCeti
