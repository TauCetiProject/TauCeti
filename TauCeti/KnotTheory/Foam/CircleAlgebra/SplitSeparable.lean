/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.Algebra.Algebra.Pi
import TauCeti.RingTheory.AdjoinRoot.ChineseRemainder

/-!
# The split separable circle algebra

The circle algebra of a polynomial `P` over a commutative ring `R` is `R[x]/(P)`, that is
`AdjoinRoot P`. When `P` is split separable with roots `roots : Fin N → R`, that is
`P = ∏ i, (X - C (roots i))` and the differences `roots i - roots j` of distinct roots are units,
evaluation at the roots is an `R`-algebra isomorphism `R[x]/(P) ≃ R^N`. This is the Chinese
remainder theorem for the pairwise coprime linear factors,
`AdjoinRoot.equivPiOfPairwiseIsUnitSub`. The preimages of the standard idempotents of `R^N` are
a complete system of orthogonal idempotents `e i` of `R[x]/(P)`, and `x * e i = roots i • e i`.

## Main definitions

* `TauCeti.IsSplitSeparable N P roots`: `P` is split separable with roots `roots : Fin N → R`.
* `TauCeti.IsSplitSeparable.evalAlgHom h`: evaluation at the roots, `R[x]/(P) →ₐ[R] R^N`.
* `TauCeti.IsSplitSeparable.equivPi h`: evaluation at the roots, as an `R`-algebra isomorphism.
* `TauCeti.IsSplitSeparable.idempotent h i`: the idempotent of `R[x]/(P)` at the root `roots i`.

## Main statements

* `TauCeti.IsSplitSeparable.evalAlgHom_bijective`: evaluation at the roots is bijective.
* `TauCeti.IsSplitSeparable.toAlgHom_equivPi`: the isomorphism is the evaluation at the roots.
* `TauCeti.IsSplitSeparable.completeOrthogonalIdempotents_idempotent`: the idempotents at the
  roots are a complete system of orthogonal idempotents.
* `TauCeti.IsSplitSeparable.root_mul_idempotent`: `x * e i = roots i • e i`.
* `TauCeti.IsSplitSeparable.of_eq_prod_of_isUnit_derivative`: a product of linear factors whose
  derivative evaluates to a unit at each root is split separable.
* `TauCeti.isSplitSeparable_X_pow_sub_one`: `X^N - 1` is split separable over any domain
  containing a primitive `N`-th root of unity in which `N` is a unit.

## References

The decomposition of the circle algebras of all labels, with symmetric Lagrange idempotents, is
in the following sources; this file treats the circle algebra `R[x]/(P)`.

* L.-H. Robert, E. Wagner, *A closed formula for the evaluation of sl_N-foams*, Quantum Topol. 11
  (2020), 411-487, cited in the numbering of arXiv:1702.04140v3: Definition 4.5.
* M. Ehrig, D. Tubbenhauer, P. Wedrich, *Functoriality of colored link homologies*, Proc. Lond.
  Math. Soc. 117 (2018), 996-1040, cited in the numbering of arXiv:1703.06691v2: Lemma 2.28.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

variable (N : ℕ) {R : Type*} [CommRing R]

/-- `P` is split separable with roots `roots : Fin N → R`: it is the product of the
`X - C (roots i)`, and differences of distinct roots are units. -/
structure IsSplitSeparable (P : R[X]) (roots : Fin N → R) : Prop where
  eq_prod : P = ∏ i, (X - C (roots i))
  isUnit_sub : ∀ i j, i ≠ j → IsUnit (roots i - roots j)

variable {N} {P : R[X]} {roots : Fin N → R}

namespace IsSplitSeparable

/-- A split separable polynomial vanishes at the tuple of its roots in `R^N`. -/
theorem aeval_eq_zero (h : IsSplitSeparable N P roots) : aeval roots P = 0 := by
  funext j
  simp [h.eq_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ j)]

/-- Evaluation at the roots, `R[x]/(P) →ₐ[R] R^N`, sending `x` to the tuple of roots. -/
def evalAlgHom (h : IsSplitSeparable N P roots) : AdjoinRoot P →ₐ[R] (Fin N → R) :=
  AdjoinRoot.liftAlgHom P (Algebra.ofId R (Fin N → R)) roots (by
    simpa [aeval_def] using h.aeval_eq_zero)

/-- Evaluation at the roots sends `x` to the tuple of roots. -/
@[simp] theorem evalAlgHom_root (h : IsSplitSeparable N P roots) :
    h.evalAlgHom (AdjoinRoot.root P) = roots :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Evaluation at the roots of a split separable polynomial, as an `R`-algebra isomorphism
`R[x]/(P) ≃ₐ[R] R^N`. -/
def equivPi (h : IsSplitSeparable N P roots) : AdjoinRoot P ≃ₐ[R] (Fin N → R) :=
  AdjoinRoot.equivPiOfPairwiseIsUnitSub (fun i j hij ↦ h.isUnit_sub i j hij)
    (Associated.of_eq h.eq_prod)

/-- The isomorphism `equivPi` sends the class of `q` to its values at the roots. -/
@[simp] theorem equivPi_mk (h : IsSplitSeparable N P roots) (q : R[X]) (i : Fin N) :
    h.equivPi (AdjoinRoot.mk P q) i = q.eval (roots i) :=
  AdjoinRoot.equivPiOfPairwiseIsUnitSub_mk _ _ q i

/-- The isomorphism `equivPi` sends `x` to the tuple of roots. -/
@[simp] theorem equivPi_root (h : IsSplitSeparable N P roots) :
    h.equivPi (AdjoinRoot.root P) = roots :=
  AdjoinRoot.equivPiOfPairwiseIsUnitSub_root _ _

/-- The isomorphism `equivPi`, as an algebra map, is the evaluation at the roots. -/
theorem toAlgHom_equivPi (h : IsSplitSeparable N P roots) :
    (h.equivPi : AdjoinRoot P →ₐ[R] Fin N → R) = h.evalAlgHom :=
  AdjoinRoot.algHom_ext (by simp)

/-- The isomorphism `equivPi` is the evaluation at the roots. -/
theorem coe_equivPi (h : IsSplitSeparable N P roots) : ⇑h.equivPi = h.evalAlgHom := by
  rw [← toAlgHom_equivPi, AlgEquiv.coe_toAlgHom]

/-- Evaluation at the roots sends the class of `q` to its values at the roots. -/
@[simp] theorem evalAlgHom_mk (h : IsSplitSeparable N P roots) (q : R[X]) (i : Fin N) :
    h.evalAlgHom (AdjoinRoot.mk P q) i = q.eval (roots i) := by
  rw [← coe_equivPi, equivPi_mk]

/-- **The split separable circle algebra**: evaluation at the roots is a bijection
`R[x]/(P) → R^N`. -/
theorem evalAlgHom_bijective (h : IsSplitSeparable N P roots) :
    Function.Bijective h.evalAlgHom := by
  rw [← coe_equivPi]
  exact h.equivPi.bijective

/-- The idempotent of `R[x]/(P)` at the root `roots i`: the element that evaluates to `1` at
`roots i` and to `0` at the other roots. -/
def idempotent (h : IsSplitSeparable N P roots) (i : Fin N) : AdjoinRoot P :=
  h.equivPi.symm (Pi.single i 1)

/-- The idempotent at `roots i` evaluates to `1` at `roots i` and to `0` at the other roots. -/
@[simp] theorem equivPi_idempotent (h : IsSplitSeparable N P roots) (i : Fin N) :
    h.equivPi (h.idempotent i) = Pi.single i 1 :=
  h.equivPi.apply_symm_apply _

/-- The idempotents at the roots are a complete system of orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_idempotent (h : IsSplitSeparable N P roots) :
    CompleteOrthogonalIdempotents h.idempotent :=
  (CompleteOrthogonalIdempotents.single fun _ : Fin N ↦ R).map h.equivPi.symm.toRingHom

/-- Multiplication by `x` acts on the idempotent at `roots i` as the scalar `roots i`. -/
theorem root_mul_idempotent (h : IsSplitSeparable N P roots) (i : Fin N) :
    AdjoinRoot.root P * h.idempotent i = roots i • h.idempotent i := by
  rw [idempotent, AlgEquiv.mul_symm_single_one, equivPi_root, Algebra.smul_def]

/-- A polynomial that factors as `∏ i, (X - C (roots i))` and whose derivative evaluates to a
unit at every root is split separable. -/
theorem of_eq_prod_of_isUnit_derivative
    (hprod : P = ∏ i, (X - C (roots i)))
    (hd : ∀ i, IsUnit (P.derivative.eval (roots i))) :
    IsSplitSeparable N P roots where
  eq_prod := hprod
  isUnit_sub i j hij := by
    have hnodal : P.derivative.eval (roots i) =
        ∏ k ∈ Finset.univ.erase i, (roots i - roots k) := by
      rw [hprod]
      have h := Lagrange.eval_nodal_derivative_eval_node_eq (s := Finset.univ)
        (v := roots) (Finset.mem_univ i)
      rwa [Lagrange.eval_nodal] at h
    have hunit_prod : IsUnit (∏ k ∈ Finset.univ.erase i, (roots i - roots k)) := by
      rw [← hnodal]
      exact hd i
    exact (IsUnit.prod_iff.mp hunit_prod) j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)

end IsSplitSeparable

/-- If `X^N - 1 = ∏ i : Fin N, (X - C (ζ^i))` in `R[X]` and `N` is a unit in `R`, then `X^N - 1`
is split separable with roots `ζ^i`. -/
theorem isSplitSeparable_X_pow_sub_one_of_eq_prod {N : ℕ} {ζ : R}
    (hprod : (X ^ N - 1 : R[X]) = ∏ i : Fin N, (X - C (ζ ^ i.val)))
    (hu : IsUnit (N : R)) :
    IsSplitSeparable N (X ^ N - 1) (fun i : Fin N ↦ ζ ^ i.val) := by
  refine IsSplitSeparable.of_eq_prod_of_isUnit_derivative hprod fun i ↦ ?_
  simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul, eval_C,
    eval_pow, eval_X]
  rcases eq_or_ne N 1 with rfl | hN1
  · simp
  · have hlt : 1 < N := by have := i.isLt; omega
    have hζN : ζ ^ N = 1 := by
      have h1 := congrArg (eval ζ) hprod
      have hzero : (∏ k : Fin N, (ζ - ζ ^ k.val)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨1, hlt⟩ : Fin N)) (by simp)
      simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C, hzero] at h1
      exact sub_eq_zero.mp h1
    have hζunit : IsUnit ζ := by
      refine IsUnit.of_mul_eq_one (ζ ^ (N - 1)) ?_
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 0 < N), hζN]
    exact hu.mul ((hζunit.pow i.val).pow (N - 1))

/-- Over any domain containing a primitive `N`-th root of unity `ζ` in which `N` is a unit,
`X^N - 1` is split separable with roots `ζ^i`. -/
theorem isSplitSeparable_X_pow_sub_one [IsDomain R] {N : ℕ} (hN : 0 < N) {ζ : R}
    (hζ : IsPrimitiveRoot ζ N) (hu : IsUnit (N : R)) :
    IsSplitSeparable N (X ^ N - 1) (fun i : Fin N ↦ ζ ^ i.val) := by
  classical
  refine isSplitSeparable_X_pow_sub_one_of_eq_prod ?_ hu
  rw [X_pow_sub_one_eq_prod hN hζ]
  have hinj : Function.Injective (fun i : Fin N ↦ ζ ^ i.val) := fun a b hab ↦
    Fin.ext (hζ.injOn_pow (Finset.mem_range.mpr a.isLt) (Finset.mem_range.mpr b.isLt) hab)
  have himg : (Finset.univ : Finset (Fin N)).image (fun i : Fin N ↦ ζ ^ i.val) =
      nthRootsFinset N (1 : R) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [mem_nthRootsFinset hN, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [hζ.card_nthRootsFinset, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  rw [← himg, Finset.prod_image fun _ _ _ _ hab ↦ hinj hab]

end TauCeti
