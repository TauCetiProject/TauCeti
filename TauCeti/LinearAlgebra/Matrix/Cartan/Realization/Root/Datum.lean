/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Evaluation
import TauCeti.LinearAlgebra.RootSystem.Base.CartanMatrix

/-!
# The realization of a based root datum

Let `P` be a root datum with weight lattice `X` and base `b`, and let `K` be a field of
characteristic zero. The additive maps `X → K` are the Lie algebra over `K` of the torus with
character lattice `X`. In this space a coroot `α^∨` is the map `x ↦ ⟨x, α^∨⟩`, and a root `α` is the
functional `v ↦ v α`. For the simple roots and coroots this is a realization of the transpose of the
Cartan matrix of `b`, because `b.cartanMatrix i j = ⟨αᵢ, αⱼ^∨⟩` while the rows of the matrix of a
realization are indexed by the coroots.

The roots of `P` need not span, as for the root datum of `GLₙ`, and there may be infinitely many of
them. The Cartan matrix may then be singular, but the simple roots and the simple coroots are still
independent over `K`, because by definition of a base they are independent over `ℤ`.

## Main definitions

* `RootPairing.Base.cartanRealization`: the realization of a based root datum.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §1.1 (realizations).
-/

public section

open Module
open scoped Matrix

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  (K : Type*) [Field K] [CharZero K] (b : P.Base)

/-- **The realization of a based root datum** on the space of additive maps from the weight lattice
to `K`: the simple coroots are the pairings with the coroots of the base, and the simple roots are
the evaluations at the roots of the base. -/
def cartanRealization :
    TauCeti.CartanRealization (b.cartanMatrixᵀ.map (Int.cast : ℤ → K)) (X →ₗ[ℤ] K) where
  coroot i := Algebra.linearMap ℤ K ∘ₗ P.coroot' i
  root i := LinearMap.applyₗ' K (P.root i)
  coroot_linearIndependent := .of_comp (LinearMap.ltoFun ℤ X K K) <| by
    convert b.linearIndepOn_coroot.linearIndependent.algebraMap_pairing (K := K)
      (LinearMap.IsPerfPair.bijective_right P.toLinearMap).injective using 2
    ext x
    simp
  -- Test the roots, as functionals on `X →ₗ[ℤ] K`, on the pairings with the elements of `Y`.
  root_linearIndependent := .of_comp
    (LinearMap.pi fun y ↦ Dual.eval K _ (Algebra.linearMap ℤ K ∘ₗ P.toLinearMap.flip y)) <| by
      convert b.linearIndepOn_root.linearIndependent.algebraMap_pairing (K := K)
        (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective using 2
      ext y
      simp
  root_coroot i j := by simp [cartanMatrix_apply_int]

/-- A simple coroot of the realization is the pairing with the coroot of the root datum. -/
@[simp]
theorem cartanRealization_coroot_apply (i : b.support) (x : X) :
    (b.cartanRealization K).coroot i x = (P.coroot' i x : K) := by
  simp [cartanRealization]

/-- A simple root of the realization is the evaluation at the root of the root datum. -/
@[simp]
theorem cartanRealization_root_apply (i : b.support) (v : X →ₗ[ℤ] K) :
    (b.cartanRealization K).root i v = v (P.root i) := by
  simp [cartanRealization]

end RootPairing.Base
