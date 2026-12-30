/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Basic
import TauCeti.LinearAlgebra.RootSystem.Base.CartanMatrix

/-!
# The realization of a based root datum

Let `P` be a root datum with finitely many roots, weight lattice `X` and base `b`, and let `K` be a
field of characteristic zero. The additive maps `X → K` are the Lie algebra over `K` of the torus
with character lattice `X`. In this space a coroot `α^∨` is the map `x ↦ ⟨x, α^∨⟩`, and a root `α`
is the functional `v ↦ v α`. For the simple roots and coroots this is a realization of the transpose
of the Cartan matrix of `b`, because `b.cartanMatrix i j = ⟨αᵢ, αⱼ^∨⟩` while the rows of the matrix
of a realization are indexed by the coroots.

The roots of `P` need not span, as for the root datum of `GLₙ`.

## Main definitions

* `RootPairing.Base.cartanRealization`: the realization of a based root datum.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §1.1 (realizations).
-/

public section

open Module
open scoped Matrix

namespace RootPairing.Base

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  (K : Type*) [Field K] [CharZero K] (b : P.Base)

/-- Vectors and functionals that pair by the pairings of the simple coroots and the simple roots are
linearly independent, because the Cartan matrix is nondegenerate. -/
private theorem linearIndependent_of_apply_eq_pairing {V : Type*} [AddCommGroup V] [Module K V]
    {c : b.support → V} {a : b.support → Dual K V} (h : ∀ i j, a i (c j) = (P.pairing i j : K)) :
    LinearIndependent K c ∧ LinearIndependent K a := by
  classical
  let := Fintype.ofFinite b.support
  have hdet : (b.cartanMatrix.map (Int.cast : ℤ → K)).det ≠ 0 := by
    rw [← Int.coe_castRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa using Matrix.nondegenerate_iff_det_ne_zero.mp b.cartanMatrix_nondegenerate'
  constructor
  · refine .of_comp (LinearMap.pi a) ?_
    convert Matrix.linearIndependent_cols_of_det_ne_zero hdet using 1
    ext j i
    simp [h, cartanMatrix_apply_int]
  · refine .of_comp (LinearMap.pi fun j ↦ Dual.eval K V (c j)) ?_
    convert Matrix.linearIndependent_rows_of_det_ne_zero hdet using 1
    ext i j
    simp [h, cartanMatrix_apply_int]

/-- **The realization of a based root datum** on the space of additive maps from the weight lattice
to `K`: the simple coroots are the pairings with the coroots of the base, and the simple roots are
the evaluations at the roots of the base. -/
def cartanRealization :
    TauCeti.CartanRealization (b.cartanMatrixᵀ.map (Int.cast : ℤ → K)) (X →ₗ[ℤ] K) where
  coroot i := Algebra.linearMap ℤ K ∘ₗ P.coroot' i
  root i := LinearMap.applyₗ' K (P.root i)
  coroot_linearIndependent :=
    (linearIndependent_of_apply_eq_pairing K b
      (a := fun i ↦ LinearMap.applyₗ' K (P.root i)) fun i j ↦ by simp).1
  root_linearIndependent :=
    (linearIndependent_of_apply_eq_pairing K b
      (c := fun i ↦ Algebra.linearMap ℤ K ∘ₗ P.coroot' i) fun i j ↦ by simp).2
  root_coroot i j := by simp [cartanMatrix_apply_int]

/-- A simple coroot of the realization is the pairing with the coroot of the root datum. -/
@[simp]
theorem cartanRealization_coroot_apply (i : b.support) (x : X) :
    (b.cartanRealization K).coroot i x = (P.coroot' i x : K) := (rfl)

/-- A simple root of the realization is the evaluation at the root of the root datum. -/
@[simp]
theorem cartanRealization_root_apply (i : b.support) (v : X →ₗ[ℤ] K) :
    (b.cartanRealization K).root i v = v (P.root i) := (rfl)

end RootPairing.Base
