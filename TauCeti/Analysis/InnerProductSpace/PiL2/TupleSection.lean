/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Algebra.BigOperators.Fin

/-!
# Sections of arrays of finite tuples

An element of `PiLp 2 (fun _ : Fin (s + 1) → J ↦ S)` is an array of vectors indexed by tuples.
Fixing all coordinates of the tuple but one gives a section indexed by `Fin 1 → J`, and an
orthonormal basis of `S` reads such a section as scalar arrays. The inner product and squared
norm split as sums over these sections and over basis coordinates.

## Main definitions

* `PiLp.tupleSection`: the section obtained by fixing all coordinates but `i`.
* `PiLp.scalarComponent`: one basis coordinate of a singleton-tuple array.

## Main results

* `PiLp.inner_eq_sum_inner_tupleSection`, `PiLp.norm_sq_eq_sum_norm_sq_tupleSection`.
* `PiLp.inner_eq_sum_inner_scalarComponent`, `PiLp.norm_sq_eq_sum_norm_sq_scalarComponent`.
-/

public section


namespace PiLp

open scoped InnerProductSpace

variable {𝕜 J S : Type*} [RCLike 𝕜] {s : ℕ}
section Module
variable [AddCommGroup S] [Module 𝕜 S]

/-- Take a section of an array of finite tuples by fixing all but coordinate `i`. -/
def tupleSection (i : Fin (s + 1)) (w : Fin s → J) :
    PiLp 2 (fun _ : Fin (s + 1) → J ↦ S) →ₗ[𝕜] PiLp 2 (fun _ : Fin 1 → J ↦ S) :=
  (WithLp.linearEquiv 2 𝕜 _).symm.toLinearMap.comp
    ((LinearMap.funLeft 𝕜 S (fun p : Fin 1 → J ↦
      i.insertNth (p 0) w)).comp (WithLp.linearEquiv 2 𝕜 _).toLinearMap)

/-- A section evaluates the array after inserting the free coordinate. -/
@[simp]
theorem tupleSection_apply (i : Fin (s + 1)) (w : Fin s → J)
    (z : PiLp 2 (fun _ : Fin (s + 1) → J ↦ S))
    (p : Fin 1 → J) : tupleSection (𝕜 := 𝕜) i w z p = z (i.insertNth (p 0) w) := (rfl)

end Module
variable [NormedAddCommGroup S] [InnerProductSpace 𝕜 S]

/-- Read one basis coordinate across a singleton-tuple array. -/
def scalarComponent {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ 𝕜 S) (k : κ) :
    PiLp 2 (fun _ : Fin 1 → J ↦ S) →ₗ[𝕜] EuclideanSpace 𝕜 J where
  toFun z := WithLp.toLp 2 fun p ↦ b.repr (z (fun _ ↦ p)) k
  map_add' z v := by
    apply WithLp.ofLp_injective 2
    funext p
    simp only [WithLp.ofLp_add, Pi.add_apply, map_add]
  map_smul' c z := by
    apply WithLp.ofLp_injective 2
    funext p
    simp only [WithLp.ofLp_smul, Pi.smul_apply, map_smul, RingHom.id_apply]

/-- A scalar component evaluates the basis coordinate at the constant tuple. -/
@[simp]
theorem scalarComponent_apply {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ 𝕜 S)
    (k : κ) (z : PiLp 2 (fun _ : Fin 1 → J ↦ S)) (p : J) :
    scalarComponent b k z p = b.repr (z (fun _ ↦ p)) k := (rfl)

variable [Fintype J]

/-- The inner product is the sum of the inner products on the coordinate sections. -/
theorem inner_eq_sum_inner_tupleSection (i : Fin (s + 1))
    (z v : PiLp 2 (fun _ : Fin (s + 1) → J ↦ S)) :
    ⟪z, v⟫_𝕜 = ∑ w, ⟪tupleSection (𝕜 := 𝕜) i w z, tupleSection (𝕜 := 𝕜) i w v⟫_𝕜 := by
  simp only [PiLp.inner_apply, tupleSection_apply]
  rw [Fintype.sum_fin_tuple_insertNth i]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  exact (Equiv.sum_comp (Equiv.funUnique (Fin 1) J)
    (fun p ↦ ⟪z (i.insertNth p w), v (i.insertNth p w)⟫_𝕜)).symm

/-- The squared norm is the sum of the squared norms of the coordinate sections. -/
theorem norm_sq_eq_sum_norm_sq_tupleSection (i : Fin (s + 1))
    (z : PiLp 2 (fun _ : Fin (s + 1) → J ↦ S)) :
    ‖z‖ ^ 2 = ∑ w, ‖tupleSection (𝕜 := 𝕜) i w z‖ ^ 2 := by
  simp_rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
  rw [inner_eq_sum_inner_tupleSection (𝕜 := 𝕜) i z z, map_sum]

/-- The inner product is the sum of the inner products over basis coordinates. -/
theorem inner_eq_sum_inner_scalarComponent {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ 𝕜 S) (z v : PiLp 2 (fun _ : Fin 1 → J ↦ S)) :
    ⟪z, v⟫_𝕜 = ∑ k, ⟪scalarComponent b k z, scalarComponent b k v⟫_𝕜 := by
  simp only [PiLp.inner_apply, scalarComponent_apply]
  rw [Finset.sum_comm, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) J).symm
    (fun p ↦ ⟪z p, v p⟫_𝕜)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← PiLp.inner_apply, b.repr.inner_map_map]
  -- The coordinate is evaluation at the constant Fin 1 index.
  rfl

/-- The squared norm is the sum of the squared norms over basis coordinates. -/
theorem norm_sq_eq_sum_norm_sq_scalarComponent {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ 𝕜 S) (z : PiLp 2 (fun _ : Fin 1 → J ↦ S)) :
    ‖z‖ ^ 2 = ∑ k, ‖scalarComponent b k z‖ ^ 2 := by
  simp_rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
  rw [inner_eq_sum_inner_scalarComponent b z z, map_sum]

end PiLp
