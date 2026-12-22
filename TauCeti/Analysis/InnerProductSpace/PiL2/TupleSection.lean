/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Algebra.BigOperators.Fin

/-!
# Sections of arrays indexed by finite tuples

An element of `PiLp 2 (fun _ : Fin (s + 1) → J ↦ S)` is an array of vectors in `S` indexed by
tuples. Fixing all entries of the tuple but one gives a section, indexed by the free entry as a
one-entry tuple `Fin 1 → J`. An orthonormal basis of `S` turns an array of vectors, over any index
type, into one scalar array for each basis vector. The inner product and the squared norm split as
sums over the sections, and as sums over the basis vectors.

These identities reduce estimates on arrays of the type of `S ⊗ V^{⊗(s+1)}`, with `J` indexing a
basis of `V`, to estimates on a single tensor slot, one coordinate of `S` at a time.

## Main definitions

* `PiLp.tupleSection`: the section obtained by fixing all entries of the tuple but the `i`th.
* `OrthonormalBasis.scalarComponent`: the array of the `k`th coordinates of an array of vectors.

## Main results

* `PiLp.inner_eq_sum_inner_tupleSection`, `PiLp.norm_sq_eq_sum_norm_sq_tupleSection`: the inner
  product and the squared norm as sums over sections.
* `OrthonormalBasis.inner_eq_sum_inner_scalarComponent`,
  `OrthonormalBasis.norm_sq_eq_sum_norm_sq_scalarComponent`: the same as sums over basis vectors.
-/

public section

open scoped InnerProductSpace

namespace PiLp

variable {J S : Type*} {s : ℕ}

section Module

variable (R : Type*) [Semiring R] [AddCommGroup S] [Module R S]

/-- The section along coordinate `i` of an array indexed by tuples `Fin (s + 1) → J`: the entries
other than the `i`th are fixed to be `w`, and the result is indexed by the free entry, as a
one-entry tuple `Fin 1 → J`, so that it is again an array indexed by tuples. -/
def tupleSection (i : Fin (s + 1)) (w : Fin s → J) :
    PiLp 2 (fun _ : Fin (s + 1) → J ↦ S) →ₗ[R] PiLp 2 (fun _ : Fin 1 → J ↦ S) :=
  (WithLp.linearEquiv 2 R _).symm.toLinearMap.comp
    ((LinearMap.funLeft R S (fun p : Fin 1 → J ↦
      i.insertNth (p 0) w)).comp (WithLp.linearEquiv 2 R _).toLinearMap)

/-- The section evaluates the array at the tuple with the free entry inserted at position `i`. -/
@[simp]
theorem tupleSection_apply (i : Fin (s + 1)) (w : Fin s → J)
    (z : PiLp 2 (fun _ : Fin (s + 1) → J ↦ S))
    (p : Fin 1 → J) : tupleSection R i w z p = z (i.insertNth (p 0) w) := (rfl)

end Module

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [Fintype J]

/-- The inner product of two arrays is the sum, over the fixed entries `w`, of the inner products
of their sections along coordinate `i`. -/
theorem inner_eq_sum_inner_tupleSection (i : Fin (s + 1))
    (z v : PiLp 2 (fun _ : Fin (s + 1) → J ↦ S)) :
    ⟪z, v⟫_𝕜 = ∑ w, ⟪tupleSection 𝕜 i w z, tupleSection 𝕜 i w v⟫_𝕜 := by
  simp only [PiLp.inner_apply, tupleSection_apply]
  rw [Fintype.sum_piFinSuccAbove i]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← (Equiv.funUnique (Fin 1) J).sum_comp]
  simp only [Equiv.funUnique_apply, Fin.default_eq_zero]

variable (𝕜) in
/-- The squared norm of an array is the sum, over the fixed entries `w`, of the squared norms of
its sections along coordinate `i`. -/
theorem norm_sq_eq_sum_norm_sq_tupleSection (i : Fin (s + 1))
    (z : PiLp 2 (fun _ : Fin (s + 1) → J ↦ S)) :
    ‖z‖ ^ 2 = ∑ w, ‖tupleSection 𝕜 i w z‖ ^ 2 := by
  simp_rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
  rw [inner_eq_sum_inner_tupleSection i z z, map_sum]

end PiLp

namespace OrthonormalBasis

variable {𝕜 ι κ S : Type*} [RCLike 𝕜] [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [Fintype κ]

/-- The scalar array of the `k`th coordinates, in the orthonormal basis `b` of `S`, of an array of
vectors in `S`. -/
def scalarComponent (b : OrthonormalBasis κ 𝕜 S) (k : κ) :
    PiLp 2 (fun _ : ι ↦ S) →ₗ[𝕜] EuclideanSpace 𝕜 ι where
  toFun z := WithLp.toLp 2 fun p ↦ b.repr (z p) k
  map_add' z v := by
    ext p
    simp only [PiLp.add_apply, map_add]
  map_smul' c z := by
    ext p
    simp only [PiLp.smul_apply, map_smul, RingHom.id_apply]

/-- The entry at `p` of the `k`th scalar component is the `k`th coordinate of the entry at `p`. -/
@[simp]
theorem scalarComponent_apply (b : OrthonormalBasis κ 𝕜 S) (k : κ)
    (z : PiLp 2 (fun _ : ι ↦ S)) (p : ι) :
    b.scalarComponent k z p = b.repr (z p) k := (rfl)

variable [Fintype ι]

/-- The inner product of two arrays of vectors is the sum, over the basis vectors, of the inner
products of their scalar components. -/
theorem inner_eq_sum_inner_scalarComponent (b : OrthonormalBasis κ 𝕜 S)
    (z v : PiLp 2 (fun _ : ι ↦ S)) :
    ⟪z, v⟫_𝕜 = ∑ k, ⟪b.scalarComponent k z, b.scalarComponent k v⟫_𝕜 := by
  simp only [PiLp.inner_apply, scalarComponent_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← PiLp.inner_apply, b.repr.inner_map_map]

/-- The squared norm of an array of vectors is the sum, over the basis vectors, of the squared
norms of its scalar components. -/
theorem norm_sq_eq_sum_norm_sq_scalarComponent (b : OrthonormalBasis κ 𝕜 S)
    (z : PiLp 2 (fun _ : ι ↦ S)) :
    ‖z‖ ^ 2 = ∑ k, ‖b.scalarComponent k z‖ ^ 2 := by
  simp_rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
  rw [inner_eq_sum_inner_scalarComponent b z z, map_sum]

end OrthonormalBasis
