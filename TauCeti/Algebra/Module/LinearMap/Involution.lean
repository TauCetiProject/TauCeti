/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Invertible.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# The eigenspace decomposition of a linear involution

Over a commutative semiring in which `2` is invertible, a linear involution `f` of a module `M`
splits `M` as the direct sum of its fixed vectors `{x | f x = x}` and its negated vectors
`{x | f x = -x}`, through the projections `x ↦ ⅟2 • (x ± f x)`. This is the decomposition of a
`ℤ/2`-graded object into its even and odd parts.

## Main declarations

* `LinearMap.evenPart`, `LinearMap.oddPart`: the projections `x ↦ ⅟2 • (x ± f x)`, with
  `evenPart_add_oddPart`.
* `LinearMap.disjoint_eqLocus_id_neg_id`: only `0` is both fixed and negated.
* `LinearMap.isCompl_eqLocus_id_neg_id`: for an involution, the fixed and the negated vectors are
  complementary, and the decomposition is unique (`evenPart_eq_of_add`, `oddPart_eq_of_add`).
-/

public section

namespace LinearMap

variable {R M : Type*} [CommSemiring R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
  (f : M →ₗ[R] M)

/-- The even part `x ↦ ⅟2 • (x + f x)`: for an involution `f`, the projection onto the fixed
vectors of `f` along the negated ones. -/
noncomputable def evenPart : M →ₗ[R] M := ⅟(2 : R) • (LinearMap.id + f)

/-- The odd part `x ↦ ⅟2 • (x - f x)`: for an involution `f`, the projection onto the negated
vectors of `f` along the fixed ones. -/
noncomputable def oddPart : M →ₗ[R] M := ⅟(2 : R) • (LinearMap.id - f)

theorem evenPart_apply (x : M) : f.evenPart x = ⅟(2 : R) • (x + f x) := (rfl)

theorem oddPart_apply (x : M) : f.oddPart x = ⅟(2 : R) • (x - f x) := (rfl)

/-- Every vector is the sum of its even and odd parts. -/
@[simp] theorem evenPart_add_oddPart (x : M) : f.evenPart x + f.oddPart x = x := by
  rw [evenPart_apply, oddPart_apply, ← smul_add, add_add_sub_cancel, ← two_smul R x, smul_smul,
    invOf_mul_self, one_smul]

/-- Only `0` is both fixed and negated by a linear map. -/
theorem disjoint_eqLocus_id_neg_id :
    Disjoint (eqLocus f LinearMap.id) (eqLocus f (-LinearMap.id)) :=
  Submodule.disjoint_def.mpr fun x he ho ↦ by
    have h : x = -x := (mem_eqLocus.mp he).symm.trans (mem_eqLocus.mp ho)
    have h2 : x + x = 0 := by rw [← add_neg_cancel x, ← h]
    rw [← one_smul R x, ← invOf_mul_self (2 : R), mul_smul, two_smul, h2, smul_zero]

theorem evenPart_eq_self_of_mem_eqLocus_id {x : M} (hx : x ∈ eqLocus f LinearMap.id) :
    f.evenPart x = x := by
  rw [evenPart_apply, mem_eqLocus.mp hx, id_apply, ← two_smul R x, smul_smul, invOf_mul_self,
    one_smul]

theorem oddPart_eq_self_of_mem_eqLocus_neg_id {x : M} (hx : x ∈ eqLocus f (-LinearMap.id)) :
    f.oddPart x = x := by
  rw [oddPart_apply, mem_eqLocus.mp hx, LinearMap.neg_apply, id_apply, sub_neg_eq_add,
    ← two_smul R x, smul_smul, invOf_mul_self, one_smul]

theorem evenPart_eq_zero_of_mem_eqLocus_neg_id {x : M} (hx : x ∈ eqLocus f (-LinearMap.id)) :
    f.evenPart x = 0 := by
  rw [evenPart_apply, mem_eqLocus.mp hx, LinearMap.neg_apply, id_apply, add_neg_cancel, smul_zero]

theorem oddPart_eq_zero_of_mem_eqLocus_id {x : M} (hx : x ∈ eqLocus f LinearMap.id) :
    f.oddPart x = 0 := by
  rw [oddPart_apply, mem_eqLocus.mp hx, id_apply, sub_self, smul_zero]

/-- The decomposition into fixed and negated vectors is unique: the fixed summand is the even
part. -/
theorem evenPart_eq_of_add {x e o : M} (he : e ∈ eqLocus f LinearMap.id)
    (ho : o ∈ eqLocus f (-LinearMap.id)) (h : e + o = x) : f.evenPart x = e := by
  rw [← h, map_add, f.evenPart_eq_self_of_mem_eqLocus_id he,
    f.evenPart_eq_zero_of_mem_eqLocus_neg_id ho, add_zero]

/-- The decomposition into fixed and negated vectors is unique: the negated summand is the odd
part. -/
theorem oddPart_eq_of_add {x e o : M} (he : e ∈ eqLocus f LinearMap.id)
    (ho : o ∈ eqLocus f (-LinearMap.id)) (h : e + o = x) : f.oddPart x = o := by
  rw [← h, map_add, f.oddPart_eq_zero_of_mem_eqLocus_id he,
    f.oddPart_eq_self_of_mem_eqLocus_neg_id ho, zero_add]

/-- The even part of a vector is fixed by an involution. -/
theorem evenPart_mem_eqLocus_id (hf : Function.Involutive f) (x : M) :
    f.evenPart x ∈ eqLocus f LinearMap.id := by
  rw [mem_eqLocus, evenPart_apply, map_smul, map_add, hf x, add_comm, id_apply]

/-- The odd part of a vector is negated by an involution. -/
theorem oddPart_mem_eqLocus_neg_id (hf : Function.Involutive f) (x : M) :
    f.oddPart x ∈ eqLocus f (-LinearMap.id) := by
  rw [mem_eqLocus, oddPart_apply, map_smul, map_sub, hf x, LinearMap.neg_apply, id_apply,
    ← smul_neg, neg_sub]

/-- The fixed and the negated vectors of a linear involution are complementary subspaces. -/
theorem isCompl_eqLocus_id_neg_id (hf : Function.Involutive f) :
    IsCompl (eqLocus f LinearMap.id) (eqLocus f (-LinearMap.id)) where
  disjoint := f.disjoint_eqLocus_id_neg_id
  codisjoint := codisjoint_iff.mpr <| Submodule.eq_top_iff'.mpr fun x ↦
    Submodule.mem_sup.mpr ⟨_, f.evenPart_mem_eqLocus_id hf x, _, f.oddPart_mem_eqLocus_neg_id hf x,
      f.evenPart_add_oddPart x⟩

end LinearMap
