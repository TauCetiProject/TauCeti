/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Matrix and vector entries lying in a subsemiring or a subalgebra

A set `s` closed under addition and multiplication, such as a subsemiring of `R`, contains every
entry of a product `M * N` or `M *ᵥ v` of matrices and vectors with entries in `s`, the products
being rectangular: each entry is a dot product (`TauCeti.dotProduct_mem`). For a subalgebra `S`
of a commutative `R`-algebra `A`, a matrix with entries in `S` is the image of a matrix over `S`;
the vector form is `Subalgebra.mem_range_compLeft_algebraLinearMap_iff` in
`TauCeti.LinearAlgebra.Pi.Map`. These are the integrality computations for matrices over a ring of
integral elements, such as the integral finite adeles inside the finite adeles. For entries in an
ideal see `TauCeti.LinearAlgebra.Matrix.IdealEntries`.

## Main results

* `Matrix.mul_apply_mem`, `Matrix.mulVec_apply_mem`: products of matrices and vectors with
  entries in a subsemiring have entries in it.
* `Matrix.exists_map_subtype_val_eq`, `Subalgebra.exists_map_algebraMap_eq`: a matrix with entries
  in a set or a subalgebra `S` comes from a matrix over `S`.
-/

public section

namespace Matrix

variable {R S : Type*} [SetLike S R] {s : S} {p q r : Type*} [Fintype q]

/-- A product of matrices with entries in a set `s` closed under addition and multiplication, such
as a subsemiring, has entries in `s`: each entry is a dot product (`TauCeti.dotProduct_mem`). -/
theorem mul_apply_mem [Mul R] [AddCommMonoid R] [AddSubmonoidClass S R] [MulMemClass S R]
    {M : Matrix p q R} {N : Matrix q r R} (hM : ∀ i j, M i j ∈ s) (hN : ∀ i j, N i j ∈ s) (i : p)
    (j : r) : (M * N) i j ∈ s := by
  rw [mul_apply']
  exact TauCeti.dotProduct_mem (hM i) fun k ↦ hN k j

/-- A matrix with entries in a set `s` closed under addition and multiplication, such as a
subsemiring, maps vectors with entries in `s` to vectors with entries in `s`: each entry of
`M *ᵥ v` is a dot product (`TauCeti.dotProduct_mem`). -/
theorem mulVec_apply_mem [NonUnitalNonAssocSemiring R] [AddSubmonoidClass S R] [MulMemClass S R]
    {M : Matrix p q R} {v : q → R} (hM : ∀ i j, M i j ∈ s) (hv : ∀ i, v i ∈ s) (i : p) :
    (M *ᵥ v) i ∈ s :=
  TauCeti.dotProduct_mem (hM i) hv

/-- A matrix over `A` with entries in a set `s` is the image of a matrix over `s` under the
inclusion `Subtype.val`. -/
theorem exists_map_subtype_val_eq {A p q : Type*} {s : Set A} {M : Matrix p q A}
    (hM : ∀ i j, M i j ∈ s) : ∃ N : Matrix p q s, N.map Subtype.val = M :=
  ⟨.of fun i j ↦ ⟨M i j, hM i j⟩, by ext; simp⟩

end Matrix

namespace Subalgebra

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] {S : Subalgebra R A}

/-- A matrix over `A` with entries in a subalgebra `S` is the image of a matrix over `S` under
`algebraMap S A`, the inclusion (`Subalgebra.algebraMap_apply`): `Matrix.exists_map_subtype_val_eq`
for the set `S`. -/
theorem exists_map_algebraMap_eq {p q : Type*} {M : Matrix p q A} (hM : ∀ i j, M i j ∈ S) :
    ∃ N : Matrix p q S, N.map (algebraMap S A) = M := by
  obtain ⟨N, hN⟩ := Matrix.exists_map_subtype_val_eq (s := (S : Set A)) hM
  refine ⟨N, ?_⟩
  ext i j
  rw [← hN]
  simp [Subalgebra.algebraMap_apply]

end Subalgebra
