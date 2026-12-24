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
`TauCeti.LinearAlgebra.Pi.Map`. For a subsemiring `O`, such as a subring, mapping matrices over
`O` to the ambient semiring by `Subtype.val` is multiplicative, so a matrix `x` comes from a
matrix over `O` exactly when `G x P` does, for `G` and `P` over `O` with a left and a right
inverse over `O`. These are the integrality computations for matrices over a ring of integral
elements, such as the integral finite adeles inside the finite adeles. For entries in an ideal
see `TauCeti.LinearAlgebra.Matrix.IdealEntries`.

## Main results

* `Matrix.mul_apply_mem`, `Matrix.mulVec_apply_mem`: products of matrices and vectors with
  entries in a subsemiring have entries in it.
* `Matrix.forall_mul_apply_mem_iff_of_mul_eq_one`: if `A` has entries in a subsemiring and a
  left inverse with entries in it, the entries of `A * c` lie in it exactly when those of `c` do.
* `Matrix.forall_mulVec_apply_mem_iff_of_mul_eq_one`: the corresponding result for a coordinate
  vector `v`, characterizing when the entries of `A *ᵥ v` lie in the subsemiring.
* `Matrix.exists_map_subtype_val_eq`, `Subalgebra.exists_map_algebraMap_eq`: a matrix with entries
  in a set or a subalgebra `S` comes from a matrix over `S`.
* `Matrix.exists_map_eq_iff_exists_map_eq_mul_mul`: a matrix comes from a matrix over a
  subsemiring `O` exactly when `G x P` does, for `G` over `O` with a left inverse over `O`
  and `P` over `O` with a right inverse over `O`.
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

/-- If `B * A = 1` and the entries of `A` and `B` lie in a set `s` closed under addition and
multiplication, such as a subsemiring, then the entries of `A * c` lie in `s` exactly when those
of `c` do. -/
theorem forall_mul_apply_mem_iff_of_mul_eq_one [Semiring R] [AddSubmonoidClass S R]
    [MulMemClass S R] [Fintype p] [DecidableEq q] {A : Matrix p q R} {B : Matrix q p R}
    (hBA : B * A = 1) (hA : ∀ i j, A i j ∈ s) (hB : ∀ i j, B i j ∈ s) {c : Matrix q r R} :
    (∀ i j, (A * c) i j ∈ s) ↔ ∀ i j, c i j ∈ s := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ mul_apply_mem hA h⟩
  simpa only [← Matrix.mul_assoc, hBA, Matrix.one_mul] using mul_apply_mem hB h i j

/-- If `B * A = 1` and the entries of `A` and `B` lie in a set `s` closed under addition and
multiplication, such as a subsemiring, then the entries of `A *ᵥ v` lie in `s` exactly when
those of `v` do. -/
theorem forall_mulVec_apply_mem_iff_of_mul_eq_one [Semiring R] [AddSubmonoidClass S R]
    [MulMemClass S R] [Fintype p] [DecidableEq q] {A : Matrix p q R} {B : Matrix q p R}
    (hBA : B * A = 1) (hA : ∀ i j, A i j ∈ s) (hB : ∀ i j, B i j ∈ s) {v : q → R} :
    (∀ i, (A *ᵥ v) i ∈ s) ↔ ∀ i, v i ∈ s := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ mulVec_apply_mem hA h i⟩
  simpa only [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] using mulVec_apply_mem hB h i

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

namespace Matrix

variable {A S : Type*} [SetLike S A] {O : S}

/-- Mapping matrices over a subsemiring `O` of `A`, or any `SubsemiringClass` member such as a
subring, to `A` entrywise is multiplicative. This is `Matrix.map_mul` for the ring hom
`SubsemiringClass.subtype O`, stated with `Subtype.val`, which is how matrices over `O` are mapped
to `A`, so that `rw` and `simp` can use it. -/
@[simp]
theorem map_val_mul [NonAssocSemiring A] [SubsemiringClass S A] {m n p : Type*} [Fintype n]
    (M : Matrix m n O) (N : Matrix n p O) :
    (M * N).map Subtype.val = M.map Subtype.val * N.map Subtype.val :=
  -- `Subtype.val` is the coercion of the ring hom `SubsemiringClass.subtype O`.
  Matrix.map_mul (f := SubsemiringClass.subtype O)

/-- A matrix `x` over `A` comes from a matrix over a subsemiring `O`, or any `SubsemiringClass`
member such as a subring, exactly when `G x P` does, for `G` over `O` with a left inverse `G'` over
`O` and `P` over `O` with a right inverse `P'` over `O`. -/
theorem exists_map_eq_iff_exists_map_eq_mul_mul [Semiring A] [SubsemiringClass S A]
    {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [DecidableEq m]
    [DecidableEq n] {G : Matrix m' m O} {G' : Matrix m m' O} (hG'G : G' * G = 1)
    {P : Matrix n n' O} {P' : Matrix n' n O} (hPP' : P * P' = 1) (x : Matrix m n A) :
    (∃ x₀ : Matrix m n O, x₀.map Subtype.val = x) ↔
      ∃ z₀ : Matrix m' n' O, z₀.map Subtype.val = G.map Subtype.val * x * P.map Subtype.val := by
  refine ⟨fun ⟨x₀, hx₀⟩ ↦ ⟨G * x₀ * P, ?_⟩, fun ⟨z₀, hz₀⟩ ↦ ⟨G' * z₀ * P', ?_⟩⟩
  · rw [← hx₀, map_val_mul, map_val_mul]
  · have h₁ : G'.map Subtype.val * G.map Subtype.val = 1 := by
      rw [← map_val_mul, hG'G, Matrix.map_one _ rfl rfl]
    have h₂ : P.map Subtype.val * P'.map Subtype.val = 1 := by
      rw [← map_val_mul, hPP', Matrix.map_one _ rfl rfl]
    calc (G' * z₀ * P').map Subtype.val
        = G'.map Subtype.val * (G.map Subtype.val * x * P.map Subtype.val) *
            P'.map Subtype.val := by rw [map_val_mul, map_val_mul, hz₀]
      _ = (G'.map Subtype.val * G.map Subtype.val) * x *
            (P.map Subtype.val * P'.map Subtype.val) := by simp only [Matrix.mul_assoc]
      _ = x := by rw [h₁, h₂, Matrix.one_mul, Matrix.mul_one]

end Matrix
