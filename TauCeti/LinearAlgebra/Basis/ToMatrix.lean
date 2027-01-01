/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.Module

/-!
# The coordinate matrix of a family as a linear map

For a basis `b` of `M` indexed by a finite type `ι` and a finite family `y : κ → M`, the matrix
`b.toMatrix y` has the coordinates of `y a` as its `a`-th column. Multiplying a coefficient vector
`c : κ → R` by it gives the coordinates of the linear combination `∑ a, c a • y a`. So the kernel of
the matrix is the space of linear relations among the `y a`, and, over a field, its rows are
linearly independent exactly when the `y a` span `M`.

This identifies the relations among finitely many vectors of a finite-dimensional space with the
solutions of a linear system whose rows are independent precisely in the spanning case, the
situation in which lattices of integral relations have a covolume formula. Localizing the scalars
of `b` maps the entries of the coordinate matrix to the localized ring, so integral coordinates
can be computed in the localized basis.

## Main results

* `Module.Basis.isUnit_toMatrix_map`: a change of basis matrix stays invertible after a ring
  homomorphism.
* `Module.Basis.sum_toMatrix_smul_map`: `∑ i, b.toMatrix v i j • f (b i) = f (v j)` for a linear
  map `f`.
* `LinearMap.toMatrix_eq_one_iff`: a linear map has matrix `1` in two bases exactly when it sends
  the vectors of the first basis to those of the second;
  `LinearMap.toMatrix_eq_basisToMatrix_of_forall_apply_eq` gives its matrix in other bases of the
  source.
* `Module.Basis.mulVecLin_toMatrix`: multiplication by `b.toMatrix y` is the linear combination
  map of `y` followed by the coordinates in `b`.
* `Module.Basis.ker_mulVecLin_toMatrix`: its kernel is the space of linear relations among `y`.
* `Module.Basis.range_mulVecLin_toMatrix`: its range is the image of the span of `y` in
  coordinates.
* `Module.Basis.isUnit_toMatrix_iff_span_eq_top`: the square coordinate matrix of a family `y`
  indexed like the basis is invertible if and only if `y` spans `M`.
* `Module.Basis.linearIndependent_row_toMatrix_iff`: over a field, its rows are linearly
  independent if and only if `y` spans `M`.
* `Module.Basis.toMatrix_localizationLocalization`: coordinates in a localized basis.
* `Submodule.coe_basis_eq_sum_toMatrix_smul`: for submodules `I ≤ J` with bases `bI` and `bJ`,
  each `bI j` is the combination of the `bJ i` given by the `j`-th column of the matrix of `bI` in
  the basis `bJ`.
* `Submodule.exists_basis_forall_apply_eq_sum`: an endomorphism preserving a finite free submodule
  acts on a basis of it through a matrix.
* `Submodule.apply_mem_of_forall_mem_span_range`: a finite free submodule stable under `A` is stable
  under every `T` that maps each finite family on which `A` acts through a matrix into its span.
-/

public section

open Matrix Submodule

/-- A linear map has matrix `1` in bases `b` and `c` with the same index type exactly when it sends
`bᵢ` to `cᵢ`. -/
theorem LinearMap.toMatrix_eq_one_iff {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (c : Module.Basis ι R N) (f : M →ₗ[R] N) :
    LinearMap.toMatrix b c f = 1 ↔ ∀ i, f (b i) = c i := by
  rw [LinearMap.toMatrix_eq_basisToMatrix, ← c.toMatrix_self]
  exact c.toMatrixEquiv.injective.eq_iff.trans funext_iff

/-- A linear map sending the basis `b'` to the basis `c` has, in the bases `b` and `c`, the matrix
of the change of basis from `b` to `b'`. -/
theorem LinearMap.toMatrix_eq_basisToMatrix_of_forall_apply_eq {R M N ι κ : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Finite ι]
    [Fintype κ] [DecidableEq κ] (b : Module.Basis κ R M) (b' : Module.Basis ι R M)
    (c : Module.Basis ι R N) {f : M →ₗ[R] N} (h : ∀ i, f (b' i) = c i) :
    LinearMap.toMatrix b c f = b'.toMatrix b := by
  classical
  have := Fintype.ofFinite ι
  rw [← linearMap_toMatrix_mul_basis_toMatrix b b' c, (LinearMap.toMatrix_eq_one_iff b' c f).mpr h,
    Matrix.one_mul]

namespace Module.Basis

variable {R M ι κ : Type*}

section CommSemiring

variable [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- A change of basis matrix stays invertible after any ring homomorphism `f`. -/
theorem isUnit_toMatrix_map {A : Type*} [Semiring A] [Fintype ι] [DecidableEq ι]
    (b b' : Basis ι R M) (f : R →+* A) : IsUnit ((b.toMatrix b').map f) :=
  (Units.isUnit ⟨b.toMatrix b', b'.toMatrix b, b.toMatrix_mul_toMatrix_flip b',
    b'.toMatrix_mul_toMatrix_flip b⟩).map f.mapMatrix

/-- The image of a family `v` under a linear map `f` is the combination of the images of the basis
vectors given by the coordinate matrix of `v`. -/
theorem sum_toMatrix_smul_map {N : Type*} [AddCommMonoid N] [Module R N] [Fintype ι]
    (b : Basis ι R M) (f : M →ₗ[R] N) (v : κ → M) (j : κ) :
    ∑ i, b.toMatrix v i j • f (b i) = f (v j) := by
  simp only [← map_smul, ← map_sum, b.sum_toMatrix_smul_self]

end CommSemiring

section CommRing

variable [CommRing R] [AddCommGroup M] [Module R M]

/-- The coordinates of a family in the basis obtained from `b` by localizing are the coordinates
in `b`, mapped to the localized scalars. -/
theorem toMatrix_localizationLocalization {A Rₛ Aₛ : Type*} [CommRing A] [Algebra R A]
    [CommRing Rₛ] [Algebra R Rₛ] (S : Submonoid R) [IsLocalization S Rₛ] [CommRing Aₛ]
    [Algebra A Aₛ] [Algebra Rₛ Aₛ] [Algebra R Aₛ] [IsScalarTower R Rₛ Aₛ] [IsScalarTower R A Aₛ]
    [IsLocalization (Algebra.algebraMapSubmonoid A S) Aₛ] (b : Basis ι R A) (y : κ → A) :
    (b.localizationLocalization Rₛ S Aₛ).toMatrix (algebraMap A Aₛ ∘ y) =
      (b.toMatrix y).map (algebraMap R Rₛ) := by
  ext i a
  simp [toMatrix_apply]

variable [Finite ι] [Fintype κ]

/-- Multiplication by the coordinate matrix `b.toMatrix y` sends a coefficient vector `c` to the
coordinates in `b` of the linear combination `∑ a, c a • y a`. -/
theorem mulVecLin_toMatrix (b : Basis ι R M) (y : κ → M) :
    (b.toMatrix y).mulVecLin = b.equivFun.toLinearMap ∘ₗ Fintype.linearCombination R y := by
  ext c i
  simp [mulVec, dotProduct, toMatrix_apply, Fintype.linearCombination_apply, mul_comm]

/-- The kernel of the coordinate matrix `b.toMatrix y` is the space of linear relations among
the vectors `y a`. -/
@[simp]
theorem ker_mulVecLin_toMatrix (b : Basis ι R M) (y : κ → M) :
    LinearMap.ker (b.toMatrix y).mulVecLin = LinearMap.ker (Fintype.linearCombination R y) := by
  rw [mulVecLin_toMatrix, LinearEquiv.ker_comp]

/-- The range of multiplication by the coordinate matrix `b.toMatrix y` is the image of the span
of the vectors `y a` under the coordinate isomorphism of `b`. -/
theorem range_mulVecLin_toMatrix (b : Basis ι R M) (y : κ → M) :
    LinearMap.range (b.toMatrix y).mulVecLin =
      (span R (Set.range y)).map b.equivFun.toLinearMap := by
  rw [mulVecLin_toMatrix, LinearMap.range_comp, Fintype.range_linearCombination]

/-- The coordinate matrix in a basis `b` of a family `y` with the same index type is invertible if
and only if the vectors `y i` span the whole module. -/
theorem isUnit_toMatrix_iff_span_eq_top {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R M)
    (y : ι → M) : IsUnit (b.toMatrix y) ↔ span R (Set.range y) = ⊤ := by
  rw [← mulVec_surjective_iff_isUnit, ← coe_mulVecLin, ← LinearMap.range_eq_top,
    range_mulVecLin_toMatrix]
  exact Submodule.map_eq_top_iff

end CommRing

/-- Over a field, the rows of the coordinate matrix `b.toMatrix y` are linearly independent if and
only if the vectors `y a` span the whole space. -/
theorem linearIndependent_row_toMatrix_iff [Finite ι] [Finite κ] [Field R] [AddCommGroup M]
    [Module R M] (b : Basis ι R M) (y : κ → M) :
    LinearIndependent R (b.toMatrix y).row ↔ span R (Set.range y) = ⊤ := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  -- Independent rows mean full row rank, that is, multiplication by the matrix is onto.
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, finrank_span_range_row, eq_comm,
    ← mulVec_surjective_iff_rank_eq_card]
  -- Its range is the image of the span of `y` under the coordinate isomorphism.
  rw [← coe_mulVecLin, ← LinearMap.range_eq_top, range_mulVecLin_toMatrix]
  exact Submodule.map_eq_top_iff

end Module.Basis

namespace Submodule

variable {R M ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Fintype ι]

/-- **The change of basis to a submodule.** If `I ≤ J` are submodules with bases `bI` and `bJ`,
then `bI j = ∑ i, P i j • bJ i` in the ambient module, where `P` is the matrix of `bI` in the basis
`bJ`. -/
theorem coe_basis_eq_sum_toMatrix_smul {I J : Submodule R M} (h : I ≤ J) (bI : Module.Basis κ R I)
    (bJ : Module.Basis ι R J) (j : κ) :
    (bI j : M) = ∑ i, bJ.toMatrix (fun k => (⟨bI k, h (bI k).property⟩ : J)) i j • (bJ i : M) := by
  simpa only [Submodule.subtype_apply] using
    (bJ.sum_toMatrix_smul_map J.subtype (fun k => (⟨bI k, h (bI k).property⟩ : J)) j).symm

section Stable

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {S : Submodule R M} [Module.Free R S] [Module.Finite R S] {A T : Module.End R M}

/-- An endomorphism `A` that preserves a finite free submodule `S` acts on a basis of `S` through a
matrix, with the basis vectors as rows. -/
theorem exists_basis_forall_apply_eq_sum (hS : ∀ x ∈ S, A x ∈ S) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) R S) (Q : Matrix (Fin n) (Fin n) R),
      ∀ i, A (b i) = ∑ j, Q i j • (b j : M) := by
  let b := (Module.Free.chooseBasis R S).reindex (Fintype.equivFin _)
  refine ⟨_, b, .of fun i j ↦ b.repr ⟨A (b i), hS _ (b i).property⟩ j, fun i ↦ ?_⟩
  simpa only [map_sum, map_smul, subtype_apply, Matrix.of_apply] using
    (congrArg S.subtype (b.sum_repr ⟨A (b i), hS _ (b i).property⟩)).symm

/-- Let `T` map every finite family on which `A` acts through a matrix into the span of the family,
as the exponential of `A` does. Then `T` preserves every finite free submodule stable under `A`. -/
theorem apply_mem_of_forall_mem_span_range
    (h : ∀ (n : ℕ) (b : Fin n → M) (Q : Matrix (Fin n) (Fin n) R),
      (∀ i, A (b i) = ∑ j, Q i j • b j) → ∀ i, T (b i) ∈ span R (Set.range b))
    (hS : ∀ x ∈ S, A x ∈ S) {x : M} (hx : x ∈ S) : T x ∈ S := by
  obtain ⟨n, b, Q, hb⟩ := exists_basis_forall_apply_eq_sum hS
  have hle : span R (Set.range fun i ↦ (b i : M)) ≤ S :=
    span_le.2 (Set.range_subset_iff.2 fun i ↦ (b i).property)
  suffices S ≤ S.comap T from this hx
  conv_lhs => rw [← map_subtype_top S, ← b.span_eq, map_span, ← Set.range_comp]
  exact span_le.2 (Set.range_subset_iff.2 fun i ↦ hle (h n (fun i ↦ b i) Q hb i))

end Stable

end Submodule
