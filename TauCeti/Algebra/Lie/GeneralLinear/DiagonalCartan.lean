/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Weights.Cartan
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Data.Fintype.Sort

import TauCeti.Algebra.Lie.Weights.Basic
import TauCeti.Algebra.Lie.Weights.Eigenvector

/-!
# The diagonal Cartan subalgebra of `gl n R`

The general linear Lie algebra `gl n R` is `Matrix n n R` with the commutator bracket. This file
builds its *diagonal Cartan subalgebra*: the diagonal matrices form an abelian, self-normalizing
Lie subalgebra, hence a Cartan subalgebra in the sense of `LieSubalgebra.IsCartanSubalgebra`. It
also records the resulting dictionary between `n`-tuples and weights, and computes the adjoint
action of the diagonal on the matrix units, which places each matrix unit in the root space of a
difference of coordinate functionals. For linearly ordered indices it also constructs the shared
diagonal height operator used in highest-weight existence and uniqueness arguments.

This development cannot assume `LieAlgebra.IsKilling` for `gl n R`: whenever `R` is nontrivial and
`n` is nonempty the identity matrix is a nonzero element of the radical of the Killing form of
`gl n R`, since it is central and so has vanishing adjoint action. So none of Mathlib's
`LieAlgebra.IsKilling` machinery (in particular `LieAlgebra.IsKilling.rootSystem`) is available
here, and the Cartan subalgebra has to be produced by hand.

## Main definitions

* `TauCeti.diagonalCartan R n`: the diagonal matrices, as a `LieSubalgebra R (Matrix n n R)`.
* `TauCeti.diagonalEquiv R n`: the linear equivalence `(n → R) ≃ₗ[R] diagonalCartan R n` given by
  `Matrix.diagonal`.
* `TauCeti.diagonalCartanBasis R n`: the basis of `diagonalCartan R n` by the diagonal matrix
  units, whence `TauCeti.finrank_diagonalCartan`.
* `TauCeti.glWeightEquiv R n`: the linear equivalence between `n`-tuples and weights, sending
  `μ : n → R` to the functional `A ↦ ∑ i, μ i * A i i` on the diagonal Cartan.
* `TauCeti.glWeightSub R n i j`: the weight `εᵢ - εⱼ` of `gl n R`.
* `TauCeti.glHeightLabel n` and `TauCeti.glHeightMatrix R n`: strictly decreasing integer labels
  and the diagonal height operator whose diagonal entries are their casts into `R`.
* `TauCeti.glHeight R n`: the linear pairing of an `n`-tuple with the cast integer height labels.

## Main results

* `TauCeti.instIsCartanSubalgebraDiagonalCartan`: `diagonalCartan R n` is a Cartan subalgebra.
* `TauCeti.diagonalCartan_normalizer_eq_self`: the diagonal Cartan is self-normalizing.
* `TauCeti.lie_eq_zero_of_isDiag`: two diagonal matrices have vanishing commutator.
* `TauCeti.lie_apply_of_isDiag`: commutation with a diagonal matrix `A` is entrywise scaling, by
  `A a a - A b b` in the `(a, b)` entry; `TauCeti.lie_apply_of_isDiag_right` is the version for
  `⁅B, A⁆`.
* `TauCeti.lie_single_of_isDiag`: for diagonal `A`, every multiple of the matrix unit `Eᵢⱼ`
  satisfies the eigenvector equation of `ad A` with scalar the difference `A i i - A j j`.
* `TauCeti.lie_lie_single_eq_smul_of_isDiag`: bracketing a vector satisfying `⁅A, v⁆ = c • v` for a
  diagonal matrix `A` with a multiple of a matrix unit `Eₚq` yields a vector satisfying the shifted
  equation with scalar `c + (A p p - A q q)` (an eigenvalue whenever the bracket is nonzero).
* `TauCeti.lie_single_self_lie_single_eq_smul`: a matrix unit `Eₚq` shifts the `Eᵢᵢ`-eigenvector
  equation by `δᵢₚ - δᵢq` in any Lie module (giving the shifted eigenvalue whenever the bracket
  is nonzero).
* `TauCeti.mem_weightSpace_glWeightEquiv_iff`: membership in a weight space is equivalent to the
  coordinate eigenvalue equations for the diagonal matrix units.
* `TauCeti.single_mem_rootSpace`: `Eᵢⱼ` lies in the root space for the weight `εᵢ - εⱼ`.
* `TauCeti.lie_glHeightMatrix_eq_smul`: a vector satisfying the diagonal eigenvector equations
  for `μ` satisfies the height-operator eigenvector equation with scalar `glHeight R n μ`.
* `TauCeti.lie_glHeightMatrix_lie_single_eq_smul`: each matrix unit shifts the height-operator
  eigenvector equation by the cast difference of its integer labels (giving the shifted eigenvalue
  whenever the bracket is nonzero).

## Implementation notes

The Cartan subalgebra, coordinate, weight, and Lie-module results hold over an arbitrary
commutative ring `R`; no field, characteristic, or algebraic closure hypothesis is used. The
commutator formulas for diagonal matrices need neither a unit nor associativity, only
`[NonUnitalNonAssocCommRing R]`. The index type `n` is finite, with a linear order additionally
required for the height operator. The height
operator `glHeightMatrix` requires only `[Zero R] [IntCast R]` (and `[AddCommGroupWithOne R]` for
its expansion in diagonal matrix units), `glHeight` requires only `[Semiring R] [IntCast R]`, and
`lie_glHeightMatrix_eq_smul` works over an arbitrary ring `R`. The self-normalizing argument needs
only the single matrix unit `Eᵢᵢ` as a test element, and abelianness is `Matrix.commute_diagonal`.

Mathlib does not register `LieRing.ofAssociativeRing` as a global instance, so, as in
`Mathlib/Algebra/Lie/Matrix.lean`, it is a local instance here.
-/

public section

namespace TauCeti

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Commutators with diagonal matrices -/

section Commutator

variable {R : Type*} [NonUnitalNonAssocCommRing R] {n : Type*} [Fintype n]

/-- Two diagonal matrices commute, so their commutator vanishes. -/
theorem lie_eq_zero_of_isDiag {A B : Matrix n n R} (hA : A.IsDiag) (hB : B.IsDiag) :
    ⁅A, B⁆ = 0 := by
  classical
  rw [← hA.diagonal_diag, ← hB.diagonal_diag]
  exact (commute_diagonal _ _).lie_eq

/-- Commutation with a diagonal matrix `A` is entrywise scaling: `⁅A, B⁆` has `(a, b)` entry
`(A a a - A b b) * B a b`. Every statement about weight spaces of `gl n R` for the diagonal Cartan
subalgebra ultimately comes from this formula. -/
theorem lie_apply_of_isDiag {A : Matrix n n R} (hA : A.IsDiag) (B : Matrix n n R) (a b : n) :
    ⁅A, B⁆ a b = (A a a - A b b) * B a b := by
  classical
  rw [← hA.diagonal_diag, Ring.lie_def]
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, diagonal_apply_eq, sub_mul,
    mul_comm (B a b)]

/-- Commutation with a diagonal matrix `A` in the second argument is entrywise scaling by the
reversed difference: `⁅B, A⁆` has `(a, b)` entry `(A b b - A a a) * B a b`. -/
theorem lie_apply_of_isDiag_right {A : Matrix n n R} (hA : A.IsDiag) (B : Matrix n n R) (a b : n) :
    ⁅B, A⁆ a b = (A b b - A a a) * B a b := by
  rw [← neg_sub (A a a), neg_mul, ← lie_apply_of_isDiag hA, Ring.lie_def, Ring.lie_def,
    ← neg_sub (A * B), Matrix.neg_apply]

/-- For a diagonal matrix `A`, the matrix `c Eᵢⱼ` satisfies the eigenvector equation for
commutation with `A`, with scalar the difference `A i i - A j j` of diagonal entries. This is the
computation underlying `TauCeti.single_mem_rootSpace`. -/
theorem lie_single_of_isDiag [DecidableEq n] {A : Matrix n n R} (hA : A.IsDiag) (i j : n) (c : R) :
    ⁅A, single i j c⁆ = (A i i - A j j) • single i j c := by
  ext a b
  rw [lie_apply_of_isDiag hA, Matrix.smul_apply, smul_eq_mul, single_apply]
  split_ifs with h
  · rw [h.1, h.2]
  · simp

end Commutator

section DiagonalCartan

variable {R : Type*} [CommRing R] {n : Type*} [DecidableEq n] [Fintype n]

variable (R n)

/-- The diagonal matrices, as a Lie subalgebra of `gl n R = Matrix n n R`.

This is the standard Cartan subalgebra of `gl n R`; see
`TauCeti.instIsCartanSubalgebraDiagonalCartan`. -/
def diagonalCartan : LieSubalgebra R (Matrix n n R) where
  carrier := {A | A.IsDiag}
  add_mem' hA hB := hA.add hB
  zero_mem' := isDiag_zero
  smul_mem' c _ hA := hA.smul c
  lie_mem' hA hB := by simp [lie_eq_zero_of_isDiag hA hB]

variable {R n}

/-- Membership in the diagonal Cartan subalgebra is `Matrix.IsDiag`. -/
@[simp]
theorem mem_diagonalCartan_iff_isDiag {A : Matrix n n R} :
    A ∈ diagonalCartan R n ↔ A.IsDiag := Iff.rfl

/-- The entrywise description of the diagonal Cartan subalgebra. -/
theorem mem_diagonalCartan_iff {A : Matrix n n R} :
    A ∈ diagonalCartan R n ↔ ∀ i j, i ≠ j → A i j = 0 :=
  ⟨fun h _ _ hij => h hij, fun h _ _ hij => h _ _ hij⟩

/-- Every diagonal matrix lies in the diagonal Cartan subalgebra. -/
theorem diagonal_mem_diagonalCartan (d : n → R) : diagonal d ∈ diagonalCartan R n :=
  isDiag_diagonal d

/-- The diagonal matrix units lie in the diagonal Cartan subalgebra. -/
theorem single_self_mem_diagonalCartan (i : n) (c : R) : single i i c ∈ diagonalCartan R n := by
  rw [← diagonal_single]
  exact diagonal_mem_diagonalCartan _

instance : IsLieAbelian (diagonalCartan R n) where
  trivial A B := Subtype.ext (by simpa using lie_eq_zero_of_isDiag A.property B.property)

/-! ### Raising and shifting eigenvectors of the diagonal -/

section Raising

variable {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule (Matrix n n R) M]
  [LieModule R (Matrix n n R) M]

/-- If a diagonal matrix `A` satisfies `⁅A, v⁆ = c • v`, then the bracket `⁅r Eₚq, v⁆` satisfies
the eigenvector equation for `A` with the shifted scalar `c + (A p p - A q q)`, which is therefore
an eigenvalue whenever that bracket is nonzero. -/
theorem lie_lie_single_eq_smul_of_isDiag {A : Matrix n n R} (hA : A.IsDiag) {c : R} {v : M}
    (hv : ⁅A, v⁆ = c • v) (p q : n) (r : R) :
    ⁅A, ⁅(single p q r : Matrix n n R), v⁆⁆ =
      (c + (A p p - A q q)) • ⁅(single p q r : Matrix n n R), v⁆ := by
  simpa using lie_pow_toEnd_eq_smul hv (lie_single_of_isDiag hA p q r) 1

/-- **Raising a weight vector.** If `⁅Eᵢᵢ, v⁆ = c • v`, then the bracket `⁅r Eₚq, v⁆` satisfies the
`Eᵢᵢ`-eigenvector equation with the shifted scalar `c + (δᵢₚ - δᵢq)`, which is therefore an
eigenvalue whenever that bracket is nonzero. -/
theorem lie_single_self_lie_single_eq_smul {c : R} {v : M} {i : n}
    (hv : ⁅(single i i 1 : Matrix n n R), v⁆ = c • v) (p q : n) (r : R) :
    ⁅(single i i 1 : Matrix n n R), ⁅(single p q r : Matrix n n R), v⁆⁆ =
      (c + ((Pi.single p 1 : n → R) i - (Pi.single q 1 : n → R) i)) •
        ⁅(single p q r : Matrix n n R), v⁆ := by
  simpa [single_apply, Pi.single_apply, eq_comm] using
    lie_lie_single_eq_smul_of_isDiag
      (mem_diagonalCartan_iff_isDiag.mp (single_self_mem_diagonalCartan i 1)) hv p q r

end Raising

/-! ### Self-normalizing, and the Cartan subalgebra instance -/

variable (R n)

/-- The diagonal Cartan subalgebra is self-normalizing: a matrix normalizing the diagonal matrices
is itself diagonal. -/
@[simp]
theorem diagonalCartan_normalizer_eq_self :
    (diagonalCartan R n).normalizer = diagonalCartan R n := by
  refine le_antisymm (fun X hX => mem_diagonalCartan_iff.mpr fun i j hij => ?_)
    (diagonalCartan R n).le_normalizer
  have hi := single_self_mem_diagonalCartan i (1 : R)
  have h := mem_diagonalCartan_iff.mp
    (((diagonalCartan R n).mem_normalizer_iff' X).mp hX _ hi) i j hij
  rw [lie_apply_of_isDiag (mem_diagonalCartan_iff_isDiag.mp hi)] at h
  simpa [hij] using h

/-- The diagonal matrices form a Cartan subalgebra of `gl n R`: they are nilpotent (indeed abelian)
and self-normalizing. -/
instance instIsCartanSubalgebraDiagonalCartan : (diagonalCartan R n).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := diagonalCartan_normalizer_eq_self R n

/-! ### Coordinates on the diagonal Cartan -/

/-- The diagonal matrices are the image of `n → R` under `Matrix.diagonal`, as a linear
equivalence. -/
def diagonalEquiv : (n → R) ≃ₗ[R] diagonalCartan R n where
  toLinearMap :=
    (Matrix.diagonalLinearMap n R R).codRestrict (diagonalCartan R n).toSubmodule
      diagonal_mem_diagonalCartan
  invFun A := diag (A : Matrix n n R)
  left_inv _ := diag_diagonal _
  right_inv A := Subtype.ext (mem_diagonalCartan_iff_isDiag.mp A.property).diagonal_diag

/-- `diagonalEquiv` sends a tuple to the corresponding diagonal matrix. -/
@[simp]
theorem diagonalEquiv_apply (d : n → R) :
    (diagonalEquiv R n d : Matrix n n R) = diagonal d := (rfl)

/-- The inverse of `diagonalEquiv` reads off the diagonal of a matrix. -/
@[simp]
theorem diagonalEquiv_symm_apply (A : diagonalCartan R n) :
    (diagonalEquiv R n).symm A = diag (A : Matrix n n R) := (rfl)

/-- The diagonal matrix units form a basis of the diagonal Cartan subalgebra. -/
noncomputable def diagonalCartanBasis : Module.Basis n R (diagonalCartan R n) :=
  Module.Basis.ofEquivFun (diagonalEquiv R n).symm

/-- The `i`-th vector of `diagonalCartanBasis` is the diagonal matrix unit `Eᵢᵢ`. -/
@[simp]
theorem diagonalCartanBasis_apply (i : n) :
    (diagonalCartanBasis R n i : Matrix n n R) = single i i 1 := by
  rw [diagonalCartanBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm, diagonalEquiv_apply,
    diagonal_single]

/-- The coordinates of a diagonal matrix in `diagonalCartanBasis` are its diagonal entries. -/
@[simp]
theorem diagonalCartanBasis_repr_apply (A : diagonalCartan R n) (i : n) :
    (diagonalCartanBasis R n).repr A i = (A : Matrix n n R) i i := by
  rw [diagonalCartanBasis, Module.Basis.ofEquivFun_repr_apply, diagonalEquiv_symm_apply, diag_apply]

instance : Module.Free R (diagonalCartan R n) :=
  Module.Free.of_basis (diagonalCartanBasis R n)

instance : Module.Finite R (diagonalCartan R n) :=
  Module.Finite.of_basis (diagonalCartanBasis R n)

/-- The diagonal Cartan subalgebra of `gl n R` has rank the number of indices. -/
theorem finrank_diagonalCartan [StrongRankCondition R] :
    Module.finrank R (diagonalCartan R n) = Fintype.card n := by
  rw [Module.finrank_eq_card_basis (diagonalCartanBasis R n)]

variable {R n}

/-- A diagonal matrix is the combination of the diagonal matrix units with its diagonal entries as
coefficients. -/
theorem sum_smul_diagonalCartanBasis (A : diagonalCartan R n) :
    ∑ i, (A : Matrix n n R) i i • diagonalCartanBasis R n i = A := by
  simpa using (diagonalCartanBasis R n).sum_repr A

/-! ### Weights of `gl n R` are `n`-tuples -/

variable (R n)

/-- Weights of `gl n R` are `n`-tuples: the linear equivalence sending `μ : n → R` to the functional
`A ↦ ∑ i, μ i * A i i` on the diagonal Cartan subalgebra. -/
noncomputable def glWeightEquiv : (n → R) ≃ₗ[R] Module.Dual R (diagonalCartan R n) :=
  (diagonalCartanBasis R n).dualBasis.equivFun.symm

variable {R n}

/-- The weight attached to `μ : n → R` pairs `μ` with the diagonal entries. -/
@[simp]
theorem glWeightEquiv_apply (mu : n → R) (A : diagonalCartan R n) :
    glWeightEquiv R n mu A = ∑ i, mu i * (A : Matrix n n R) i i := by
  simp [glWeightEquiv, Module.Basis.equivFun_symm_apply]

/-- The tuple attached to a weight reads it off on the diagonal matrix units. -/
@[simp]
theorem glWeightEquiv_symm_apply (f : Module.Dual R (diagonalCartan R n)) (i : n) :
    (glWeightEquiv R n).symm f i = f (diagonalCartanBasis R n i) :=
  (diagonalCartanBasis R n).dualBasis_equivFun f i

/-- A vector has general-linear weight `μ` if and only if each diagonal matrix unit acts on it by
the corresponding coordinate `μ i`. -/
@[simp]
theorem mem_weightSpace_glWeightEquiv_iff
    {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule (Matrix n n R) M]
    [LieModule R (Matrix n n R) M]
    (mu : n → R) (x : M) :
    x ∈ LieModule.weightSpace M
        ((glWeightEquiv R n mu : Module.Dual R (diagonalCartan R n)) :
          diagonalCartan R n → R) ↔
      ∀ i : n, ⁅(single i i 1 : Matrix n n R), x⁆ = mu i • x := by
  rw [(diagonalCartanBasis R n).mem_weightSpace_iff_forall_basis (glWeightEquiv R n mu) x]
  refine forall_congr' fun i => ?_
  simp [LieSubalgebra.coe_bracket_of_module, single_apply, Finset.sum_ite_eq]

variable (R n)

/-- The weight `εᵢ - εⱼ` of `gl n R`, as a functional on the diagonal Cartan subalgebra. This is a
weight, not a root: for `i = j` the functional is zero, and the zero weight is never a root. For
`i ≠ j` over a nontrivial ring it is a root, since `TauCeti.single_mem_rootSpace` places the nonzero
matrix unit `Eᵢⱼ` in the root space. -/
noncomputable def glWeightSub (i j : n) : Module.Dual R (diagonalCartan R n) :=
  glWeightEquiv R n (Pi.single i 1 - Pi.single j 1)

variable {R n}

/-- The functional `εᵢ - εⱼ` reads off the difference of two diagonal entries. -/
@[simp]
theorem glWeightSub_apply (i j : n) (A : diagonalCartan R n) :
    glWeightSub R n i j A = (A : Matrix n n R) i i - (A : Matrix n n R) j j := by
  rw [glWeightSub, map_sub, LinearMap.sub_apply, glWeightEquiv_apply, glWeightEquiv_apply]
  simp [Pi.single_apply]

/-- The functionals `εᵢ - εᵢ` vanish. -/
@[simp]
theorem glWeightSub_self (i : n) : glWeightSub R n i i = 0 := by
  simp [glWeightSub]

/-- Every multiple `c Eᵢⱼ` of a matrix unit lies in the root space of `gl n R`, relative to the
diagonal Cartan, for the weight `εᵢ - εⱼ`. For `i = j` this places the diagonal matrix units in the
zero root space. -/
theorem single_mem_rootSpace (i j : n) (c : R) :
    single i j c ∈ LieAlgebra.rootSpace (diagonalCartan R n) (glWeightSub R n i j) :=
  mem_genWeightSpace_of_forall_lie_eq_smul fun A => by
    rw [glWeightSub_apply, lie_single_of_isDiag (mem_diagonalCartan_iff_isDiag.mp A.property)]

end DiagonalCartan

/-! ### A height operator for the matrix unit order -/

section Height

variable {R : Type*} {n : Type*} [Fintype n] [LinearOrder n]

variable (n) in
/-- The integer labels for the height operator of `gl n`: the negative positions of the indices
in increasing order. Their differences are positive for raising matrix units and negative for
lowering matrix units. -/
noncomputable def glHeightLabel : n → ℤ :=
  fun i => -(((monoEquivOfFin n rfl).symm i : Fin (Fintype.card n)) : ℕ)

/-- The label is the negative position in the increasing enumeration of the index type. -/
theorem glHeightLabel_apply (i : n) :
    glHeightLabel n i = -(((monoEquivOfFin n rfl).symm i : Fin (Fintype.card n)) : ℕ) := (rfl)

/-- The labels of the height operator strictly decrease along the ordered indices. -/
theorem strictAnti_glHeightLabel : StrictAnti (glHeightLabel n) := fun a b hab => by
  have h := Fin.lt_def.mp ((monoEquivOfFin n rfl).symm.strictMono hab)
  simpa only [glHeightLabel, neg_lt_neg_iff, Nat.cast_lt] using h

section HeightMatrix

variable [Zero R] [IntCast R] [DecidableEq n]

variable (R n) in
/-- The diagonal height operator of `gl n`, whose diagonal entries are the casts into `R` of the
strictly decreasing integer labels `TauCeti.glHeightLabel`. In `ℤ` (before casting to `R`), the
label differences are positive for raising matrix units and negative for lowering matrix units,
without requiring an order on `R`. -/
noncomputable def glHeightMatrix : Matrix n n R :=
  diagonal fun i => (glHeightLabel n i : R)

/-- The diagonal entries of the height operator are the casts of its integer labels. -/
@[simp]
theorem glHeightMatrix_apply (i j : n) :
    glHeightMatrix R n i j = if i = j then (glHeightLabel n i : R) else 0 :=
  diagonal_apply _ i j

variable (R n) in
/-- The height operator is diagonal. -/
theorem isDiag_glHeightMatrix : (glHeightMatrix R n).IsDiag :=
  isDiag_diagonal _

end HeightMatrix

/-- The height operator is the integer combination of the diagonal matrix units given by its
labels. -/
theorem glHeightMatrix_eq_sum_single [AddCommGroupWithOne R] [DecidableEq n] :
    glHeightMatrix R n = ∑ i, glHeightLabel n i • (single i i 1 : Matrix n n R) := by
  rw [glHeightMatrix, ← sum_single_eq_diagonal]
  simp only [smul_single, zsmul_one]

section SemiringHeight

variable [Semiring R] [IntCast R]

variable (R n) in
/-- Pair an `n`-tuple with the cast integer height labels. On any vector satisfying the diagonal
matrix-unit eigenvector equations over a ring, this gives the scalar by which `glHeightMatrix`
acts (`TauCeti.lie_glHeightMatrix_eq_smul`). This is linear in the tuple, though its values need
not lie in an ordered ring. -/
noncomputable def glHeight : Module.Dual R (n → R) :=
  (dotProductBilin R Rᵐᵒᵖ).flip (fun i => (glHeightLabel n i : R))

/-- Height is the pairing of the tuple with the cast integer diagonal labels. -/
theorem glHeight_apply (mu : n → R) :
    glHeight R n mu = ∑ i, mu i * (glHeightLabel n i : R) := (rfl)

/-- The height of a single-coordinate tuple. -/
@[simp]
theorem glHeight_single [DecidableEq n] (i : n) (c : R) :
    glHeight R n (Pi.single i c) = c * (glHeightLabel n i : R) :=
  single_dotProduct _ c i

end SemiringHeight

/-- A vector satisfying the diagonal matrix-unit eigenvector equations for `μ` satisfies the
height-operator eigenvector equation with scalar `glHeight R n μ`. -/
theorem lie_glHeightMatrix_eq_smul [Ring R] [DecidableEq n] {M : Type*} [AddCommGroup M]
    [Module R M] [LieRingModule (Matrix n n R) M] {mu : n → R} {v : M}
    (hv : ∀ i : n, ⁅(single i i 1 : Matrix n n R), v⁆ = mu i • v) :
    ⁅glHeightMatrix R n, v⁆ = glHeight R n mu • v := by
  rw [glHeightMatrix_eq_sum_single, sum_lie, glHeight_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zsmul_lie, hv, ← Int.cast_smul_eq_zsmul R, ← mul_smul, (Int.cast_commute _ _).eq]

/-- If `⁅glHeightMatrix R n, v⁆ = c • v`, then the bracket `⁅r Eₐb, v⁆` satisfies the
height-operator eigenvector equation with `c` shifted by the cast into `R` of the difference of the
integer labels of `a` and `b`. The shifted scalar is therefore an eigenvalue whenever that bracket
is nonzero. -/
theorem lie_glHeightMatrix_lie_single_eq_smul [CommRing R] [DecidableEq n] {M : Type*}
    [AddCommGroup M] [Module R M] [LieRingModule (Matrix n n R) M]
    [LieModule R (Matrix n n R) M] {c : R} {v : M}
    (hv : ⁅glHeightMatrix R n, v⁆ = c • v) (a b : n) (r : R) :
    ⁅glHeightMatrix R n, ⁅(single a b r : Matrix n n R), v⁆⁆ =
      (c + ((glHeightLabel n a - glHeightLabel n b : ℤ) : R)) •
        ⁅(single a b r : Matrix n n R), v⁆ := by
  simpa [Int.cast_sub] using
    lie_lie_single_eq_smul_of_isDiag (isDiag_glHeightMatrix R n) hv a b r

end Height

end TauCeti
