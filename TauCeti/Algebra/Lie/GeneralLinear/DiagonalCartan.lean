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
  and the diagonal height operator they determine.
* `TauCeti.glHeight R n`: evaluation of a weight on the height operator, as a linear functional.

## Main results

* `TauCeti.instIsCartanSubalgebraDiagonalCartan`: `diagonalCartan R n` is a Cartan subalgebra.
* `TauCeti.diagonalCartan_normalizer_eq_self`: the diagonal Cartan is self-normalizing.
* `TauCeti.lie_apply_of_mem_diagonalCartan`: the adjoint action of a diagonal matrix is entrywise
  scaling, by `A a a - A b b` in the `(a, b)` entry.
* `TauCeti.lie_single_of_mem_diagonalCartan`: for diagonal `A`, the matrix unit `Eᵢⱼ` is an
  eigenvector of `ad A` with eigenvalue the difference `A i i - A j j`.
* `TauCeti.single_mem_rootSpace`: consequently `Eᵢⱼ` lies in the root space for the weight
  `εᵢ - εⱼ`.
* `TauCeti.lie_single_self_lie_single_eq_smul`: a matrix unit `Eₚq` shifts the diagonal eigenvalue
  equations by `εₚ - ε_q` in any Lie module.
* `TauCeti.mem_weightSpace_glWeightEquiv_iff`: membership in a weight space is equivalent to the
  coordinate eigenvalue equations for the diagonal matrix units.
* `TauCeti.lie_glHeightMatrix_eq_smul`: a vector of weight `μ` has height eigenvalue
  `glHeight R n μ`.
* `TauCeti.lie_glHeightMatrix_lie_single_eq_smul`: each matrix unit shifts that eigenvalue by the
  difference of its integer labels.

## Implementation notes

The scalars form an arbitrary commutative ring `R`; no field, characteristic, or algebraic closure
hypothesis is used. The index type `n` is finite, with a linear order additionally required for
the height operator. The self-normalizing argument needs only the single matrix unit `Eᵢᵢ` as a
test element, and abelianness is `Matrix.commute_diagonal`.

Mathlib does not register `LieRing.ofAssociativeRing` as a global instance, so, as in
`Mathlib/Algebra/Lie/Matrix.lean`, it is a local instance here.
-/

public section

namespace TauCeti

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] {n : Type*} [DecidableEq n] [Fintype n]

/-- Two diagonal matrices commute, so their Lie bracket vanishes. -/
theorem lie_eq_zero_of_isDiag {A B : Matrix n n R} (hA : A.IsDiag) (hB : B.IsDiag) :
    ⁅A, B⁆ = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, A = diagonal d := ⟨diag A, hA.diagonal_diag.symm⟩
  obtain ⟨e, rfl⟩ : ∃ e, B = diagonal e := ⟨diag B, hB.diagonal_diag.symm⟩
  exact (commute_diagonal d e).lie_eq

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

/-! ### The adjoint action of the diagonal -/

/-- The adjoint action of a diagonal matrix is entrywise scaling: `⁅A, B⁆` has `(a, b)` entry
`(A a a - A b b) * B a b`. Every statement about weight spaces of `gl n R` for the diagonal Cartan
subalgebra ultimately comes from this formula. -/
theorem lie_apply_of_mem_diagonalCartan {A : Matrix n n R} (hA : A ∈ diagonalCartan R n)
    (B : Matrix n n R) (a b : n) : ⁅A, B⁆ a b = (A a a - A b b) * B a b := by
  obtain ⟨d, rfl⟩ : ∃ d, A = diagonal d :=
    ⟨diag A, (mem_diagonalCartan_iff_isDiag.mp hA).diagonal_diag.symm⟩
  simp only [LieRing.of_associative_ring_bracket, Matrix.sub_apply, diagonal_mul, mul_diagonal,
    diagonal_apply_eq]
  ring

/-- The matrix unit `Eᵢⱼ` is an eigenvector of `ad A` for every diagonal `A`, with eigenvalue the
difference `A i i - A j j` of the corresponding diagonal entries. This is the computation
underlying `TauCeti.single_mem_rootSpace`. -/
theorem lie_single_of_mem_diagonalCartan {A : Matrix n n R} (hA : A ∈ diagonalCartan R n)
    (i j : n) (c : R) : ⁅A, single i j c⁆ = (A i i - A j j) • single i j c := by
  ext a b
  rw [lie_apply_of_mem_diagonalCartan hA, Matrix.smul_apply, smul_eq_mul, single_apply]
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp [h]

section Raising

variable {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule (Matrix n n R) M]
  [LieModule R (Matrix n n R) M]

/-- **Raising a weight vector.** Bracketing a simultaneous eigenvector of the diagonal matrix units
of weight `μ` with the matrix unit `Eₚq` satisfies the diagonal eigenvalue equations for
`μ + εₚ - ε_q`, even if the resulting vector is zero. -/
theorem lie_single_self_lie_single_eq_smul {mu : n → R} {v : M}
    (hv : ∀ i : n, ⁅(single i i 1 : Matrix n n R), v⁆ = mu i • v) (p q : n) (i : n) :
    ⁅(single i i 1 : Matrix n n R), ⁅(single p q 1 : Matrix n n R), v⁆⁆
      = (mu + (Pi.single p 1 - Pi.single q 1) : n → R) i •
        ⁅(single p q 1 : Matrix n n R), v⁆ := by
  have hpp : (single i i (1 : R)) p p = (Pi.single p 1 : n → R) i := by
    simp [single_apply, Pi.single_apply, eq_comm]
  have hqq : (single i i (1 : R)) q q = (Pi.single q 1 : n → R) i := by
    simp [single_apply, Pi.single_apply, eq_comm]
  have hlie : ⁅(single i i 1 : Matrix n n R), (single p q 1 : Matrix n n R)⁆
      = ((Pi.single p 1 : n → R) i - (Pi.single q 1 : n → R) i) • single p q 1 := by
    rw [lie_single_of_mem_diagonalCartan (single_self_mem_diagonalCartan i 1) p q 1, hpp, hqq]
  rw [leibniz_lie, hlie, smul_lie, hv i, lie_smul]
  simp only [Pi.add_apply, Pi.sub_apply, add_smul, sub_smul]
  abel

end Raising

/-- A matrix unit shifts the diagonal weight of a vector in a representation. -/
theorem _root_.LieHom.map_single_self_map_single_eq_smul {M : Type*} [AddCommGroup M] [Module R M]
    (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) {mu : n → R} {v : M}
    (hv : ∀ i, ρ (single i i 1) v = mu i • v) (p q i : n) :
    ρ (single i i 1) (ρ (single p q 1) v) =
      (mu + (Pi.single p 1 - Pi.single q 1) : n → R) i • ρ (single p q 1) v := by
  -- The bracket for the pulled-back module is definitionally evaluation of ρ.
  let _ := LieRingModule.compLieHom M ρ
  let _ := LieModule.compLieHom M ρ
  exact lie_single_self_lie_single_eq_smul (mu := mu) (v := v) hv p q i

/-! ### Self-normalizing, and the Cartan subalgebra instance -/

variable (R n)

/-- The diagonal Cartan subalgebra is self-normalizing: a matrix normalizing the diagonal matrices
is itself diagonal. -/
@[simp]
theorem diagonalCartan_normalizer_eq_self :
    (diagonalCartan R n).normalizer = diagonalCartan R n := by
  refine le_antisymm (fun X hX => mem_diagonalCartan_iff.mpr fun i j hij => ?_)
    (diagonalCartan R n).le_normalizer
  have h := (LieSubalgebra.mem_normalizer_iff _ X).mp hX _ (single_self_mem_diagonalCartan i 1)
  rw [mem_diagonalCartan_iff] at h
  have hentry : ⁅X, single i i (1 : R)⁆ i j = -X i j := by
    rw [LieRing.of_associative_ring_bracket]
    simp [Ne.symm hij]
  simpa [hentry] using h i j hij

/-- The diagonal matrices form a Cartan subalgebra of `gl n R`: they are nilpotent (indeed abelian)
and self-normalizing. -/
instance instIsCartanSubalgebraDiagonalCartan : (diagonalCartan R n).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := diagonalCartan_normalizer_eq_self R n

/-! ### Coordinates on the diagonal Cartan -/

/-- The diagonal matrices are the image of `n → R` under `Matrix.diagonal`, as a linear
equivalence. -/
def diagonalEquiv : (n → R) ≃ₗ[R] diagonalCartan R n where
  toFun d := ⟨diagonal d, diagonal_mem_diagonalCartan d⟩
  map_add' _ _ := Subtype.ext (by ext a b; by_cases h : a = b <;> simp [h])
  map_smul' _ _ := Subtype.ext (by ext a b; by_cases h : a = b <;> simp [h])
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
`A ↦ ∑ i, μ i * A i i` on the diagonal Cartan subalgebra, obtained by transporting the self-duality
`Module.Basis.toDualEquiv` of `diagonalCartanBasis` along `diagonalEquiv`. -/
noncomputable def glWeightEquiv : (n → R) ≃ₗ[R] Module.Dual R (diagonalCartan R n) :=
  (diagonalEquiv R n).trans (diagonalCartanBasis R n).toDualEquiv

variable {R n}

/-- The weight attached to `μ : n → R` pairs `μ` with the diagonal entries. -/
@[simp]
theorem glWeightEquiv_apply (mu : n → R) (A : diagonalCartan R n) :
    glWeightEquiv R n mu A = ∑ i, mu i * (A : Matrix n n R) i i := by
  conv_lhs => rw [← sum_smul_diagonalCartanBasis A]
  simp [glWeightEquiv, Module.Basis.toDual_apply_left, mul_comm]

/-- The tuple attached to a weight reads it off on the diagonal matrix units. -/
@[simp]
theorem glWeightEquiv_symm_apply (f : Module.Dual R (diagonalCartan R n)) (i : n) :
    (glWeightEquiv R n).symm f i = f (diagonalCartanBasis R n i) := by
  rw [glWeightEquiv, LinearEquiv.symm_trans_apply, diagonalEquiv_symm_apply, diag_apply,
    ← diagonalCartanBasis_repr_apply, ← Module.Basis.toDual_apply_left,
    ← Module.Basis.toDualEquiv_apply, LinearEquiv.apply_symm_apply]

/-- A vector has general-linear weight `μ` if and only if each diagonal matrix unit acts on it by
the corresponding coordinate `μ i`. -/
@[simp]
theorem mem_weightSpace_glWeightEquiv_iff
    {K M n : Type*} [CommRing K] [Fintype n] [DecidableEq n]
    [AddCommGroup M] [Module K M] [LieRingModule (Matrix n n K) M]
    [LieModule K (Matrix n n K) M]
    (mu : n → K) (x : M) :
    x ∈ LieModule.weightSpace M
        ((glWeightEquiv K n mu : Module.Dual K (diagonalCartan K n)) :
          diagonalCartan K n → K) ↔
      ∀ i : n, ⁅Matrix.single i i (1 : K), x⁆ = mu i • x := by
  constructor
  · intro hx i
    have h := (LieModule.mem_weightSpace _ _).mp hx
      ⟨Matrix.single i i (1 : K), single_self_mem_diagonalCartan i 1⟩
    rw [LieSubalgebra.coe_bracket_of_module, glWeightEquiv_apply] at h
    simpa [Matrix.single_apply, Finset.sum_ite_eq] using h
  · intro hx
    rw [LieModule.mem_weightSpace]
    intro A
    rw [LieSubalgebra.coe_bracket_of_module, glWeightEquiv_apply]
    have hA := (diagonalCartanBasis K n).sum_repr A
    have hsingle (i : n) : Matrix.single i i ((A : Matrix n n K) i i) =
        (A : Matrix n n K) i i • Matrix.single i i (1 : K) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    calc
      ⁅(A : Matrix n n K), x⁆ =
          ∑ i : n, ⁅Matrix.single i i ((A : Matrix n n K) i i), x⁆ := by
        conv_lhs => rw [← hA]
        simp [diagonalCartanBasis_apply, diagonalCartanBasis_repr_apply, sum_lie]
      _ = ∑ i : n, (A : Matrix n n K) i i • ⁅Matrix.single i i (1 : K), x⁆ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hsingle, smul_lie]
      _ = ∑ i : n, (A : Matrix n n K) i i • (mu i • x) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hx i]
      _ = ∑ i : n, (mu i * (A : Matrix n n K) i i) • x := by
        simp [smul_smul, mul_comm]
      _ = (∑ i : n, mu i * (A : Matrix n n K) i i) • x := by
        rw [Finset.sum_smul]

/-! ### A height operator for the matrix unit order -/

section Height

variable [LinearOrder n]

variable (n) in
/-- The integer labels for the height operator of `gl n`: the negative positions of the indices
in increasing order. Their differences are positive for raising matrix units and negative for
lowering matrix units. -/
noncomputable def glHeightLabel : n → ℤ :=
  fun i => -(((monoEquivOfFin n rfl).symm i : Fin (Fintype.card n)) : ℕ)

omit [DecidableEq n] in
/-- The label is the negative position in the increasing enumeration of the index type. -/
theorem glHeightLabel_apply (i : n) :
    glHeightLabel n i = -(((monoEquivOfFin n rfl).symm i : Fin (Fintype.card n)) : ℕ) := (rfl)

omit [DecidableEq n] in
/-- The labels of the height operator strictly decrease along the ordered indices. -/
theorem strictAnti_glHeightLabel : StrictAnti (glHeightLabel n) := fun a b hab => by
  have h := Fin.lt_def.mp ((monoEquivOfFin n rfl).symm.strictMono hab)
  simpa only [glHeightLabel, neg_lt_neg_iff, Nat.cast_lt] using h

variable (R n) in
/-- The diagonal height operator of `gl n`, with the strictly decreasing integer entries
`TauCeti.glHeightLabel`. It assigns positive shifts to raising matrix units and negative shifts
to lowering matrix units, without requiring an order on the scalar ring. -/
noncomputable def glHeightMatrix : Matrix n n R :=
  diagonal fun i => (glHeightLabel n i : R)

/-- The height operator is diagonal. -/
theorem glHeightMatrix_mem_diagonalCartan : glHeightMatrix R n ∈ diagonalCartan R n :=
  diagonal_mem_diagonalCartan _

/-- The entries of the height operator are its integer labels. -/
@[simp]
theorem glHeightMatrix_apply (i j : n) :
    glHeightMatrix R n i j = if i = j then (glHeightLabel n i : R) else 0 := by
  simp [glHeightMatrix, diagonal_apply]

/-- The height operator is the integer combination of the diagonal matrix units given by its
labels. -/
theorem glHeightMatrix_eq_sum_single :
    glHeightMatrix R n = ∑ i, glHeightLabel n i • (single i i 1 : Matrix n n R) := by
  rw [glHeightMatrix, ← sum_single_eq_diagonal]
  simp only [smul_single, zsmul_eq_mul, mul_one]

variable (R n) in
/-- Evaluate a diagonal weight on the height operator. The result is an eigenvalue of that operator
on any vector of the given weight. This is linear in the weight, though its values need not lie
in an ordered ring. -/
noncomputable def glHeight : Module.Dual R (n → R) :=
  ((Module.Dual.eval R (diagonalCartan R n))
    ⟨glHeightMatrix R n, glHeightMatrix_mem_diagonalCartan⟩).comp (glWeightEquiv R n).toLinearMap

/-- Height is the pairing of the weight with the integer diagonal labels. -/
theorem glHeight_apply (mu : n → R) :
    glHeight R n mu = ∑ i, mu i * (glHeightLabel n i : R) := by
  simp [glHeight, glWeightEquiv_apply]

/-- The height of a single-coordinate weight. -/
@[simp]
theorem glHeight_single (i : n) (c : R) :
    glHeight R n (Pi.single i c) = c * (glHeightLabel n i : R) := by
  simp [glHeight_apply, Pi.single_apply]

variable {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule (Matrix n n R) M]
  [LieModule R (Matrix n n R) M]

omit [LieModule R (Matrix n n R) M] in
/-- A simultaneous eigenvector of the diagonal is an eigenvector of the height operator. -/
theorem lie_glHeightMatrix_eq_smul {mu : n → R} {v : M}
    (hv : ∀ i : n, ⁅(single i i 1 : Matrix n n R), v⁆ = mu i • v) :
    ⁅glHeightMatrix R n, v⁆ = glHeight R n mu • v := by
  rw [glHeightMatrix_eq_sum_single, sum_lie, glHeight_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zsmul_lie, hv, ← Int.cast_smul_eq_zsmul R, ← mul_smul, mul_comm]

/-- A matrix unit shifts a height eigenvalue by the difference of its integer labels. -/
theorem lie_glHeightMatrix_lie_single_eq_smul {c : R} {v : M}
    (hv : ⁅glHeightMatrix R n, v⁆ = c • v) (a b : n) :
    ⁅glHeightMatrix R n, ⁅(single a b 1 : Matrix n n R), v⁆⁆ =
      (c + ((glHeightLabel n a - glHeightLabel n b : ℤ) : R)) •
        ⁅(single a b 1 : Matrix n n R), v⁆ := by
  rw [leibniz_lie, lie_single_of_mem_diagonalCartan glHeightMatrix_mem_diagonalCartan,
    smul_lie, hv, lie_smul]
  simp [Int.cast_sub, add_smul, add_comm]

end Height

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
  simp only [glWeightSub, glWeightEquiv_apply, Pi.sub_apply, Pi.single_apply, sub_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The functionals `εᵢ - εᵢ` vanish. -/
@[simp]
theorem glWeightSub_self (i : n) : glWeightSub R n i i = 0 := by
  ext A
  simp

/-- The matrix unit `Eᵢⱼ` lies in the root space of `gl n R`, relative to the diagonal Cartan, for
the weight `εᵢ - εⱼ`. For `i = j` this says that the diagonal Cartan lies in the zero root
space. -/
theorem single_mem_rootSpace (i j : n) (c : R) :
    single i j c ∈ LieAlgebra.rootSpace (diagonalCartan R n) (glWeightSub R n i j) := by
  rw [LieAlgebra.rootSpace, LieModule.mem_genWeightSpace]
  refine fun A => ⟨1, ?_⟩
  simp only [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply,
    _root_.one_apply_eq_self, LieSubalgebra.coe_bracket_of_module, glWeightSub_apply,
    lie_single_of_mem_diagonalCartan A.property i j c, sub_self]

end TauCeti
