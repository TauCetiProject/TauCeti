/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.CosetBasis
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basis
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions

/-!
# One-strand induction in right coset coordinates

For a module `M` over the stage `Hₙ`, the balanced tensor product `Hₙ₊₁ ⊗[Hₙ] M`
identifies with `Fin (n + 1) → M`. The coordinate indexed by `m` corresponds to
`(T_m ⋯ T_(n-1)) ⊗ v`. Transporting left multiplication gives `stageInductionRep`.
The four generator formulas compute this action on elementary coordinate vectors:
the adjacent cosets mix through the Hecke quadratic relation, while all other cosets
carry a generator action on `M`.

These are integral induction matrices, valid for arbitrary coefficient rings and modules,
including at roots of unity. They allow maps out of an induced module to be computed on
the right coset vectors without choosing a semisimple decomposition. The stages are the
images of the finite Hecke algebras under their canonical embeddings.

## References

* V. F. R. Jones, *Hecke algebra representations of braid groups and link polynomials*,
  Ann. of Math. 126 (1987), 335–388, Section 4.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public noncomputable section

namespace TauCeti.InfiniteTypeAHeckeAlgebra

open MulOpposite

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}

attribute [local instance] rightStageModule
attribute [local instance 100] BalancedTensorProduct.leftModule
  BalancedTensorProduct.leftIsScalarTower

variable (M : Type*) [AddCommGroup M] [Module R M] [Module (stage R q n) M]
  [IsScalarTower R (stage R q n) M]

/-- Tensor induction from `Hₙ` to `Hₙ₊₁`, in the ascending right coset coordinates. -/
def stageInductionEquiv :
    BalancedTensorProduct R (stage R q n) (stage R q (n + 1)) M ≃ₗ[R]
      (Fin (n + 1) → M) :=
  (cosetRightBasis n).balancedTensorProductEquiv ≪≫ₗ
    Finsupp.linearEquivFunOnFinite R M (Fin (n + 1))

/-- The coordinate of `x ⊗ v` is the corresponding right coset coefficient of `x` acting on `v`. -/
@[simp]
theorem stageInductionEquiv_tmul_apply (x : stage R q (n + 1)) (v : M) (m : Fin (n + 1)) :
    stageInductionEquiv M (BalancedTensorProduct.tmul R (stage R q n) x v) m =
      (cosetEquivRight R q n).symm x m • v := by
  simp [stageInductionEquiv]

/-- A tensor with a right coset representative has just one nonzero coordinate. -/
@[simp]
theorem stageInductionEquiv_basis_tmul (m : Fin (n + 1)) (v : M) :
    stageInductionEquiv M
      (BalancedTensorProduct.tmul R (stage R q n) (cosetRightBasis n m) v) = Pi.single m v := by
  ext j
  simp [stageInductionEquiv, Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- The inverse inserts the ascending coset representative in the first tensor factor. -/
@[simp]
theorem stageInductionEquiv_symm_single (m : Fin (n + 1)) (v : M) :
    (stageInductionEquiv M).symm (Pi.single m v) =
      BalancedTensorProduct.tmul R (stage R q n) (cosetRightBasis n m) v := by
  apply (stageInductionEquiv M).injective
  simp

/-- The inverse coordinate map reconstructs a tensor by summing over all right cosets. -/
theorem stageInductionEquiv_symm_apply (v : Fin (n + 1) → M) :
    (stageInductionEquiv M).symm v =
      ∑ m, BalancedTensorProduct.tmul R (stage R q n) (cosetRightBasis n m) (v m) := by
  apply (stageInductionEquiv M).injective
  simp only [LinearEquiv.apply_symm_apply, map_sum, stageInductionEquiv_basis_tmul]
  exact (Finset.univ_sum_single v).symm

/-- The induced Hecke action in right coset coordinates, transported from tensor induction. -/
def stageInductionRep : stage R q (n + 1) →ₐ[R] Module.End R (Fin (n + 1) → M) :=
  ((stageInductionEquiv M).conjAlgEquiv R).toAlgHom.comp
    (Algebra.lsmul R R
      (BalancedTensorProduct R (stage R q n) (stage R q (n + 1)) M))

/-- The coset action is left multiplication transported through the tensor-coordinate map. -/
theorem stageInductionRep_apply (a : stage R q (n + 1)) (v : Fin (n + 1) → M) :
    stageInductionRep M a v =
      stageInductionEquiv (R := R) (q := q) M
        (a • (stageInductionEquiv (R := R) (q := q) M).symm v) := (rfl)

/-- In coset coordinates, the induced action multiplies the first factor of a tensor. -/
@[simp]
theorem stageInductionRep_tmul (a x : stage R q (n + 1)) (v : M) :
    stageInductionRep M a
        (stageInductionEquiv M (BalancedTensorProduct.tmul R (stage R q n) x v)) =
      stageInductionEquiv M (BalancedTensorProduct.tmul R (stage R q n) (a * x) v) := by
  rw [stageInductionRep_apply, LinearEquiv.symm_apply_apply,
    BalancedTensorProduct.smul_tmul_left, smul_eq_mul]

/-- The action on one coordinate is multiplication of the corresponding coset representative. -/
theorem stageInductionRep_single (a : stage R q (n + 1)) (m : Fin (n + 1)) (v : M) :
    stageInductionRep M a (Pi.single m v) =
      stageInductionEquiv M
        (BalancedTensorProduct.tmul R (stage R q n) (a * cosetRightBasis n m) v) := by
  rw [← stageInductionEquiv_basis_tmul (R := R) (q := q) M m v, stageInductionRep_tmul]

/-- A right coefficient of a coset representative passes to the inducing module. -/
@[simp]
theorem stageInductionEquiv_basis_mul_tmul (m : Fin (n + 1)) (b : stage R q n) (v : M) :
    stageInductionEquiv M (BalancedTensorProduct.tmul R (stage R q n)
      (cosetRightBasis n m * Subalgebra.inclusion (stage_mono n.le_succ) b) v) =
      Pi.single m (b • v) := by
  have h := congrArg (stageInductionEquiv (R := R) (q := q) M)
    (BalancedTensorProduct.balance R (stage R q n) b (cosetRightBasis n m) v)
  simpa only [rightStageModule_smul, unop_op, stageInductionEquiv_basis_tmul] using h

/-- Below the two adjacent cosets, `Tᵢ` acts on the same coordinate through `Tᵢ` on `M`. -/
@[simp]
theorem stageInductionRep_T_single_of_add_one_lt (i : Fin n) (m : Fin (n + 1))
    (h : i.val + 1 < m.val) (v : M) :
    stageInductionRep M ⟨T q i, T_mem_stage (by omega)⟩ (Pi.single m v) =
      Pi.single m ((⟨T q i, T_mem_stage (by omega)⟩ : stage R q n) • v) := by
  have hp : (⟨T q i, T_mem_stage (by omega)⟩ : stage R q (n + 1)) * cosetRightBasis n m =
      cosetRightBasis n m * Subalgebra.inclusion (stage_mono n.le_succ)
        ⟨T q i, T_mem_stage (by omega)⟩ := by
    apply Subtype.ext
    simpa only [Subalgebra.coe_mul, Subalgebra.coe_inclusion, coe_cosetRightBasis,
      reverse_mul, reverse_T] using
      congrArg (reverse q) (cosetRep_mul_T_of_add_one_lt (q := q) (n := n) h)
  rw [stageInductionRep_single, hp, stageInductionEquiv_basis_mul_tmul]

/-- `Tᵢ` sends the `(i + 1)`-st coset vector to the `i`-th coset vector. -/
@[simp]
theorem stageInductionRep_T_single_succ (i : Fin n) (v : M) :
    stageInductionRep M ⟨T q i, T_mem_stage (by omega)⟩ (Pi.single i.succ v) =
      Pi.single i.castSucc v := by
  have hp : (⟨T q i, T_mem_stage (by omega)⟩ : stage R q (n + 1)) *
      cosetRightBasis n i.succ = cosetRightBasis n i.castSucc := by
    apply Subtype.ext
    simpa only [Subalgebra.coe_mul, coe_cosetRightBasis, Fin.val_succ, Fin.val_castSucc,
      reverse_mul, reverse_T] using
      congrArg (reverse q) (cosetRep_succ_mul_T (q := q) i.isLt)
  rw [stageInductionRep_single, hp, stageInductionEquiv_basis_tmul]

/-- The quadratic relation gives the diagonal coefficient `q - q⁻¹` and the next coset vector. -/
@[simp]
theorem stageInductionRep_T_single_self (i : Fin n) (v : M) :
    stageInductionRep M ⟨T q i, T_mem_stage (by omega)⟩ (Pi.single i.castSucc v) =
      ((q : R) - ↑q⁻¹) • (Pi.single i.castSucc v : Fin (n + 1) → M) + Pi.single i.succ v := by
  have hp : (⟨T q i, T_mem_stage (by omega)⟩ : stage R q (n + 1)) *
      cosetRightBasis n i.castSucc =
      ((q : R) - ↑q⁻¹) • cosetRightBasis n i.castSucc + cosetRightBasis n i.succ := by
    apply Subtype.ext
    simpa only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_smul,
      coe_cosetRightBasis, Fin.val_succ, Fin.val_castSucc, reverse_mul, reverse_T,
      map_add, map_smul] using congrArg (reverse q) (cosetRep_mul_T_self (q := q) i.isLt)
  rw [stageInductionRep_single, hp, BalancedTensorProduct.add_tmul,
    BalancedTensorProduct.smul_tmul, map_add, map_smul,
    stageInductionEquiv_basis_tmul, stageInductionEquiv_basis_tmul]

/-- Above the two adjacent cosets, `T_(j+1)` acts in place through `Tⱼ` on `M`. -/
@[simp]
theorem stageInductionRep_T_single_of_le (j : ℕ) (hj : j + 1 < n) (m : Fin (n + 1))
    (hm : m.val ≤ j) (v : M) :
    stageInductionRep M ⟨T q (j + 1), T_mem_stage (by omega)⟩ (Pi.single m v) =
      Pi.single m ((⟨T q j, T_mem_stage (by omega)⟩ : stage R q n) • v) := by
  have hp : (⟨T q (j + 1), T_mem_stage (by omega)⟩ : stage R q (n + 1)) * cosetRightBasis n m =
      cosetRightBasis n m * Subalgebra.inclusion (stage_mono n.le_succ)
        ⟨T q j, T_mem_stage (by omega)⟩ := by
    apply Subtype.ext
    simpa only [Subalgebra.coe_mul, Subalgebra.coe_inclusion, coe_cosetRightBasis,
      reverse_mul, reverse_T] using
      congrArg (reverse q) (cosetRep_mul_T_succ (q := q) hm (by omega : j + 2 ≤ n))
  rw [stageInductionRep_single, hp, stageInductionEquiv_basis_mul_tmul]

end TauCeti.InfiniteTypeAHeckeAlgebra
