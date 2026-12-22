/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.Ring

/-!
# The self-duality of a free module given by an invertible matrix

Let `M` be a module over a commutative ring `R` with a finite basis `b`, and let `B` be an
invertible matrix with inverse `C`. Then `M` is its own dual in the category of `R`-modules: the
evaluation is the bilinear form with `bᵢ ⊗ bⱼ ↦ Bᵢⱼ`, and the coevaluation sends `1` to
`∑ᵢⱼ Cᵢⱼ • (bᵢ ⊗ bⱼ)`. The composite of the coevaluation and the evaluation is multiplication by
`∑ᵢⱼ Cᵢⱼ Bᵢⱼ`.

Such a self-duality is the datum which determines a representation of the Temperley–Lieb algebras
on the tensor powers of `M`. The composite of the coevaluation and the evaluation is the value of a
closed loop, and the evaluation followed by the coevaluation is the action of a generator on two
neighbouring tensor factors.

In rank two there are two self-dualities which depend on a unit of `R`. For a unit `q`, the matrix
`!![0, q; 1, 0]` gives the loop value `q + q⁻¹`. For a unit `A`, the matrix `!![0, A; -A⁻¹, 0]`
gives the loop value `-A² - A⁻²`. At `q = -A²` the evaluation followed by the coevaluation is the
same for both, so the two self-dualities give the same action of the generators.

## Main definitions

* `ModuleCat.matrixPairing`: the exact pairing of `M` with itself given by a matrix.
* `ModuleCat.finTwoPairing`, `ModuleCat.finTwoPairingNeg`: the two examples in rank two, with loop
  values `q + q⁻¹` and `-A² - A⁻²`.

## Main results

* `ModuleCat.matrixPairing_evaluation_apply_tmul`, `ModuleCat.matrixPairing_coevaluation_apply`: the
  evaluation and the coevaluation.
* `ModuleCat.matrixPairing_circle`: the composite of the coevaluation and the evaluation.
* `ModuleCat.matrixPairing_evaluation_comp_coevaluation_eq`: rescaling `B` by a unit does not
  change the composite of the evaluation and the coevaluation.
* `ModuleCat.finTwoPairing_evaluation_comp_coevaluation_eq`: the comparison of the two examples at
  `q = -A²`.

## References

* P. Tingley, *A minus sign that used to annoy me but now I know why it is there*,
  [arXiv:1002.0555](https://arxiv.org/abs/1002.0555), for the two sign conventions of the loop
  value.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct

namespace ModuleCat

universe u

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) {B C : Matrix ι ι R}

section Maps

variable (B C)

private noncomputable def matrixCup : R →ₗ[R] M ⊗[R] M :=
  LinearMap.toSpanSingleton R _ (∑ i, ∑ j, C i j • (b i ⊗ₜ[R] b j))

private noncomputable def matrixCap : M ⊗[R] M →ₗ[R] R :=
  TensorProduct.lift (Matrix.toBilin b B)

omit [DecidableEq ι] in
private theorem matrixCup_apply (r : R) :
    matrixCup b C r = r • ∑ i, ∑ j, C i j • (b i ⊗ₜ[R] b j) :=
  LinearMap.toSpanSingleton_apply ..

omit [DecidableEq ι] in
private theorem matrixCup_one : matrixCup b C 1 = ∑ i, ∑ j, C i j • (b i ⊗ₜ[R] b j) := by
  rw [matrixCup_apply, one_smul]

private theorem matrixCap_tmul (x y : M) : matrixCap b B (x ⊗ₜ y) = Matrix.toBilin b B x y :=
  TensorProduct.lift.tmul x y

private theorem matrixCap_basis (i j : ι) : matrixCap b B (b i ⊗ₜ b j) = B i j := by
  rw [matrixCap_tmul, ← LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_toBilin]

end Maps

/-- Expanding `b k` with the entries of a product of matrices which is the identity. -/
private theorem sum_mul_smul_basis {X Y : Matrix ι ι R} (h : X * Y = 1) (k : ι) :
    ∑ i, ∑ j, (X k i * Y i j) • b j = b k := by
  calc ∑ i, ∑ j, (X k i * Y i j) • b j = ∑ j, (X * Y) k j • b j := by
        rw [Finset.sum_comm]
        simp only [Matrix.mul_apply, Finset.sum_smul]
    _ = b k := by simp [h, Matrix.one_apply]

private theorem tmul_smul_eq_one_tmul (r s : R) (m : M) :
    r ⊗ₜ[R] (s • m) = (1 : R) ⊗ₜ[R] ((r * s) • m) := by
  rw [mul_smul, ← TensorProduct.smul_tmul r (1 : R), smul_eq_mul, mul_one]

private theorem smul_tmul_eq_tmul_one (r s : R) (m : M) :
    (s • m) ⊗ₜ[R] r = ((r * s) • m) ⊗ₜ[R] (1 : R) := by
  rw [mul_smul, TensorProduct.smul_tmul r (s • m) (1 : R), smul_eq_mul, mul_one]

private theorem matrixCap_rTensor_comp_matrixCup_lTensor (h : B * C = 1) :
    (matrixCap b B).rTensor M ∘ₗ (TensorProduct.assoc R M M M).symm.toLinearMap ∘ₗ
        (matrixCup b C).lTensor M =
      (TensorProduct.lid R M).symm.toLinearMap ∘ₗ (TensorProduct.rid R M).toLinearMap := by
  refine TensorProduct.ext (b.ext fun k ↦ LinearMap.ext_ring ?_)
  calc (matrixCap b B).rTensor M ((TensorProduct.assoc R M M M).symm (b k ⊗ₜ matrixCup b C 1))
      = ∑ i, ∑ j, B k i ⊗ₜ[R] (C i j • b j) := by
        simp only [matrixCup_one, TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum,
          map_smul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, matrixCap_basis]
    _ = (1 : R) ⊗ₜ[R] b k := by
        rw [← sum_mul_smul_basis b h k]
        simp only [TensorProduct.tmul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          tmul_smul_eq_one_tmul (B k i) (C i j) (b j)
    _ = (TensorProduct.lid R M).symm (TensorProduct.rid R M (b k ⊗ₜ[R] (1 : R))) := by
        rw [TensorProduct.rid_tmul, one_smul, TensorProduct.lid_symm_apply]

private theorem matrixCap_lTensor_comp_matrixCup_rTensor (h : C * B = 1) :
    (matrixCap b B).lTensor M ∘ₗ (TensorProduct.assoc R M M M).toLinearMap ∘ₗ
        (matrixCup b C).rTensor M =
      (TensorProduct.rid R M).symm.toLinearMap ∘ₗ (TensorProduct.lid R M).toLinearMap := by
  have h' : B.transpose * C.transpose = 1 := by
    rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  refine TensorProduct.ext (LinearMap.ext_ring (b.ext fun k ↦ ?_))
  calc (matrixCap b B).lTensor M (TensorProduct.assoc R M M M (matrixCup b C 1 ⊗ₜ b k))
      = ∑ j, ∑ i, (C.transpose j i • b i) ⊗ₜ[R] B.transpose k j := by
        rw [Finset.sum_comm]
        simp only [matrixCup_one, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', map_sum,
          map_smul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, matrixCap_basis,
          Matrix.transpose_apply]
    _ = b k ⊗ₜ[R] (1 : R) := by
        rw [← sum_mul_smul_basis b h' k]
        simp only [TensorProduct.sum_tmul]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
          smul_tmul_eq_tmul_one (B.transpose k j) (C.transpose j i) (b i)
    _ = (TensorProduct.rid R M).symm (TensorProduct.lid R M ((1 : R) ⊗ₜ[R] b k)) := by
        rw [TensorProduct.lid_tmul, one_smul, TensorProduct.rid_symm_apply]

/-- **The self-duality of a free module given by an invertible matrix.** The evaluation is the
bilinear form with matrix `B`, and the coefficients of the coevaluation are the entries of the
inverse matrix `C`. -/
@[instance_reducible]
noncomputable def matrixPairing (h : B * C = 1) :
    ExactPairing (ModuleCat.of R M) (ModuleCat.of R M) where
  coevaluation' := ModuleCat.ofHom (matrixCup b C)
  evaluation' := ModuleCat.ofHom (matrixCap b B)
  coevaluation_evaluation' :=
    ModuleCat.hom_ext (matrixCap_rTensor_comp_matrixCup_lTensor b h)
  evaluation_coevaluation' :=
    ModuleCat.hom_ext (matrixCap_lTensor_comp_matrixCup_rTensor b (mul_eq_one_comm.mp h))

/-- The coevaluation of `matrixPairing`. -/
@[simp]
theorem matrixPairing_coevaluation_apply (h : B * C = 1) (r : R) :
    (matrixPairing b h).coevaluation'.hom r = r • ∑ i, ∑ j, C i j • (b i ⊗ₜ[R] b j) :=
  matrixCup_apply b C r

/-- The evaluation of `matrixPairing` is the bilinear form with matrix `B`. -/
@[simp]
theorem matrixPairing_evaluation_apply_tmul (h : B * C = 1) (x y : M) :
    (matrixPairing b h).evaluation'.hom (x ⊗ₜ[R] y) = Matrix.toBilin b B x y :=
  matrixCap_tmul b B x y

/-- The evaluation of `matrixPairing` on basis vectors. -/
theorem matrixPairing_evaluation_apply_basis_tmul (h : B * C = 1) (i j : ι) :
    (matrixPairing b h).evaluation'.hom (b i ⊗ₜ[R] b j) = B i j :=
  matrixCap_basis b B i j

/-- **The closed circle** of the self-duality given by a matrix `B` with inverse `C` is
`∑ᵢⱼ Cᵢⱼ Bᵢⱼ`. -/
theorem matrixPairing_circle (h : B * C = 1) :
    (matrixPairing b h).coevaluation' ≫ (matrixPairing b h).evaluation' =
      (∑ i, ∑ j, C i j * B i j) • 𝟙 (𝟙_ (ModuleCat.{u} R)) := by
  have hc : matrixCap b B (matrixCup b C 1) = (∑ i, ∑ j, C i j * B i j) • (1 : R) := by
    simp only [matrixCup_one, map_sum, map_smul, matrixCap_basis, smul_eq_mul, mul_one]
  exact ModuleCat.hom_ext (LinearMap.ext_ring hc)

/-- If `B' = c • B` for a scalar `c`, then the evaluation followed by the coevaluation is the same
endomorphism of `M ⊗ M` for both self-dualities. -/
theorem matrixPairing_evaluation_comp_coevaluation_eq {B' C' : Matrix ι ι R} {c : R}
    (h : B * C = 1) (h' : B' * C' = 1) (hB : B' = c • B) :
    (matrixPairing b h').evaluation' ≫ (matrixPairing b h').coevaluation' =
      (matrixPairing b h).evaluation' ≫ (matrixPairing b h).coevaluation' := by
  have hC : C = c • C' := by
    calc C = C * (B' * C') := by rw [h', mul_one]
      _ = C * B * (c • C') := by rw [hB, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
      _ = c • C' := by rw [mul_eq_one_comm.mp h, one_mul]
  have key (i j : ι) : matrixCup b C' (matrixCap b B' (b i ⊗ₜ b j)) =
      matrixCup b C (matrixCap b B (b i ⊗ₜ b j)) := by
    simp only [matrixCap_basis, matrixCup_apply, hB, hC, Matrix.smul_apply, smul_eq_mul,
      Finset.smul_sum, smul_smul, mul_comm, mul_left_comm]
  exact ModuleCat.hom_ext (TensorProduct.ext (b.ext fun i ↦ b.ext fun j ↦ key i j))

end Matrix

/-! ### Rank two -/

section FinTwo

variable (b : Module.Basis (Fin 2) R M)

private theorem finTwo_mul_eq_one (q : Rˣ) :
    !![0, (q : R); 1, 0] * !![0, 1; ((q⁻¹ : Rˣ) : R), 0] = 1 := by
  simp [Matrix.one_fin_two]

private theorem finTwo_mul_eq_one_neg (A : Rˣ) :
    !![0, (A : R); -((A⁻¹ : Rˣ) : R), 0] * !![0, -(A : R); ((A⁻¹ : Rˣ) : R), 0] = 1 := by
  simp [Matrix.one_fin_two]

/-- For a unit `q`, the self-duality of a free module of rank two given by the matrix
`!![0, q; 1, 0]`. Its closed circle is `q + q⁻¹`. -/
@[instance_reducible]
noncomputable def finTwoPairing (q : Rˣ) : ExactPairing (ModuleCat.of R M) (ModuleCat.of R M) :=
  matrixPairing b (finTwo_mul_eq_one q)

/-- For a unit `A`, the self-duality of a free module of rank two given by the matrix
`!![0, A; -A⁻¹, 0]`. Its closed circle is `-A² - A⁻²`. -/
@[instance_reducible]
noncomputable def finTwoPairingNeg (A : Rˣ) : ExactPairing (ModuleCat.of R M) (ModuleCat.of R M) :=
  matrixPairing b (finTwo_mul_eq_one_neg A)

-- The lemmas on `finTwoPairing` and `finTwoPairingNeg` are not `@[simp]`: `simp` sees through these
-- definitions and uses the lemmas on `matrixPairing`.

/-- The coevaluation of `finTwoPairing`. -/
theorem finTwoPairing_coevaluation_apply (q : Rˣ) (r : R) :
    (finTwoPairing b q).coevaluation'.hom r =
      r • (b 0 ⊗ₜ[R] b 1 + ((q⁻¹ : Rˣ) : R) • b 1 ⊗ₜ[R] b 0) :=
  (matrixPairing_coevaluation_apply b _ r).trans (by simp [Fin.sum_univ_two])

/-- The evaluation of `finTwoPairing`. -/
theorem finTwoPairing_evaluation_apply_tmul (q : Rˣ) (x y : M) :
    (finTwoPairing b q).evaluation'.hom (x ⊗ₜ[R] y) =
      Matrix.toBilin b !![0, (q : R); 1, 0] x y :=
  matrixPairing_evaluation_apply_tmul b _ x y

/-- The evaluation of `finTwoPairing` on basis vectors. -/
theorem finTwoPairing_evaluation_apply_basis_tmul (q : Rˣ) (i j : Fin 2) :
    (finTwoPairing b q).evaluation'.hom (b i ⊗ₜ[R] b j) = !![0, (q : R); 1, 0] i j :=
  matrixPairing_evaluation_apply_basis_tmul b _ i j

/-- The coevaluation of `finTwoPairingNeg`. -/
theorem finTwoPairingNeg_coevaluation_apply (A : Rˣ) (r : R) :
    (finTwoPairingNeg b A).coevaluation'.hom r =
      r • (-(A : R) • b 0 ⊗ₜ[R] b 1 + ((A⁻¹ : Rˣ) : R) • b 1 ⊗ₜ[R] b 0) :=
  (matrixPairing_coevaluation_apply b _ r).trans (by simp [Fin.sum_univ_two])

/-- The evaluation of `finTwoPairingNeg`. -/
theorem finTwoPairingNeg_evaluation_apply_tmul (A : Rˣ) (x y : M) :
    (finTwoPairingNeg b A).evaluation'.hom (x ⊗ₜ[R] y) =
      Matrix.toBilin b !![0, (A : R); -((A⁻¹ : Rˣ) : R), 0] x y :=
  matrixPairing_evaluation_apply_tmul b _ x y

/-- The evaluation of `finTwoPairingNeg` on basis vectors. -/
theorem finTwoPairingNeg_evaluation_apply_basis_tmul (A : Rˣ) (i j : Fin 2) :
    (finTwoPairingNeg b A).evaluation'.hom (b i ⊗ₜ[R] b j) =
      !![0, (A : R); -((A⁻¹ : Rˣ) : R), 0] i j :=
  matrixPairing_evaluation_apply_basis_tmul b _ i j

/-- The closed circle of `finTwoPairing b q` is `q + q⁻¹`. -/
theorem finTwoPairing_circle (q : Rˣ) :
    (finTwoPairing b q).coevaluation' ≫ (finTwoPairing b q).evaluation' =
      ((q : R) + ((q⁻¹ : Rˣ) : R)) • 𝟙 (𝟙_ (ModuleCat.{u} R)) :=
  (matrixPairing_circle b _).trans (by simp [Fin.sum_univ_two])

/-- The closed circle of `finTwoPairingNeg b A` is `-A² - A⁻²`. -/
theorem finTwoPairingNeg_circle (A : Rˣ) :
    (finTwoPairingNeg b A).coevaluation' ≫ (finTwoPairingNeg b A).evaluation' =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • 𝟙 (𝟙_ (ModuleCat.{u} R)) := by
  refine (matrixPairing_circle b _).trans (congrArg (· • _) ?_)
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  ring

/-- At `q = -A²` the two self-dualities in rank two have the same composite of the evaluation and
the coevaluation. -/
theorem finTwoPairing_evaluation_comp_coevaluation_eq (A : Rˣ) :
    (finTwoPairing b (-A ^ 2)).evaluation' ≫ (finTwoPairing b (-A ^ 2)).coevaluation' =
      (finTwoPairingNeg b A).evaluation' ≫ (finTwoPairingNeg b A).coevaluation' := by
  refine matrixPairing_evaluation_comp_coevaluation_eq b (c := -(A : R)) _ _ ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two]

end FinTwo

end ModuleCat
