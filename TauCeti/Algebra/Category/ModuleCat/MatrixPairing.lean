/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.LinearCombination

/-!
# The self-duality of a free module given by an invertible matrix

Let `M` be a module over a commutative ring `R` with a finite basis `b`, and let `B` be an
invertible matrix with inverse `C`. Then `M` is its own dual in the category of `R`-modules: the
evaluation is the bilinear form with `bᵢ ⊗ bⱼ ↦ Bᵢⱼ`, and the coevaluation sends `1` to
`∑ᵢⱼ Cᵢⱼ • (bᵢ ⊗ bⱼ)`. The composite of the coevaluation and the evaluation is multiplication by
`∑ᵢⱼ Cᵢⱼ Bᵢⱼ`.

In rank two there are two self-dualities which depend on a unit of `R`. For a unit `q`, the matrix
`!![0, q; 1, 0]` gives the value `q + q⁻¹`. For a unit `A`, the matrix `!![0, A; -A⁻¹, 0]` gives the
value `-A² - A⁻²`.

## Main definitions and results

* `ModuleCat.matrixPairing`: the exact pairing of `M` with itself.
* `ModuleCat.matrixPairing_evaluation_basis`, `ModuleCat.matrixPairing_coevaluation_one`: its
  evaluation and coevaluation.
* `ModuleCat.matrixPairing_circle`: the composite of the coevaluation and the evaluation.
* `ModuleCat.matrixPairing_circle_eq_add_inv`, `ModuleCat.matrixPairing_circle_eq_neg_sq_sub_sq`:
  the two examples in rank two.
* `ModuleCat.matrixPairing_evaluation_comp_coevaluation_eq`: rescaling `B` by a unit does not
  change the composite of the evaluation and the coevaluation.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct

namespace ModuleCat

universe u

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) {B C : Matrix ι ι R}

section Maps

variable (B C)

private noncomputable def matrixCup : R →ₗ[R] M ⊗[R] M :=
  LinearMap.toSpanSingleton R _ (∑ i, ∑ j, C i j • (b i ⊗ₜ[R] b j))

private noncomputable def matrixCap : M ⊗[R] M →ₗ[R] R :=
  TensorProduct.lift (Matrix.toBilin b B)

omit [DecidableEq ι] in
private theorem matrixCup_one : matrixCup b C 1 = ∑ i, ∑ j, C i j • (b i ⊗ₜ[R] b j) := by
  simp [matrixCup]

private theorem matrixCap_basis (i j : ι) : matrixCap b B (b i ⊗ₜ b j) = B i j := by
  rw [matrixCap, TensorProduct.lift.tmul, ← LinearMap.BilinForm.toMatrix_apply,
    LinearMap.BilinForm.toMatrix_toBilin]

end Maps

private theorem sum_smul_tmul_left (h : B * C = 1) (k : ι) :
    ∑ i, ∑ j, C i j • (B k i ⊗ₜ[R] b j) = (1 : R) ⊗ₜ[R] b k := by
  have hs (i j : ι) : C i j • (B k i ⊗ₜ[R] b j) = (1 : R) ⊗ₜ[R] ((B k i * C i j) • b j) := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
      smul_eq_mul, mul_one, mul_comm]
  simp_rw [hs, ← TensorProduct.tmul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, h, Matrix.one_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem sum_smul_tmul_right (h : C * B = 1) (k : ι) :
    ∑ i, ∑ j, C i j • (b i ⊗ₜ[R] B j k) = b k ⊗ₜ[R] (1 : R) := by
  have hs (i j : ι) : C i j • (b i ⊗ₜ[R] B j k) = ((C i j * B j k) • b i) ⊗ₜ[R] (1 : R) := by
    rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one, ← smul_eq_mul, TensorProduct.tmul_smul]
  simp_rw [hs, ← TensorProduct.sum_tmul, ← Finset.sum_smul, ← Matrix.mul_apply, h,
    Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem matrixCap_rTensor_comp_matrixCup_lTensor (h : B * C = 1) :
    (matrixCap b B).rTensor M ∘ₗ (TensorProduct.assoc R M M M).symm.toLinearMap ∘ₗ
        (matrixCup b C).lTensor M =
      (TensorProduct.lid R M).symm.toLinearMap ∘ₗ (TensorProduct.rid R M).toLinearMap := by
  refine TensorProduct.ext (b.ext fun k ↦ LinearMap.ext_ring ?_)
  simpa [matrixCup_one, matrixCap_basis, TensorProduct.tmul_sum] using
    sum_smul_tmul_left b h k

private theorem matrixCap_lTensor_comp_matrixCup_rTensor (h : C * B = 1) :
    (matrixCap b B).lTensor M ∘ₗ (TensorProduct.assoc R M M M).toLinearMap ∘ₗ
        (matrixCup b C).rTensor M =
      (TensorProduct.rid R M).symm.toLinearMap ∘ₗ (TensorProduct.lid R M).toLinearMap := by
  refine TensorProduct.ext (LinearMap.ext_ring (b.ext fun k ↦ ?_))
  simpa [matrixCup_one, matrixCap_basis, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul'] using
    sum_smul_tmul_right b h k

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
theorem matrixPairing_coevaluation_one (h : B * C = 1) :
    (matrixPairing b h).coevaluation'.hom (1 : R) = ∑ i, ∑ j, C i j • (b i ⊗ₜ[R] b j) :=
  matrixCup_one b C

/-- The evaluation of `matrixPairing`. -/
theorem matrixPairing_evaluation_basis (h : B * C = 1) (i j : ι) :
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

/-- If `B' = c • B` for a scalar `c` with inverse `c'`, then the evaluation followed by the
coevaluation is the same endomorphism of `M ⊗ M` for both self-dualities. -/
theorem matrixPairing_evaluation_comp_coevaluation_eq {B' C' : Matrix ι ι R} {c c' : R}
    (h : B * C = 1) (h' : B' * C' = 1) (hc : c * c' = 1) (hB : B' = c • B) :
    (matrixPairing b h').evaluation' ≫ (matrixPairing b h').coevaluation' =
      (matrixPairing b h).evaluation' ≫ (matrixPairing b h).coevaluation' := by
  have hC : C' = c' • C := by
    have h1 : c • C' = C := by
      calc c • C' = C * B * (c • C') := by rw [mul_eq_one_comm.mp h, one_mul]
        _ = C * (B' * C') := by rw [hB, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
        _ = C := by rw [h', mul_one]
    rw [← h1, smul_smul, mul_comm c', hc, one_smul]
  have hcup (C : Matrix ι ι R) (r : R) :
      matrixCup b C r = r • ∑ i, ∑ j, C i j • (b i ⊗ₜ[R] b j) := by simp [matrixCup]
  have key (i j : ι) : matrixCup b C' (matrixCap b B' (b i ⊗ₜ b j)) =
      matrixCup b C (matrixCap b B (b i ⊗ₜ b j)) := by
    rw [matrixCap_basis, matrixCap_basis, hcup, hcup]
    simp_rw [hB, hC, Matrix.smul_apply, smul_eq_mul, mul_smul c', ← Finset.smul_sum, smul_smul]
    congr 1
    linear_combination B i j * hc
  exact ModuleCat.hom_ext (TensorProduct.ext (b.ext fun i ↦ b.ext fun j ↦ key i j))

/-! ### Rank two -/

/-- For a unit `q`, the matrix `!![0, q; 1, 0]` has inverse `!![0, 1; q⁻¹, 0]`. -/
theorem _root_.Matrix.fin_two_mul_inv_eq_one (q : Rˣ) :
    !![0, (q : R); 1, 0] * !![0, 1; ((q⁻¹ : Rˣ) : R), 0] = 1 := by
  simp [Matrix.one_fin_two]

/-- For a unit `A`, the matrix `!![0, A; -A⁻¹, 0]` has inverse `!![0, -A; A⁻¹, 0]`. -/
theorem _root_.Matrix.fin_two_mul_neg_eq_one (A : Rˣ) :
    !![0, (A : R); -((A⁻¹ : Rˣ) : R), 0] * !![0, -(A : R); ((A⁻¹ : Rˣ) : R), 0] = 1 := by
  simp [Matrix.one_fin_two]

/-- For a unit `q`, a free module of rank two has a self-duality whose closed circle is
`q + q⁻¹`. -/
theorem matrixPairing_circle_eq_add_inv (b : Module.Basis (Fin 2) R M) (q : Rˣ) :
    (matrixPairing b (Matrix.fin_two_mul_inv_eq_one q)).coevaluation' ≫
        (matrixPairing b (Matrix.fin_two_mul_inv_eq_one q)).evaluation' =
      ((q : R) + ((q⁻¹ : Rˣ) : R)) • 𝟙 (𝟙_ (ModuleCat.{u} R)) := by
  rw [matrixPairing_circle]
  simp [Fin.sum_univ_two]

/-- For a unit `A`, a free module of rank two has a self-duality whose closed circle is
`-A² - A⁻²`. -/
theorem matrixPairing_circle_eq_neg_sq_sub_sq (b : Module.Basis (Fin 2) R M) (A : Rˣ) :
    (matrixPairing b (Matrix.fin_two_mul_neg_eq_one A)).coevaluation' ≫
        (matrixPairing b (Matrix.fin_two_mul_neg_eq_one A)).evaluation' =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • 𝟙 (𝟙_ (ModuleCat.{u} R)) := by
  rw [matrixPairing_circle]
  congr 1
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  ring

/-- At `q = -A²` the two self-dualities in rank two have the same composite of the evaluation and
the coevaluation. -/
theorem matrixPairing_fin_two_evaluation_comp_coevaluation_eq (b : Module.Basis (Fin 2) R M)
    (A : Rˣ) :
    (matrixPairing b (Matrix.fin_two_mul_inv_eq_one (-A ^ 2))).evaluation' ≫
        (matrixPairing b (Matrix.fin_two_mul_inv_eq_one (-A ^ 2))).coevaluation' =
      (matrixPairing b (Matrix.fin_two_mul_neg_eq_one A)).evaluation' ≫
        (matrixPairing b (Matrix.fin_two_mul_neg_eq_one A)).coevaluation' := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  refine matrixPairing_evaluation_comp_coevaluation_eq b (c := -(A : R))
    (c' := -((A⁻¹ : Rˣ) : R)) _ _ (by linear_combination hA) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two]

end ModuleCat
