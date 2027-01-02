/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.CategoryTheory.Monoidal.Rigid.Rescale
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
import TauCeti.LinearAlgebra.Matrix.Module

/-!
# The self-duality of a free module given by an invertible matrix

Let `M` be a module over a commutative ring `R` with a finite basis `b`, and let `B` be an
invertible matrix with inverse `C`. Then `M` is its own dual in the category of `R`-modules: the
evaluation is the bilinear form with `bᵢ ⊗ bⱼ ↦ Bᵢⱼ`, and the coevaluation sends `1` to
`∑ᵢⱼ Cᵢⱼ • (bᵢ ⊗ bⱼ)`. The coevaluation followed by the evaluation is multiplication by
`∑ᵢⱼ Cᵢⱼ Bᵢⱼ`.

Such a self-duality is the datum which determines a representation of the Temperley–Lieb algebras
on the tensor powers of `M`. The coevaluation followed by the evaluation is the parameter `δ` of
these algebras, and the evaluation followed by the coevaluation is the action of a generator on two
neighbouring tensor factors.

In rank two there are two self-dualities which depend on a unit of `R`. For a unit `q` and the
matrix `!![0, q; 1, 0]`, the coevaluation followed by the evaluation is multiplication by `q + q⁻¹`.
For a unit `A` and the matrix `!![0, A; -A⁻¹, 0]`, it is multiplication by `-A² - A⁻²`. At `q = -A²`
the evaluation followed by the coevaluation is the same for both, so the two self-dualities give the
same action of the generators.

## Main definitions

* `Module.Basis.matrixPairing`: the exact pairing of `M` with itself given by a matrix.
* `Module.Basis.finTwoPairing`, `Module.Basis.finTwoPairingNeg`: the two examples in rank two,
  given by the matrices `!![0, q; 1, 0]` and `!![0, A; -A⁻¹, 0]`.

## Main results

* `Module.Basis.matrixPairing_evaluation_apply_tmul`,
  `Module.Basis.matrixPairing_coevaluation_apply`: the evaluation and the coevaluation.
* `Module.Basis.matrixPairing_coevaluation_comp_evaluation`: the coevaluation followed by the
  evaluation is multiplication by `∑ᵢⱼ Cᵢⱼ Bᵢⱼ`.
* `Module.Basis.matrixPairing_evaluation_comp_coevaluation_eq`: rescaling `B` by a unit does not
  change the evaluation followed by the coevaluation.
* `Module.Basis.finTwoPairing_coevaluation_comp_evaluation`,
  `Module.Basis.finTwoPairingNeg_coevaluation_comp_evaluation`: in the two examples, the
  coevaluation followed by the evaluation is multiplication by `q + q⁻¹` and by `-A² - A⁻²`. At
  `A = 1` the latter is `-2` (`Module.Basis.finTwoPairingNeg_one_circle`).
* `Module.Basis.finTwoPairingNeg_eq_rescale`,
  `Module.Basis.finTwoPairing_evaluation_comp_coevaluation_eq`: the comparison of the two examples
  at `q = -A²`.

## References

* P. Tingley, *A minus sign that used to annoy me but now I know why it is there*,
  [arXiv:1002.0555](https://arxiv.org/abs/1002.0555), for the two sign conventions in rank
  two.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct

namespace Module.Basis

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

private theorem matrixCap_rTensor_comp_matrixCup_lTensor (h : B * C = 1) :
    (matrixCap b B).rTensor M ∘ₗ (TensorProduct.assoc R M M M).symm.toLinearMap ∘ₗ
        (matrixCup b C).lTensor M =
      (TensorProduct.lid R M).symm.toLinearMap ∘ₗ (TensorProduct.rid R M).toLinearMap := by
  refine TensorProduct.ext (b.ext fun k ↦ LinearMap.ext_ring ?_)
  -- The first and the last term are the values of the two composites at `b k ⊗ₜ 1`, by definition.
  calc (matrixCap b B).rTensor M ((TensorProduct.assoc R M M M).symm (b k ⊗ₜ matrixCup b C 1))
      = ∑ i, B k i ⊗ₜ[R] ∑ j, C i j • b j := by
        simp only [matrixCup_one, TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum,
          map_smul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, matrixCap_basis]
    _ = (1 : R) ⊗ₜ[R] ∑ i, B k i • ∑ j, C i j • b j := by
        rw [TensorProduct.tmul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [TensorProduct.tmul_smul, ← TensorProduct.tmul_eq_smul_one_tmul]
    _ = (1 : R) ⊗ₜ[R] b k := by
        rw [← Matrix.sum_mul_apply_smul, h]
        simp [Matrix.one_apply]
    _ = (TensorProduct.lid R M).symm (TensorProduct.rid R M (b k ⊗ₜ[R] (1 : R))) := by
        rw [TensorProduct.rid_tmul, one_smul, TensorProduct.lid_symm_apply]

private theorem matrixCap_lTensor_comp_matrixCup_rTensor (h : C * B = 1) :
    (matrixCap b B).lTensor M ∘ₗ (TensorProduct.assoc R M M M).toLinearMap ∘ₗ
        (matrixCup b C).rTensor M =
      (TensorProduct.rid R M).symm.toLinearMap ∘ₗ (TensorProduct.lid R M).toLinearMap := by
  have h' : B.transpose * C.transpose = 1 := by
    rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  refine TensorProduct.ext (LinearMap.ext_ring (b.ext fun k ↦ ?_))
  -- The first and the last term are the values of the two composites at `1 ⊗ₜ b k`, by definition.
  calc (matrixCap b B).lTensor M (TensorProduct.assoc R M M M (matrixCup b C 1 ⊗ₜ b k))
      = ∑ j, (∑ i, C.transpose j i • b i) ⊗ₜ[R] B.transpose k j := by
        simp only [matrixCup_one, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', map_sum,
          map_smul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, matrixCap_basis,
          Matrix.transpose_apply]
        exact Finset.sum_comm
    _ = (∑ j, B.transpose k j • ∑ i, C.transpose j i • b i) ⊗ₜ[R] (1 : R) := by
        rw [TensorProduct.sum_tmul]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, smul_eq_mul, mul_one]
    _ = b k ⊗ₜ[R] (1 : R) := by
        rw [← Matrix.sum_mul_apply_smul, h']
        simp [Matrix.one_apply]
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
  -- The whiskerings, associators and unitors of `ModuleCat R` are the linear maps of the two lemmas
  -- by definition.
  coevaluation_evaluation' :=
    ModuleCat.hom_ext (matrixCap_rTensor_comp_matrixCup_lTensor b h)
  evaluation_coevaluation' :=
    ModuleCat.hom_ext (matrixCap_lTensor_comp_matrixCup_rTensor b (mul_eq_one_comm.mp h))

-- The coevaluation and the evaluation of `matrixPairing` are `matrixCup` and `matrixCap` by
-- definition, so the lemmas below follow from those on the two linear maps.

/-- The coevaluation of `matrixPairing`. -/
@[simp]
theorem matrixPairing_coevaluation_apply (h : B * C = 1) (r : R) :
    (@ExactPairing.coevaluation _ _ _ _ _ (matrixPairing b h)).hom r =
      r • ∑ i, ∑ j, C i j • (b i ⊗ₜ[R] b j) :=
  matrixCup_apply b C r

-- In the lemmas on the evaluation, the type ascription on the pure tensor is needed for `simp`: it
-- reduces the carrier of `ModuleCat.of R M` to `M`, and then finds only a left side stated in `M`.

/-- The evaluation of `matrixPairing` is the bilinear form with matrix `B`. -/
@[simp]
theorem matrixPairing_evaluation_apply_tmul (h : B * C = 1) (x y : M) :
    (@ExactPairing.evaluation _ _ _ _ _ (matrixPairing b h)).hom (x ⊗ₜ[R] y : M ⊗[R] M) =
      Matrix.toBilin b B x y :=
  matrixCap_tmul b B x y

/-- The evaluation of `matrixPairing` on basis vectors. -/
@[simp high]
theorem matrixPairing_evaluation_apply_basis_tmul (h : B * C = 1) (i j : ι) :
    (@ExactPairing.evaluation _ _ _ _ _ (matrixPairing b h)).hom (b i ⊗ₜ[R] b j : M ⊗[R] M) =
      B i j :=
  matrixCap_basis b B i j

/-- For the self-duality given by a matrix `B` with inverse `C`, the coevaluation followed by the
evaluation is multiplication by `∑ᵢⱼ Cᵢⱼ Bᵢⱼ`. -/
@[simp]
theorem matrixPairing_coevaluation_comp_evaluation (h : B * C = 1) :
    @ExactPairing.coevaluation _ _ _ _ _ (matrixPairing b h) ≫
        @ExactPairing.evaluation _ _ _ _ _ (matrixPairing b h) =
      (∑ i, ∑ j, C i j * B i j) • 𝟙 (𝟙_ (ModuleCat.{u} R)) := by
  have hc : matrixCap b B (matrixCup b C 1) = (∑ i, ∑ j, C i j * B i j) • (1 : R) := by
    simp only [matrixCup_one, map_sum, map_smul, matrixCap_basis, smul_eq_mul, mul_one]
  exact ModuleCat.hom_ext (LinearMap.ext_ring hc)

/-- If `B' = c • B` for a scalar `c`, then the evaluation followed by the coevaluation is the same
endomorphism of `M ⊗ M` for both self-dualities. -/
theorem matrixPairing_evaluation_comp_coevaluation_eq {B' C' : Matrix ι ι R} {c : R}
    (h : B * C = 1) (h' : B' * C' = 1) (hB : B' = c • B) :
    @ExactPairing.evaluation _ _ _ _ _ (matrixPairing b h') ≫
        @ExactPairing.coevaluation _ _ _ _ _ (matrixPairing b h') =
      @ExactPairing.evaluation _ _ _ _ _ (matrixPairing b h) ≫
        @ExactPairing.coevaluation _ _ _ _ _ (matrixPairing b h) := by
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

/-- For a unit `q`, the self-duality of a free module of rank two given by the matrix
`!![0, q; 1, 0]`. The coevaluation followed by the evaluation is multiplication by `q + q⁻¹`. -/
@[instance_reducible]
noncomputable def finTwoPairing (q : Rˣ) : ExactPairing (ModuleCat.of R M) (ModuleCat.of R M) :=
  matrixPairing b (B := !![0, (q : R); 1, 0]) (C := !![0, 1; ((q⁻¹ : Rˣ) : R), 0]) <| by
    simp [Matrix.one_fin_two]

/-- For a unit `A`, the self-duality of a free module of rank two given by the matrix
`!![0, A; -A⁻¹, 0]`. The coevaluation followed by the evaluation is multiplication by
`-A² - A⁻²`. -/
@[instance_reducible]
noncomputable def finTwoPairingNeg (A : Rˣ) : ExactPairing (ModuleCat.of R M) (ModuleCat.of R M) :=
  matrixPairing b (B := !![0, (A : R); -((A⁻¹ : Rˣ) : R), 0])
    (C := !![0, -(A : R); ((A⁻¹ : Rˣ) : R), 0]) <| by simp [Matrix.one_fin_two]

-- The `simp` lemmas on `finTwoPairing` and `finTwoPairingNeg` have high priority: where `simp` can
-- see through these definitions, it would otherwise use the lemmas on `matrixPairing`. Both are
-- given by `matrixPairing` by definition, so the proofs start from those lemmas.

/-- The coevaluation of `finTwoPairing`. -/
@[simp high]
theorem finTwoPairing_coevaluation_apply (q : Rˣ) (r : R) :
    (@ExactPairing.coevaluation _ _ _ _ _ (finTwoPairing b q)).hom r =
      r • (b 0 ⊗ₜ[R] b 1 + ((q⁻¹ : Rˣ) : R) • b 1 ⊗ₜ[R] b 0) :=
  (matrixPairing_coevaluation_apply b _ r).trans (by simp [Fin.sum_univ_two])

/-- The coevaluation of `finTwoPairingNeg`. -/
@[simp high]
theorem finTwoPairingNeg_coevaluation_apply (A : Rˣ) (r : R) :
    (@ExactPairing.coevaluation _ _ _ _ _ (finTwoPairingNeg b A)).hom r =
      r • (-(A : R) • b 0 ⊗ₜ[R] b 1 + ((A⁻¹ : Rˣ) : R) • b 1 ⊗ₜ[R] b 0) :=
  (matrixPairing_coevaluation_apply b _ r).trans (by simp [Fin.sum_univ_two])

/-- The evaluation of `finTwoPairing` is the bilinear form with matrix `!![0, q; 1, 0]`. -/
@[simp high]
theorem finTwoPairing_evaluation_apply_tmul (q : Rˣ) (x y : M) :
    (@ExactPairing.evaluation _ _ _ _ _ (finTwoPairing b q)).hom (x ⊗ₜ[R] y : M ⊗[R] M) =
      (q : R) * (b.repr x 0 * b.repr y 1) + b.repr x 1 * b.repr y 0 := by
  refine (matrixPairing_evaluation_apply_tmul b _ x y).trans ?_
  simp only [Matrix.toBilin_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
  ring

/-- The evaluation of `finTwoPairingNeg` is the bilinear form with matrix `!![0, A; -A⁻¹, 0]`. -/
@[simp high]
theorem finTwoPairingNeg_evaluation_apply_tmul (A : Rˣ) (x y : M) :
    (@ExactPairing.evaluation _ _ _ _ _ (finTwoPairingNeg b A)).hom (x ⊗ₜ[R] y : M ⊗[R] M) =
      (A : R) * (b.repr x 0 * b.repr y 1) - ((A⁻¹ : Rˣ) : R) * (b.repr x 1 * b.repr y 0) := by
  refine (matrixPairing_evaluation_apply_tmul b _ x y).trans ?_
  simp only [Matrix.toBilin_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
  ring

/-- For `finTwoPairing b q`, the coevaluation followed by the evaluation is multiplication by
`q + q⁻¹`. -/
@[simp high]
theorem finTwoPairing_coevaluation_comp_evaluation (q : Rˣ) :
    @ExactPairing.coevaluation _ _ _ _ _ (finTwoPairing b q) ≫
        @ExactPairing.evaluation _ _ _ _ _ (finTwoPairing b q) =
      ((q : R) + ((q⁻¹ : Rˣ) : R)) • 𝟙 (𝟙_ (ModuleCat.{u} R)) :=
  (matrixPairing_coevaluation_comp_evaluation b _).trans (by simp [Fin.sum_univ_two])

/-- For `finTwoPairingNeg b A`, the coevaluation followed by the evaluation is multiplication by
`-A² - A⁻²`. -/
@[simp high]
theorem finTwoPairingNeg_coevaluation_comp_evaluation (A : Rˣ) :
    @ExactPairing.coevaluation _ _ _ _ _ (finTwoPairingNeg b A) ≫
        @ExactPairing.evaluation _ _ _ _ _ (finTwoPairingNeg b A) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • 𝟙 (𝟙_ (ModuleCat.{u} R)) := by
  refine (matrixPairing_coevaluation_comp_evaluation b _).trans (congrArg (· • _) ?_)
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  ring

/-- For `finTwoPairingNeg b 1`, given by the matrix `!![0, 1; -1, 0]`, the coevaluation followed by
the evaluation is multiplication by `-2`. -/
theorem finTwoPairingNeg_one_circle :
    @ExactPairing.coevaluation _ _ _ _ _ (finTwoPairingNeg b 1) ≫
        @ExactPairing.evaluation _ _ _ _ _ (finTwoPairingNeg b 1) =
      (-2 : R) • 𝟙 (𝟙_ (ModuleCat.{u} R)) := by
  rw [finTwoPairingNeg_coevaluation_comp_evaluation]
  congr 1
  rw [inv_one, Units.val_one]
  ring

/-- At `q = -A²` the second self-duality in rank two is the first one with its coevaluation
multiplied by `-A` and its evaluation by `(-A)⁻¹`. -/
theorem finTwoPairingNeg_eq_rescale (A : Rˣ) :
    finTwoPairingNeg b A = (finTwoPairing b (-A ^ 2)).rescale (-A) := by
  refine ExactPairing.ext_of_evaluation_eq _ _ ?_
  rw [ExactPairing.rescale_evaluation]
  refine ModuleCat.hom_ext (TensorProduct.ext' fun x y ↦ ?_)
  rw [ModuleCat.hom_smul, LinearMap.smul_apply]
  -- The evaluations are stated on `ModuleCat.of R M ⊗ ModuleCat.of R M`, whose carrier is
  -- `M ⊗[R] M` by definition. The two lemmas are composed as terms up to this identification.
  refine (finTwoPairingNeg_evaluation_apply_tmul b A x y).trans ?_
  refine Eq.trans ?_ (congrArg (fun r : R ↦ (((-A)⁻¹ : Rˣ) : R) • r)
    (finTwoPairing_evaluation_apply_tmul b (-A ^ 2) x y)).symm
  simp only [smul_eq_mul, inv_neg, Units.val_neg, Units.val_pow_eq_pow_val]
  linear_combination (-(A : R) * (b.repr x 0 * b.repr y 1)) * A.inv_mul

/-- At `q = -A²` the evaluation followed by the coevaluation is the same for the two self-dualities
in rank two. -/
theorem finTwoPairing_evaluation_comp_coevaluation_eq (A : Rˣ) :
    @ExactPairing.evaluation _ _ _ _ _ (finTwoPairing b (-A ^ 2)) ≫
        @ExactPairing.coevaluation _ _ _ _ _ (finTwoPairing b (-A ^ 2)) =
      @ExactPairing.evaluation _ _ _ _ _ (finTwoPairingNeg b A) ≫
        @ExactPairing.coevaluation _ _ _ _ _ (finTwoPairingNeg b A) := by
  refine matrixPairing_evaluation_comp_coevaluation_eq b (c := -(A : R)) _ _ ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two]

end FinTwo

end Module.Basis
