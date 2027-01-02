/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.CartanProduct
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Dual.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MixedCartan
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Multiplication.Gram
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.Kronecker.LeftInverse

/-!
# The mixed Cartan embedding and the Cartan product of mixed weights

Let `μ` and `μ''` be Young diagrams, let `μ'` be the diagram complementary to `μ''` in `N` rows
(the same number of columns, of heights `N - μ''.colLen j` in reversed order), and let `ν` be the
diagram whose rows are those of `μ` and `μ'` added up. Then `ν` is the mixed weight with
positive part `μ` and negative part `μ''`: its Weyl module, twisted by `det ^ (-D)` with
`D = μ''.rowLen 0`, is the Cartan component of the tensor product of the Weyl module of `μ` and
the dual of that of `μ''`.

The *mixed Cartan matrix* `mixedCartanMatrix hrow hcol h` is the integer matrix
`(1 ⊗ₖ J) * C`, where `C = mulMatrix ℤ N h` is the multiplication matrix splitting `ν` into `μ`
and `μ'`, and `J = dualIsometryMatrix hrow hcol` identifies `μ'` with the dual of `μ''`.

For a splitting `ε : Fin N₁ ⊕ Fin N₂ ≃ Fin N` of the letters, with inclusion matrices
`ι₁ = 1.submatrix ε.symm Sum.inl` and `ι₂ = 1.submatrix ε.symm Sum.inr`, the Cartan product
`cartanProduct L ι₁ ι₂ y η` of a vector `y` of `μ` in `N₁` letters and a vector `η` of `μ''` in
`N₂` letters is sent by the mixed Cartan matrix to the tensor of their images.

## Main definitions

* `TauCeti.DualWeylModule.mixedCartanMatrix`: the integer matrix `(1 ⊗ₖ J) * C`, with defining
  equation `TauCeti.DualWeylModule.mixedCartanMatrix_def`.
* `TauCeti.DualWeylModule.prodMixedCartanMatrix`: the version for a finite family of places, the
  Kronecker product of the mixed Cartan matrices of the places.
* `TauCeti.DualWeylModule.prodCartanProduct`: the multi-place Cartan product applying a left
  inverse to the pure coordinate tensor of two multi-place Schur images.

## Main results

* `TauCeti.DualWeylModule.exists_mul_mixedCartanMatrix_eq_one`: it has an integer left inverse.
* `TauCeti.DualWeylModule.exists_mul_prodMixedCartanMatrix_eq_one`: so has the version for a family.
* `transpose_mixedCartanMatrix_mul_gramMatrix_kronecker_gramMatrix_mul_mixedCartanMatrix`: it is
  an isometry for the Gram matrices, `Mᵀ * (G_μ ⊗ₖ G_μ'') * M = G_ν`.
* `TauCeti.DualWeylModule.mixedCartanMatrix_mulVec_evalVector` and
  `TauCeti.DualWeylModule.mixedCartanMatrix_mulVec_evalVector_one`: it sends the evaluation vector
  of an invertible `y` to the tensor of the evaluation vectors of `y` and of
  `y⁻¹ᵀ * Fin.revPerm.toPEquiv.toMatrix` (up to `y.det ^ D`); at `y = 1`, to the tensor of the
  evaluation vectors of `1` and of the reversal.
* `TauCeti.DualWeylModule.mixedCartanMatrix_mul_schurRep`: it intertwines
  `schurRep ν (-D) g` with `schurMatrix μ g ⊗ₖ schurMatrix μ'' g⁻¹ᵀ`.
* `TauCeti.DualWeylModule.mixedCartanMatrix_mul_mul_schurMatrix_kronecker_schurMatrix`: for an
  integer left inverse `L₀`, `M * L₀` fixes `schurMatrix μ ι₁ ⊗ₖ schurMatrix μ'' ι₂`.
* `TauCeti.DualWeylModule.mixedCartanMatrix_mulVec_cartanProduct`: over every commutative ring, it
  sends the Cartan product `cartanProduct L ι₁ ι₂ y η` to the tensor of `schurMatrix μ ι₁ *ᵥ y`
  and `schurMatrix μ'' ι₂ *ᵥ η`.
* `TauCeti.DualWeylModule.exists_mixedCartanMatrix_mulVec_eq`: hence the tensor of
  `schurMatrix μ ι₁ *ᵥ y` and `schurMatrix μ'' ι₂ *ᵥ η` lies in its range.
* `TauCeti.DualWeylModule.schurRep_mulVec_cartanProduct_mixedCartan`: `schurRep ν (-D) g` moves
  the Cartan product to `cartanProduct L (g * ι₁) (g⁻¹ᵀ * ι₂) y η`.
* `TauCeti.DualWeylModule.star_dotProduct_gramMatrix_mulVec_cartanProduct_mixedCartan`: the
  squared Gram norm of the Cartan product is the product of those of `y` and `η`.
* `TauCeti.DualWeylModule.prodMixedCartanMatrix_mul_prodSchurRep`,
  `TauCeti.DualWeylModule.prodMixedCartanMatrix_mulVec_prodCartanProduct`, and
  `TauCeti.DualWeylModule.prodSchurRep_mulVec_prodCartanProduct`: multi-place intertwining,
  image, and equivariance for `prodMixedCartanMatrix` and `prodCartanProduct`.

## Attribution

Adapted from `New.mixedWeight`, `New.GL.MixedCartanEmbedding`, `New.nonempty_mixedCartanEmbedding`,
`New.Rows.exists_mixedCartan_mulVec_eq_tensor_weylEval`,
`New.Rows.mixedCartan_mulVec_cartanProduct`, `New.Rows.weylRep_mulVec_cartanProduct`, and
`New.Rows.weylNormSq_cartanProduct` in `src/Lib/GLn/Dual.lean` of
leanprover-community/riemann-hypothesis (https://github.com/leanprover-community/riemann-hypothesis,
Apache 2.0), revision `bc0e48a9c6`, which descends from grh-lean
(https://github.com/lsernau/grh-lean). Here the statements are for one general linear group, the
mixed weight is given by the diagrams `μ'` and `ν` with the defining hypotheses, the Cartan product
is that of `TauCeti.DualWeylModule.cartanProduct` for an arbitrary left inverse, and the image of
the Cartan product is computed over every commutative ring, through an integer matrix identity.
-/

public section

open Matrix
open scoped Kronecker

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {N : ℕ} {μ μ' μ'' ν : YoungDiagram}

section MixedCartan

variable [DecidableEq (BoundedSSYT N μ)] (hrow : μ'.rowLen 0 = μ''.rowLen 0)
  (hcol : ∀ j : Fin (μ''.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ''.colLen j = N)
  (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)

/-- The *mixed Cartan matrix* `(1 ⊗ₖ J) * C`: the multiplication matrix `C = mulMatrix ℤ N h`
splitting `ν` into `μ` and `μ'`, followed on the second factor by the duality matrix
`J = dualIsometryMatrix hrow hcol` from `μ'` to the complementary diagram `μ''`. -/
noncomputable def mixedCartanMatrix :
    Matrix (BoundedSSYT N μ × BoundedSSYT N μ'') (BoundedSSYT N ν) ℤ :=
  ((1 : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℤ) ⊗ₖ dualIsometryMatrix hrow hcol) *
    mulMatrix ℤ N h

/-- Defining equation of `mixedCartanMatrix`. -/
theorem mixedCartanMatrix_def :
    mixedCartanMatrix hrow hcol h =
      ((1 : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℤ) ⊗ₖ dualIsometryMatrix hrow hcol) *
        mulMatrix ℤ N h :=
  (rfl)

/-- Base change of the mixed Cartan matrix to any commutative ring `R`. -/
theorem mixedCartanMatrix_map :
    (mixedCartanMatrix hrow hcol h).map (Int.castRingHom R) =
      ((1 : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R) ⊗ₖ
        (dualIsometryMatrix hrow hcol).map (Int.castRingHom R)) * mulMatrix R N h := by
  rw [mixedCartanMatrix, one_kronecker_mul_mulMatrix_map]

/-- The mixed Cartan matrix has a left inverse with integer entries. -/
theorem exists_mul_mixedCartanMatrix_eq_one [DecidableEq (BoundedSSYT N ν)] :
    ∃ L : Matrix (BoundedSSYT N ν) (BoundedSSYT N μ × BoundedSSYT N μ'') ℤ,
      L * mixedCartanMatrix hrow hcol h = 1 := by
  classical
  obtain ⟨K, -, hKJ⟩ := exists_dualIsometryMatrix_mul_eq_one hrow hcol
  exact exists_mul_one_kronecker_mul_mulMatrix_eq_one hKJ

/-- The mixed Cartan matrix is an isometry for the Gram matrices:
`Mᵀ * ((G_μ ⊗ₖ G_μ'') * M) = G_ν`. -/
theorem transpose_mixedCartanMatrix_mul_gramMatrix_kronecker_gramMatrix_mul_mixedCartanMatrix :
    (mixedCartanMatrix hrow hcol h)ᵀ *
        ((gramMatrix ℤ N μ ⊗ₖ gramMatrix ℤ N μ'') * mixedCartanMatrix hrow hcol h) =
      gramMatrix ℤ N ν := by
  have hJ : ((1 : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℤ) ⊗ₖ dualIsometryMatrix hrow hcol)ᵀ *
      (gramMatrix ℤ N μ ⊗ₖ gramMatrix ℤ N μ'') *
        ((1 : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℤ) ⊗ₖ dualIsometryMatrix hrow hcol) =
      gramMatrix ℤ N μ ⊗ₖ gramMatrix ℤ N μ' := by
    rw [← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, dualIsometryMatrix_transpose_mul_gramMatrix_mul]
  rw [mixedCartanMatrix, transpose_mul]
  calc _ = (mulMatrix ℤ N h)ᵀ *
        (((1 : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℤ) ⊗ₖ dualIsometryMatrix hrow hcol)ᵀ *
          (gramMatrix ℤ N μ ⊗ₖ gramMatrix ℤ N μ'') *
            ((1 : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℤ) ⊗ₖ dualIsometryMatrix hrow hcol) *
              mulMatrix ℤ N h) := by
        simp only [Matrix.mul_assoc]
    _ = gramMatrix ℤ N ν := by
        rw [hJ, transpose_mulMatrix_mul_gramMatrix_kronecker_gramMatrix_mul_mulMatrix]

/-- The mixed Cartan matrix on the evaluation vector of an invertible `N × N` matrix `y`: the
first factor is the evaluation vector of `y` for `μ`, the second is `y.det ^ D` times the
evaluation vector of `y⁻¹ᵀ * Fin.revPerm.toPEquiv.toMatrix` for `μ''`, with `D = μ''.rowLen 0`. -/
theorem mixedCartanMatrix_mulVec_evalVector (hν : ν.colLen 0 ≤ N)
    {y : Matrix (Fin N) (Fin N) R} (hy : IsUnit y.det) :
    (mixedCartanMatrix hrow hcol h).map (Int.castRingHom R) *ᵥ evalVector ν hν y =
      fun p ↦ evalVector μ ((YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0).trans hν) y p.1 *
        (y.det ^ μ''.rowLen 0 * evalVector μ'' (colLen_zero_le_of_compl hrow hcol)
          (y⁻¹ᵀ * Fin.revPerm.toPEquiv.toMatrix) p.2) := by
  rw [mixedCartanMatrix_map, one_kronecker_mul_mulMatrix_mulVec_evalVector,
    dualIsometryMatrix_mulVec_evalVector hrow hcol hy]
  simp only [Pi.smul_apply, smul_eq_mul]

/-- At `y = 1`, the mixed Cartan matrix sends the evaluation vector of the identity for `ν` to the
tensor of the evaluation vectors of the identity for `μ` and of the reversal permutation matrix
for `μ''`. -/
theorem mixedCartanMatrix_mulVec_evalVector_one (hν : ν.colLen 0 ≤ N) :
    (mixedCartanMatrix hrow hcol h).map (Int.castRingHom R) *ᵥ evalVector ν hν 1 =
      fun p ↦ evalVector μ ((YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0).trans hν) 1 p.1 *
        evalVector μ'' (colLen_zero_le_of_compl hrow hcol)
          (Fin.revPerm.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) R) p.2 := by
  rw [mixedCartanMatrix_mulVec_evalVector hrow hcol h hν (by simp)]
  simp

/-- The mixed Cartan matrix intertwines the representation `schurRep ν (-D) g` of weight `ν`
twisted by `det ^ (-D)`, `D = μ''.rowLen 0`, with `schurMatrix μ g ⊗ₖ schurMatrix μ'' g⁻¹ᵀ`. -/
theorem mixedCartanMatrix_mul_schurRep [DecidableEq (BoundedSSYT N ν)] (g : GL (Fin N) R) :
    (mixedCartanMatrix hrow hcol h).map (Int.castRingHom R) *
        (schurRep ν (-(μ''.rowLen 0 : ℤ)) g : Matrix _ _ R) =
      (schurMatrix μ (g : Matrix (Fin N) (Fin N) R) ⊗ₖ schurMatrix μ'' (g⁻¹.valᵀ)) *
        (mixedCartanMatrix hrow hcol h).map (Int.castRingHom R) := by
  classical
  have hJ := schurMatrix_mul_dualIsometryMatrix hrow hcol g
  rw [coe_schurRep_apply, Matrix.mul_smul] at hJ
  rw [coe_schurRep_apply, Matrix.mul_smul, mixedCartanMatrix_map,
    schurMatrix_kronecker_schurMatrix_mul_one_kronecker_mul_mulMatrix _ _ hJ]

/-! ### The Cartan product -/

variable {N₁ N₂ : ℕ} (ε : Fin N₁ ⊕ Fin N₂ ≃ Fin N)

/-- Let `ε : Fin N₁ ⊕ Fin N₂ ≃ Fin N` split the letters, with inclusion matrices
`ι₁ = 1.submatrix ε.symm Sum.inl` and `ι₂ = 1.submatrix ε.symm Sum.inr`. For invertible `A` and
`C` of sizes `N₁` and `N₂`, the tensor of `schurMatrix μ ι₁ *ᵥ evalVector μ hμ A` and
`schurMatrix μ'' ι₂ *ᵥ evalVector μ'' hμ'' C` is the image under the mixed Cartan matrix of
`det Y ^ (-D)` times the evaluation vector of the block matrix `Y` with blocks `A` and `C⁻¹ᵀ`. -/
private theorem exists_mixedCartanMatrix_mulVec_eq_evalVector (hμ : μ.colLen 0 ≤ N₁)
    (hμ'' : μ''.colLen 0 ≤ N₂)
    {A : Matrix (Fin N₁) (Fin N₁) R} {C : Matrix (Fin N₂) (Fin N₂) R} (hA : IsUnit A.det)
    (hC : IsUnit C.det) :
    ∃ v : BoundedSSYT N ν → R, (mixedCartanMatrix hrow hcol h).map (Int.castRingHom R) *ᵥ v =
      fun p ↦ (schurMatrix μ ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix
          ε.symm Sum.inl) *ᵥ evalVector μ hμ A) p.1 *
        (schurMatrix μ'' ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix
          ε.symm Sum.inr) *ᵥ evalVector μ'' hμ'' C) p.2 := by
  have hN : N₁ + N₂ = N := by simpa using Fintype.card_congr ε
  have hN₁ : N₁ ≤ N := by omega
  have hN₂ : N₂ ≤ N := by omega
  -- `Y` has the blocks `A` and `C⁻¹ᵀ`, with rows along `ε` and the columns of `C⁻¹ᵀ` reversed after
  -- those of `A`; `Z = Y⁻¹ᵀ` has the blocks `A⁻¹ᵀ` and `C`.
  let φ : Fin N₁ ⊕ Fin N₂ ≃ Fin N :=
    (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans (finSumFinEquiv.trans (finCongr hN))
  have hφ₁ (j : Fin N₁) : φ.symm (Fin.castLE hN₁ j) = Sum.inl j :=
    φ.symm_apply_eq.mpr (Fin.ext (by simp [φ]))
  have hφ₂ (j : Fin N₂) : φ.symm (Fin.castLE hN₂ j).rev = Sum.inr j :=
    φ.symm_apply_eq.mpr (Fin.ext (by simp [φ, Fin.val_rev]; omega))
  let Y := (fromBlocks A 0 0 C⁻¹ᵀ).submatrix ε.symm φ.symm
  let Z := (fromBlocks A⁻¹ᵀ 0 0 C).submatrix ε.symm φ.symm
  have hC' : Cᵀ * C⁻¹ᵀ = 1 := by rw [← transpose_mul, Matrix.nonsing_inv_mul _ hC, transpose_one]
  have hZY : Zᵀ * Y = 1 := by
    simp only [Z, Y, transpose_submatrix, fromBlocks_transpose, transpose_zero,
      transpose_transpose, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.nonsing_inv_mul _ hA, hC', fromBlocks_one,
      submatrix_one_equiv]
  have hY : IsUnit Y.det := isUnit_det_of_left_inverse hZY
  -- The first `N₁` columns of `Y` are `ι₁ * A`; the first `N₂` columns of `Z` times the reversal
  -- are `ι₂ * C`.
  have hY₁ : Y.submatrix id (Fin.castLE hN₁) =
      (1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix ε.symm Sum.inl * A := by
    ext i j
    rcases hi : ε.symm i with a | b <;> simp [Y, hi, hφ₁, Matrix.mul_apply, Matrix.one_apply]
  have hY₂ : (Y⁻¹ᵀ * Fin.revPerm.toPEquiv.toMatrix).submatrix id (Fin.castLE hN₂) =
      (1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix ε.symm Sum.inr * C := by
    rw [inv_eq_left_inv hZY, transpose_transpose, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    rcases hi : ε.symm i with a | b <;> simp [Z, hi, hφ₂, Matrix.mul_apply, Matrix.one_apply]
  have hν : ν.colLen 0 ≤ N := YoungDiagram.rowLen_eq_zero_iff.mp (by
    rw [h, YoungDiagram.rowLen_eq_zero_iff.mpr (hμ.trans hN₁),
      YoungDiagram.rowLen_eq_zero_iff.mpr
        (colLen_zero_le_of_compl hrow.symm (compl_colLen_symm hrow hcol))])
  -- The vector is `det Y ^ (-D)` times the evaluation vector of `Y`.
  have hdet : ((hY.unit⁻¹ : Rˣ) : R) ^ μ''.rowLen 0 * Y.det ^ μ''.rowLen 0 = 1 := by
    rw [← mul_pow, IsUnit.val_inv_mul, one_pow]
  refine ⟨((hY.unit⁻¹ : Rˣ) : R) ^ μ''.rowLen 0 • evalVector ν hν Y, ?_⟩
  rw [Matrix.mulVec_smul, mixedCartanMatrix_mulVec_evalVector hrow hcol h hν hY,
    schurMatrix_mulVec_evalVector, schurMatrix_mulVec_evalVector, ← hY₁, ← hY₂,
    evalVector_submatrix_castLE, evalVector_submatrix_castLE]
  ext p
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination (evalVector μ (hμ.trans hN₁) Y p.1 *
    evalVector μ'' (hμ''.trans hN₂) (Y⁻¹ᵀ * Fin.revPerm.toPEquiv.toMatrix) p.2) * hdet

/-- Over `ℚ`, the tensor of `schurMatrix μ ι₁ *ᵥ y` and `schurMatrix μ'' ι₂ *ᵥ η` lies in the
range of the mixed Cartan matrix, for all `y` and `η`. -/
private theorem exists_mixedCartanMatrix_mulVec_eq_rat (hμ : μ.colLen 0 ≤ N₁)
    (hμ'' : μ''.colLen 0 ≤ N₂) (y : BoundedSSYT N₁ μ → ℚ) (η : BoundedSSYT N₂ μ'' → ℚ) :
    ∃ v : BoundedSSYT N ν → ℚ, (mixedCartanMatrix hrow hcol h).map (Int.castRingHom ℚ) *ᵥ v =
      fun p ↦ (schurMatrix μ ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℚ).submatrix
          ε.symm Sum.inl) *ᵥ y) p.1 *
        (schurMatrix μ'' ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℚ).submatrix
          ε.symm Sum.inr) *ᵥ η) p.2 := by
  set ι₁ := (1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℚ).submatrix ε.symm Sum.inl
  set ι₂ := (1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℚ).submatrix ε.symm Sum.inr
  -- The tensor of the two Schur images, as a bilinear map, lands in the range `W` of `M`: it
  -- suffices to check this on evaluation vectors of invertible matrices, which span.
  let W := LinearMap.range ((mixedCartanMatrix hrow hcol h).map (Int.castRingHom ℚ)).mulVecLin
  let B : (BoundedSSYT N₁ μ → ℚ) →ₗ[ℚ] (BoundedSSYT N₂ μ'' → ℚ) →ₗ[ℚ]
      (BoundedSSYT N μ × BoundedSSYT N μ'' → ℚ) :=
    LinearMap.mk₂ ℚ (fun y η p ↦ (schurMatrix μ ι₁ *ᵥ y) p.1 * (schurMatrix μ'' ι₂ *ᵥ η) p.2)
      (fun _ _ _ ↦ by ext; simp [Matrix.mulVec_add, add_mul])
      (fun _ _ _ ↦ by ext; simp [Matrix.mulVec_smul, mul_assoc])
      (fun _ _ _ ↦ by ext; simp [Matrix.mulVec_add, mul_add])
      (fun _ _ _ ↦ by ext; simp [Matrix.mulVec_smul, mul_left_comm])
  have hB : B.compr₂ W.mkQ = 0 :=
    LinearMap.ext_on_range (span_range_evalVector_isUnit_det_eq_top μ hμ) fun A ↦
      LinearMap.ext_on_range (span_range_evalVector_isUnit_det_eq_top μ'' hμ'') fun C ↦ by
        obtain ⟨v, hv⟩ := exists_mixedCartanMatrix_mulVec_eq_evalVector hrow hcol h ε hμ hμ''
          A.property C.property
        simpa [B, W, Submodule.Quotient.mk_eq_zero] using ⟨v, hv⟩
  simpa [B, W, Submodule.Quotient.mk_eq_zero] using LinearMap.congr_fun₂ hB y η

/-- Let `ε : Fin N₁ ⊕ Fin N₂ ≃ Fin N` split the letters, with integer inclusion matrices
`ι₁ = 1.submatrix ε.symm Sum.inl` and `ι₂ = 1.submatrix ε.symm Sum.inr`, and let `L₀` be an
integer left inverse of the mixed Cartan matrix `M`. Then `M * L₀` fixes the columns of
`schurMatrix μ ι₁ ⊗ₖ schurMatrix μ'' ι₂`, which therefore lie in the range of `M`. -/
theorem mixedCartanMatrix_mul_mul_schurMatrix_kronecker_schurMatrix [DecidableEq (BoundedSSYT N ν)]
    {L₀ : Matrix (BoundedSSYT N ν) (BoundedSSYT N μ × BoundedSSYT N μ'') ℤ}
    (hL₀ : L₀ * mixedCartanMatrix hrow hcol h = 1) :
    mixedCartanMatrix hrow hcol h * L₀ *
        (schurMatrix μ ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℤ).submatrix
          ε.symm Sum.inl) ⊗ₖ
          schurMatrix μ'' ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℤ).submatrix
            ε.symm Sum.inr)) =
      schurMatrix μ ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℤ).submatrix
          ε.symm Sum.inl) ⊗ₖ
        schurMatrix μ'' ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℤ).submatrix
          ε.symm Sum.inr) := by
  classical
  -- If `μ` or `μ''` has too many rows, there are no columns.
  by_cases hμ : μ.colLen 0 ≤ N₁
  swap
  · have := BoundedSSYT.isEmpty_of_lt_colLen (not_le.mp hμ)
    ext _ q
    exact isEmptyElim q.1
  by_cases hμ'' : μ''.colLen 0 ≤ N₂
  swap
  · have := BoundedSSYT.isEmpty_of_lt_colLen (not_le.mp hμ'')
    ext _ q
    exact isEmptyElim q.2
  -- It suffices to check the identity over `ℚ`.
  refine Matrix.map_injective (f := Int.castRingHom ℚ) (RingHom.injective_int _) ?_
  simp only [Matrix.map_mul, map_kronecker, ← schurMatrix_map, ← submatrix_map, Matrix.map_one,
    map_zero, map_one]
  set M := (mixedCartanMatrix hrow hcol h).map (Int.castRingHom ℚ)
  set L := L₀.map (Int.castRingHom ℚ)
  set ι₁ := (1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℚ).submatrix ε.symm Sum.inl
  set ι₂ := (1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℚ).submatrix ε.symm Sum.inr
  have hL : L * M = 1 := by
    rw [← Matrix.map_mul, hL₀, Matrix.map_one _ (map_zero _) (map_one _)]
  -- On the range of `M`, `M * L` is the identity; compare the two sides on basis vectors.
  refine Matrix.ext_of_mulVec_single fun q ↦ ?_
  have hq : (Pi.single q 1 : BoundedSSYT N₁ μ × BoundedSSYT N₂ μ'' → ℚ) =
      fun p ↦ (Pi.single q.1 1 : BoundedSSYT N₁ μ → ℚ) p.1 *
        (Pi.single q.2 1 : BoundedSSYT N₂ μ'' → ℚ) p.2 := by
    ext p
    simp only [Pi.single_apply, Prod.ext_iff, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> simp_all
  obtain ⟨v, hv⟩ := exists_mixedCartanMatrix_mulVec_eq_rat hrow hcol h ε hμ hμ''
    (Pi.single q.1 1) (Pi.single q.2 1)
  have hv' : M *ᵥ v = (schurMatrix μ ι₁ ⊗ₖ schurMatrix μ'' ι₂) *ᵥ Pi.single q 1 := by
    rw [hq, kronecker_mulVec_mul]
    exact hv
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hv', Matrix.mulVec_mulVec v L, hL,
    Matrix.one_mulVec]

/-- Let `ε : Fin N₁ ⊕ Fin N₂ ≃ Fin N` split the letters, with inclusion matrices
`ι₁ = 1.submatrix ε.symm Sum.inl` and `ι₂ = 1.submatrix ε.symm Sum.inr`, and let `L` be a left
inverse of the mixed Cartan matrix `M` over a commutative ring `R`. Then `M` sends the Cartan
product `cartanProduct L ι₁ ι₂ y η` to the tensor of `schurMatrix μ ι₁ *ᵥ y` and
`schurMatrix μ'' ι₂ *ᵥ η`. -/
theorem mixedCartanMatrix_mulVec_cartanProduct [DecidableEq (BoundedSSYT N ν)]
    {L : Matrix (BoundedSSYT N ν) (BoundedSSYT N μ × BoundedSSYT N μ'') R}
    (hL : L * (mixedCartanMatrix hrow hcol h).map (Int.castRingHom R) = 1)
    (y : BoundedSSYT N₁ μ → R) (η : BoundedSSYT N₂ μ'' → R) :
    (mixedCartanMatrix hrow hcol h).map (Int.castRingHom R) *ᵥ
        cartanProduct L ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix
          ε.symm Sum.inl) ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix
          ε.symm Sum.inr) y η =
      fun p ↦ (schurMatrix μ ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix
          ε.symm Sum.inl) *ᵥ y) p.1 *
        (schurMatrix μ'' ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix
          ε.symm Sum.inr) *ᵥ η) p.2 := by
  classical
  obtain ⟨L₀, hL₀⟩ := exists_mul_mixedCartanMatrix_eq_one hrow hcol h
  have hX := congrArg (Matrix.map · (Int.castRingHom R))
    (mixedCartanMatrix_mul_mul_schurMatrix_kronecker_schurMatrix hrow hcol h ε hL₀)
  simp only [Matrix.map_mul, map_kronecker, ← schurMatrix_map, ← submatrix_map, Matrix.map_one,
    map_zero, map_one] at hX
  rw [cartanProduct_def, ← kronecker_mulVec_mul, ← hX]
  simp only [← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_mulVec _ L, hL, Matrix.one_mulVec]

/-- With `ε`, `ι₁`, `ι₂` as in `mixedCartanMatrix_mulVec_cartanProduct`, the tensor of
`schurMatrix μ ι₁ *ᵥ y` and `schurMatrix μ'' ι₂ *ᵥ η` lies in the range of the mixed Cartan
matrix, for all `y` and `η` over a commutative ring `R`. -/
theorem exists_mixedCartanMatrix_mulVec_eq (y : BoundedSSYT N₁ μ → R)
    (η : BoundedSSYT N₂ μ'' → R) :
    ∃ v : BoundedSSYT N ν → R, (mixedCartanMatrix hrow hcol h).map (Int.castRingHom R) *ᵥ v =
      fun p ↦ (schurMatrix μ ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix
          ε.symm Sum.inl) *ᵥ y) p.1 *
        (schurMatrix μ'' ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix
          ε.symm Sum.inr) *ᵥ η) p.2 := by
  classical
  obtain ⟨L₀, hL₀⟩ := exists_mul_mixedCartanMatrix_eq_one hrow hcol h
  have hL : L₀.map (Int.castRingHom R) * (mixedCartanMatrix hrow hcol h).map (Int.castRingHom R) =
      1 := by
    rw [← Matrix.map_mul, hL₀, Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨_, mixedCartanMatrix_mulVec_cartanProduct hrow hcol h ε hL y η⟩

/-- With `ε`, `ι₁`, `ι₂`, `L` as in `mixedCartanMatrix_mulVec_cartanProduct`, the representation
`schurRep ν (-D) g`, `D = μ''.rowLen 0`, moves the Cartan product at `1` to the Cartan product at
`g`:
`schurRep ν (-D) g *ᵥ cartanProduct L ι₁ ι₂ y η = cartanProduct L (g * ι₁) (g⁻¹ᵀ * ι₂) y η`. -/
theorem schurRep_mulVec_cartanProduct_mixedCartan [DecidableEq (BoundedSSYT N ν)]
    {L : Matrix (BoundedSSYT N ν) (BoundedSSYT N μ × BoundedSSYT N μ'') R}
    (hL : L * (mixedCartanMatrix hrow hcol h).map (Int.castRingHom R) = 1)
    (g : GL (Fin N) R) (y : BoundedSSYT N₁ μ → R) (η : BoundedSSYT N₂ μ'' → R) :
    (schurRep ν (-(μ''.rowLen 0 : ℤ)) g : Matrix _ _ R) *ᵥ
        cartanProduct L ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix
          ε.symm Sum.inl) ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix
          ε.symm Sum.inr) y η =
      cartanProduct L ((g : Matrix (Fin N) (Fin N) R) *
          (1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix ε.symm Sum.inl)
        (g⁻¹.valᵀ * (1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix
          ε.symm Sum.inr) y η := by
  have hM := mixedCartanMatrix_mul_schurRep hrow hcol h g
  rw [coe_schurRep_apply, Matrix.mul_smul] at hM
  rw [coe_schurRep_apply, Matrix.smul_mulVec]
  exact smul_schurMatrix_mulVec_cartanProduct hL hM.symm
    (mixedCartanMatrix_mulVec_cartanProduct hrow hcol h ε hL y η)

/-- Over a commutative star ring `R`, with `ε`, `ι₁`, `ι₂`, `L` as in
`mixedCartanMatrix_mulVec_cartanProduct`, the Cartan product `cartanProduct L ι₁ ι₂ y η` has
squared Gram norm `star w ⬝ᵥ G_ν *ᵥ w` the product of those of `y` and `η`. -/
theorem star_dotProduct_gramMatrix_mulVec_cartanProduct_mixedCartan [StarRing R]
    [DecidableEq (BoundedSSYT N ν)]
    {L : Matrix (BoundedSSYT N ν) (BoundedSSYT N μ × BoundedSSYT N μ'') R}
    (hL : L * (mixedCartanMatrix hrow hcol h).map (Int.castRingHom R) = 1)
    (y : BoundedSSYT N₁ μ → R) (η : BoundedSSYT N₂ μ'' → R) :
    star (cartanProduct L ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix
          ε.symm Sum.inl) ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix
          ε.symm Sum.inr) y η) ⬝ᵥ gramMatrix R N ν *ᵥ
        cartanProduct L ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix
          ε.symm Sum.inl) ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix
          ε.symm Sum.inr) y η =
      (star y ⬝ᵥ gramMatrix R N₁ μ *ᵥ y) * (star η ⬝ᵥ gramMatrix R N₂ μ'' *ᵥ η) := by
  have hstar : ((mixedCartanMatrix hrow hcol h).map (Int.castRingHom R))ᴴ =
      ((mixedCartanMatrix hrow hcol h)ᵀ).map (Int.castRingHom R) := by
    ext
    simp
  have hgram := congrArg (Matrix.map · (Int.castRingHom R))
    (transpose_mixedCartanMatrix_mul_gramMatrix_kronecker_gramMatrix_mul_mixedCartanMatrix
      hrow hcol h)
  simp only [Matrix.map_mul, Matrix.map_kronecker, gramMatrix_map] at hgram
  have hι {n : ℕ} (e : Fin n → Fin N₁ ⊕ Fin N₂) (he : Function.Injective e) :
      ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix ε.symm e)ᴴ *
        (1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) R).submatrix ε.symm e = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.one_mul,
      submatrix_one e he]
  refine star_dotProduct_gramMatrix_mulVec_cartanProduct ?_
    (mixedCartanMatrix_mulVec_cartanProduct hrow hcol h ε hL y η)
    (hι _ Sum.inl_injective) (hι _ Sum.inr_injective)
  rw [hstar, Matrix.mul_assoc, hgram]

end MixedCartan

section Prod

/-! ### Several places -/

variable {Φ : Type*} [Fintype Φ] {N : Φ → ℕ} {μ μ' μ'' ν : Φ → YoungDiagram}
  [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
  (hrow : ∀ τ, (μ' τ).rowLen 0 = (μ'' τ).rowLen 0)
  (hcol : ∀ τ, ∀ j : Fin ((μ'' τ).rowLen 0),
    (μ' τ).colLen (j.rev.cast (hrow τ).symm) + (μ'' τ).colLen j = N τ)
  (h : ∀ τ i, (ν τ).rowLen i = (μ τ).rowLen i + (μ' τ).rowLen i)

/-- The mixed Cartan matrix for a finite family `Φ` of places: the Kronecker product
`Matrix.kroneckerPi` over the places `τ` of the matrices `mixedCartanMatrix` for the splitting of
`ν τ` into `μ τ` and `μ' τ`. Here `μ' τ` is complementary to `μ'' τ` in `N τ` rows, and tableaux of
shape `μ'' τ` index the second tensor factor. The rows are reindexed from families of pairs of
tableaux to pairs of families (`Equiv.arrowProdEquivProdArrow`). -/
noncomputable def prodMixedCartanMatrix :
    Matrix ((∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ'' τ)))
      (∀ τ, BoundedSSYT (N τ) (ν τ)) ℤ :=
  (kroneckerPi fun τ ↦ mixedCartanMatrix (hrow τ) (hcol τ) (h τ)).submatrix
    (Equiv.arrowProdEquivProdArrow _ _ _).symm id

/-- The entry of `prodMixedCartanMatrix` at a pair `p` of families of tableaux and a family `U` is
the product over the places of the entries of the mixed Cartan matrices. -/
@[simp]
theorem prodMixedCartanMatrix_apply
    (p : (∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ'' τ)))
    (U : ∀ τ, BoundedSSYT (N τ) (ν τ)) :
    prodMixedCartanMatrix hrow hcol h p U =
      ∏ τ, mixedCartanMatrix (hrow τ) (hcol τ) (h τ) (p.1 τ, p.2 τ) (U τ) := by
  simp only [prodMixedCartanMatrix, submatrix_apply, kroneckerPi_apply, id,
    Equiv.arrowProdEquivProdArrow_symm_apply]

/-- The mixed Cartan matrix for a finite family of places has a left inverse with integer
entries. -/
theorem exists_mul_prodMixedCartanMatrix_eq_one [DecidableEq Φ]
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (ν τ))] :
    ∃ L : Matrix (∀ τ, BoundedSSYT (N τ) (ν τ))
      ((∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ'' τ))) ℤ,
      L * prodMixedCartanMatrix hrow hcol h = 1 := by
  rw [prodMixedCartanMatrix]
  exact exists_mul_kroneckerPi_submatrix_eq_one (Equiv.arrowProdEquivProdArrow Φ _ _).symm
    fun τ ↦ exists_mul_mixedCartanMatrix_eq_one (hrow τ) (hcol τ) (h τ)

omit [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] in
/-- Multi-place Cartan product: applies `L` to the pure coordinate tensor of
`prodSchurMatrix μ g₁ *ᵥ y` and `prodSchurMatrix μ'' g₂ *ᵥ η`. -/
noncomputable def prodCartanProduct [DecidableEq Φ] {R : Type*} [CommRing R] {N₁ N₂ : Φ → ℕ}
    (L : Matrix (∀ τ, BoundedSSYT (N τ) (ν τ))
      ((∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ'' τ))) R)
    (g₁ : ∀ τ, Matrix (Fin (N τ)) (Fin (N₁ τ)) R)
    (g₂ : ∀ τ, Matrix (Fin (N τ)) (Fin (N₂ τ)) R)
    (y : (∀ τ, BoundedSSYT (N₁ τ) (μ τ)) → R)
    (η : (∀ τ, BoundedSSYT (N₂ τ) (μ'' τ)) → R) :
    (∀ τ, BoundedSSYT (N τ) (ν τ)) → R :=
  L *ᵥ fun p ↦ (prodSchurMatrix μ g₁ *ᵥ y) p.1 * (prodSchurMatrix μ'' g₂ *ᵥ η) p.2

omit [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] in
/-- Defining formula for `prodCartanProduct`. -/
theorem prodCartanProduct_def [DecidableEq Φ] {R : Type*} [CommRing R] {N₁ N₂ : Φ → ℕ}
    (L : Matrix (∀ τ, BoundedSSYT (N τ) (ν τ))
      ((∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ'' τ))) R)
    (g₁ : ∀ τ, Matrix (Fin (N τ)) (Fin (N₁ τ)) R)
    (g₂ : ∀ τ, Matrix (Fin (N τ)) (Fin (N₂ τ)) R)
    (y : (∀ τ, BoundedSSYT (N₁ τ) (μ τ)) → R)
    (η : (∀ τ, BoundedSSYT (N₂ τ) (μ'' τ)) → R) :
    prodCartanProduct L g₁ g₂ y η =
      L *ᵥ fun p ↦ (prodSchurMatrix μ g₁ *ᵥ y) p.1 * (prodSchurMatrix μ'' g₂ *ᵥ η) p.2 :=
  (rfl)

omit [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] in
/-- Base change of `prodCartanProduct` along any ring homomorphism `φ : R →+* S`. -/
theorem map_prodCartanProduct [DecidableEq Φ] {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {N₁ N₂ : Φ → ℕ}
    (L : Matrix (∀ τ, BoundedSSYT (N τ) (ν τ))
      ((∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ'' τ))) R)
    (g₁ : ∀ τ, Matrix (Fin (N τ)) (Fin (N₁ τ)) R)
    (g₂ : ∀ τ, Matrix (Fin (N τ)) (Fin (N₂ τ)) R)
    (y : (∀ τ, BoundedSSYT (N₁ τ) (μ τ)) → R)
    (η : (∀ τ, BoundedSSYT (N₂ τ) (μ'' τ)) → R) :
    φ ∘ prodCartanProduct L g₁ g₂ y η =
      prodCartanProduct (L.map φ) (fun τ ↦ (g₁ τ).map φ) (fun τ ↦ (g₂ τ).map φ)
        (φ ∘ y) (φ ∘ η) := by
  ext U
  simp only [Function.comp_apply, prodCartanProduct_def, Matrix.mulVec, dotProduct, map_sum,
    map_mul, Matrix.map_apply, prodSchurMatrix_apply, map_prod, schurMatrix_map]

/-- The multi-place mixed Cartan matrix intertwines `prodSchurRep ν (fun τ ↦ -(μ'' τ).rowLen 0) g`
with `prodSchurMatrix μ g ⊗ₖ prodSchurMatrix μ'' g⁻¹ᵀ`. -/
theorem prodMixedCartanMatrix_mul_prodSchurRep [DecidableEq Φ]
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (ν τ))] {R : Type*} [CommRing R]
    (g : ∀ τ, GL (Fin (N τ)) R) :
    (prodMixedCartanMatrix hrow hcol h).map (Int.castRingHom R) *
        (prodSchurRep ν (fun τ ↦ -((μ'' τ).rowLen 0 : ℤ)) g : Matrix _ _ R) =
      (prodSchurMatrix μ (fun τ ↦ (g τ : Matrix (Fin (N τ)) (Fin (N τ)) R)) ⊗ₖ
        prodSchurMatrix μ'' (fun τ ↦ (g τ)⁻¹.valᵀ)) *
        (prodMixedCartanMatrix hrow hcol h).map (Int.castRingHom R) := by
  classical
  let e := (Equiv.arrowProdEquivProdArrow Φ
    (fun τ ↦ BoundedSSYT (N τ) (μ τ)) (fun τ ↦ BoundedSSYT (N τ) (μ'' τ))).symm
  have hM : (prodMixedCartanMatrix hrow hcol h).map (Int.castRingHom R) =
      (kroneckerPi fun τ ↦ (mixedCartanMatrix (hrow τ) (hcol τ) (h τ)).map
        (Int.castRingHom R)).submatrix e id := by
    ext p U
    simp [prodMixedCartanMatrix, e, kroneckerPi_apply]
  have hK : (prodSchurMatrix μ (fun τ ↦ (g τ : Matrix (Fin (N τ)) (Fin (N τ)) R)) ⊗ₖ
        prodSchurMatrix μ'' (fun τ ↦ (g τ)⁻¹.valᵀ)) =
      (kroneckerPi fun τ ↦ schurMatrix (μ τ) (g τ : Matrix (Fin (N τ)) (Fin (N τ)) R) ⊗ₖ
        schurMatrix (μ'' τ) (g τ)⁻¹.valᵀ).submatrix e e := by
    ext p q
    simp [e, prodSchurMatrix_apply, kroneckerPi_apply, Finset.prod_mul_distrib]
  rw [hM, hK, coe_prodSchurRep_eq_kroneckerPi, submatrix_mul_equiv]
  have hmul : (kroneckerPi fun τ ↦
        (mixedCartanMatrix (hrow τ) (hcol τ) (h τ)).map (Int.castRingHom R)).submatrix e id *
      (kroneckerPi fun τ ↦ (schurRep (ν τ) (-((μ'' τ).rowLen 0 : ℤ)) (g τ)).val) =
      ((kroneckerPi fun τ ↦
        (mixedCartanMatrix (hrow τ) (hcol τ) (h τ)).map (Int.castRingHom R)) *
      (kroneckerPi fun τ ↦ (schurRep (ν τ) (-((μ'' τ).rowLen 0 : ℤ)) (g τ)).val)).submatrix e id :=
    rfl
  rw [hmul, ← kroneckerPi_mul, ← kroneckerPi_mul]
  refine congrArg (fun M ↦ M.submatrix e id) (congrArg (kroneckerPi (R := R)) (funext fun τ ↦ ?_))
  exact mixedCartanMatrix_mul_schurRep (hrow τ) (hcol τ) (h τ) (g τ)

/-- For a family of splittings `ε τ : Fin (N₁ τ) ⊕ Fin (N₂ τ) ≃ Fin (N τ)` and a left inverse `L`
of `prodMixedCartanMatrix` over a commutative ring `R`, `prodMixedCartanMatrix` sends
`prodCartanProduct L ι₁ ι₂ y η` to the pure tensor of `prodSchurMatrix μ ι₁ *ᵥ y` and
`prodSchurMatrix μ'' ι₂ *ᵥ η`. -/
theorem prodMixedCartanMatrix_mulVec_prodCartanProduct [DecidableEq Φ]
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (ν τ))] {R : Type*} [CommRing R] {N₁ N₂ : Φ → ℕ}
    (ε : ∀ τ, Fin (N₁ τ) ⊕ Fin (N₂ τ) ≃ Fin (N τ))
    {L : Matrix (∀ τ, BoundedSSYT (N τ) (ν τ))
      ((∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ'' τ))) R}
    (hL : L * (prodMixedCartanMatrix hrow hcol h).map (Int.castRingHom R) = 1)
    (y : (∀ τ, BoundedSSYT (N₁ τ) (μ τ)) → R)
    (η : (∀ τ, BoundedSSYT (N₂ τ) (μ'' τ)) → R) :
    (prodMixedCartanMatrix hrow hcol h).map (Int.castRingHom R) *ᵥ
        prodCartanProduct L
          (fun τ ↦ (1 : Matrix (Fin (N₁ τ) ⊕ Fin (N₂ τ)) (Fin (N₁ τ) ⊕ Fin (N₂ τ)) R).submatrix
            (ε τ).symm Sum.inl)
          (fun τ ↦ (1 : Matrix (Fin (N₁ τ) ⊕ Fin (N₂ τ)) (Fin (N₁ τ) ⊕ Fin (N₂ τ)) R).submatrix
            (ε τ).symm Sum.inr) y η =
      fun p ↦ (prodSchurMatrix μ (fun τ ↦
            (1 : Matrix (Fin (N₁ τ) ⊕ Fin (N₂ τ)) (Fin (N₁ τ) ⊕ Fin (N₂ τ)) R).submatrix
              (ε τ).symm Sum.inl) *ᵥ y) p.1 *
        (prodSchurMatrix μ'' (fun τ ↦
            (1 : Matrix (Fin (N₁ τ) ⊕ Fin (N₂ τ)) (Fin (N₁ τ) ⊕ Fin (N₂ τ)) R).submatrix
              (ε τ).symm Sum.inr) *ᵥ η) p.2 := by
  classical
  set ι₁ := fun τ ↦ (1 : Matrix (Fin (N₁ τ) ⊕ Fin (N₂ τ)) (Fin (N₁ τ) ⊕ Fin (N₂ τ)) R).submatrix
    (ε τ).symm Sum.inl
  set ι₂ := fun τ ↦ (1 : Matrix (Fin (N₁ τ) ⊕ Fin (N₂ τ)) (Fin (N₁ τ) ⊕ Fin (N₂ τ)) R).submatrix
    (ε τ).symm Sum.inr
  choose L₀ hL₀ using fun τ ↦ exists_mul_mixedCartanMatrix_eq_one (hrow τ) (hcol τ) (h τ)
  let e := (Equiv.arrowProdEquivProdArrow Φ
    (fun τ ↦ BoundedSSYT (N τ) (μ τ)) (fun τ ↦ BoundedSSYT (N τ) (μ'' τ))).symm
  let e' := (Equiv.arrowProdEquivProdArrow Φ
    (fun τ ↦ BoundedSSYT (N₁ τ) (μ τ)) (fun τ ↦ BoundedSSYT (N₂ τ) (μ'' τ))).symm
  let L_all : Matrix (∀ τ, BoundedSSYT (N τ) (ν τ))
      ((∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ'' τ))) R :=
    (kroneckerPi fun τ ↦ (L₀ τ).map (Int.castRingHom R)).submatrix id e
  have hM : (prodMixedCartanMatrix hrow hcol h).map (Int.castRingHom R) =
      (kroneckerPi fun τ ↦ (mixedCartanMatrix (hrow τ) (hcol τ) (h τ)).map
        (Int.castRingHom R)).submatrix e id := by
    ext p U; simp [prodMixedCartanMatrix, e, kroneckerPi_apply]
  have hK : prodSchurMatrix μ ι₁ ⊗ₖ prodSchurMatrix μ'' ι₂ =
      (kroneckerPi fun τ ↦ schurMatrix (μ τ) (ι₁ τ) ⊗ₖ schurMatrix (μ'' τ) (ι₂ τ)).submatrix
        e e' := by
    ext p q; simp [e, e', prodSchurMatrix_apply, kroneckerPi_apply, Finset.prod_mul_distrib]
  have hML : (prodMixedCartanMatrix hrow hcol h).map (Int.castRingHom R) * L_all *
      (prodSchurMatrix μ ι₁ ⊗ₖ prodSchurMatrix μ'' ι₂) =
      prodSchurMatrix μ ι₁ ⊗ₖ prodSchurMatrix μ'' ι₂ := by
    have hmul : (kroneckerPi fun τ ↦ (mixedCartanMatrix (hrow τ) (hcol τ) (h τ)).map
          (Int.castRingHom R)).submatrix e id * L_all =
        ((kroneckerPi fun τ ↦ (mixedCartanMatrix (hrow τ) (hcol τ) (h τ)).map
          (Int.castRingHom R)) *
        (kroneckerPi fun τ ↦ (L₀ τ).map (Int.castRingHom R))).submatrix e e := by
      ext p q; simp [L_all, Matrix.mul_apply]
    rw [hM, hK, hmul, submatrix_mul_equiv, ← kroneckerPi_mul, ← kroneckerPi_mul]
    congr 1
    refine congrArg (Matrix.kroneckerPi (R := R)) (funext fun τ ↦ ?_)
    have hτ := congrArg (Matrix.map · (Int.castRingHom R))
      (mixedCartanMatrix_mul_mul_schurMatrix_kronecker_schurMatrix (hrow τ) (hcol τ) (h τ) (ε τ)
        (hL₀ τ))
    simpa only [Matrix.map_mul, map_kronecker, ← schurMatrix_map, ← submatrix_map, Matrix.map_one,
      map_zero, map_one] using hτ
  rw [prodCartanProduct_def, ← kronecker_mulVec_mul, ← hML]
  simp only [← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_mulVec _ L, hL, Matrix.one_mulVec]

/-- Equivariance of `prodCartanProduct` for `prodMixedCartanMatrix`:
`prodSchurRep ν (fun τ ↦ -(μ'' τ).rowLen 0) g` moves `prodCartanProduct L ι₁ ι₂ y η` to
`prodCartanProduct L (fun τ ↦ g τ * ι₁ τ) (fun τ ↦ (g τ)⁻¹ᵀ * ι₂ τ) y η`. -/
theorem prodSchurRep_mulVec_prodCartanProduct [DecidableEq Φ]
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (ν τ))] {R : Type*} [CommRing R] {N₁ N₂ : Φ → ℕ}
    (ε : ∀ τ, Fin (N₁ τ) ⊕ Fin (N₂ τ) ≃ Fin (N τ))
    {L : Matrix (∀ τ, BoundedSSYT (N τ) (ν τ))
      ((∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ'' τ))) R}
    (hL : L * (prodMixedCartanMatrix hrow hcol h).map (Int.castRingHom R) = 1)
    (g : ∀ τ, GL (Fin (N τ)) R)
    (y : (∀ τ, BoundedSSYT (N₁ τ) (μ τ)) → R)
    (η : (∀ τ, BoundedSSYT (N₂ τ) (μ'' τ)) → R) :
    (prodSchurRep ν (fun τ ↦ -((μ'' τ).rowLen 0 : ℤ)) g : Matrix _ _ R) *ᵥ
        prodCartanProduct L
          (fun τ ↦ (1 : Matrix (Fin (N₁ τ) ⊕ Fin (N₂ τ)) (Fin (N₁ τ) ⊕ Fin (N₂ τ)) R).submatrix
            (ε τ).symm Sum.inl)
          (fun τ ↦ (1 : Matrix (Fin (N₁ τ) ⊕ Fin (N₂ τ)) (Fin (N₁ τ) ⊕ Fin (N₂ τ)) R).submatrix
            (ε τ).symm Sum.inr) y η =
      prodCartanProduct L
        (fun τ ↦ (g τ : Matrix (Fin (N τ)) (Fin (N τ)) R) *
          (1 : Matrix (Fin (N₁ τ) ⊕ Fin (N₂ τ)) (Fin (N₁ τ) ⊕ Fin (N₂ τ)) R).submatrix
            (ε τ).symm Sum.inl)
        (fun τ ↦ (g τ)⁻¹.valᵀ *
          (1 : Matrix (Fin (N₁ τ) ⊕ Fin (N₂ τ)) (Fin (N₁ τ) ⊕ Fin (N₂ τ)) R).submatrix
            (ε τ).symm Sum.inr) y η := by
  set M := (prodMixedCartanMatrix hrow hcol h).map (Int.castRingHom R)
  set ι₁ := fun τ ↦ (1 : Matrix (Fin (N₁ τ) ⊕ Fin (N₂ τ)) (Fin (N₁ τ) ⊕ Fin (N₂ τ)) R).submatrix
    (ε τ).symm Sum.inl
  set ι₂ := fun τ ↦ (1 : Matrix (Fin (N₁ τ) ⊕ Fin (N₂ τ)) (Fin (N₁ τ) ⊕ Fin (N₂ τ)) R).submatrix
    (ε τ).symm Sum.inr
  have h_img : M *ᵥ ((prodSchurRep ν (fun τ ↦ -((μ'' τ).rowLen 0 : ℤ)) g : Matrix _ _ R) *ᵥ
        prodCartanProduct L ι₁ ι₂ y η) =
      fun p ↦ (prodSchurMatrix μ (fun τ ↦ (g τ : Matrix _ _ R) * ι₁ τ) *ᵥ y) p.1 *
        (prodSchurMatrix μ'' (fun τ ↦ (g τ)⁻¹.valᵀ * ι₂ τ) *ᵥ η) p.2 := by
    rw [Matrix.mulVec_mulVec, prodMixedCartanMatrix_mul_prodSchurRep, ← Matrix.mulVec_mulVec,
      prodMixedCartanMatrix_mulVec_prodCartanProduct hrow hcol h ε hL y η,
      Matrix.kronecker_mulVec_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [prodSchurMatrix_def, ← kroneckerPi_mul, ← schurMatrix_mul, ι₁, ι₂]
  calc (prodSchurRep ν (fun τ ↦ -((μ'' τ).rowLen 0 : ℤ)) g : Matrix _ _ R) *ᵥ
        prodCartanProduct L ι₁ ι₂ y η
    _ = L *ᵥ (M *ᵥ ((prodSchurRep ν (fun τ ↦ -((μ'' τ).rowLen 0 : ℤ)) g : Matrix _ _ R) *ᵥ
          prodCartanProduct L ι₁ ι₂ y η)) := by
      rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
    _ = prodCartanProduct L (fun τ ↦ (g τ : Matrix _ _ R) * ι₁ τ)
          (fun τ ↦ (g τ)⁻¹.valᵀ * ι₂ τ) y η := by
      rw [h_img, prodCartanProduct_def]

end Prod

end TauCeti.DualWeylModule
