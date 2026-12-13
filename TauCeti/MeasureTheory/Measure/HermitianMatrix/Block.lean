/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Hermitian.Gram
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Lebesgue
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Splitting a Hermitian matrix into blocks

Let `e : Fin a ⊕ Fin b ≃ Fin c` split the indices of `c × c` matrices into two blocks. A complex
Hermitian matrix `T` of size `c` is determined by its diagonal blocks `T₁₁` and `T₂₂`, Hermitian
matrices of sizes `a` and `b`, and by its off-diagonal block `T₁₂`, an arbitrary complex `a × b`
matrix; the other off-diagonal block is `T₁₂ᴴ`. `TauCeti.hermitianBlockEquiv e` is this splitting,
as a continuous real linear equivalence. It carries `TauCeti.hermitianLebesgue c` to the product
of `TauCeti.hermitianLebesgue a`, Lebesgue measure on complex `a × b` matrices and
`TauCeti.hermitianLebesgue b` (`TauCeti.measurePreserving_hermitianBlockEquiv`). When `e` keeps
the order of the indices, it only regroups the coordinates of `TauCeti.hermitianCoordinates`; a
general `e` differs from that one by conjugation with a permutation matrix, which preserves
`TauCeti.hermitianLebesgue`.

This is the change of variables between the Gram matrix of a tuple of vectors and the Gram matrices
of two subtuples together with their mutual products
(`Matrix.IsHermitian.gram_submatrix_fromCols`).

## Main declarations

* `TauCeti.hermitianBlockEquiv`, with `TauCeti.coe_hermitianBlockEquiv_fst`,
  `TauCeti.hermitianBlockEquiv_snd_fst`, `TauCeti.coe_hermitianBlockEquiv_snd_snd` for its
  components and `TauCeti.coe_hermitianBlockEquiv_symm_apply` for its inverse.
* `TauCeti.measurePreserving_hermitianBlockEquiv`,
  `TauCeti.measurePreserving_hermitianBlockEquiv_symm`.
* `Matrix.IsHermitian.gram_submatrix_fromCols`: the Gram matrix of the columns of two matrices is
  assembled by `TauCeti.hermitianBlockEquiv` from their Gram matrices and mutual products.
-/

public section

noncomputable section

open MeasureTheory Matrix
open scoped Matrix

namespace TauCeti

variable {a b c : ℕ}

/-- The splitting of a complex Hermitian matrix `T` of size `c`, along `e : Fin a ⊕ Fin b ≃ Fin c`,
into its diagonal blocks `T₁₁`, `T₂₂` and its off-diagonal block `T₁₂`. The inverse assembles
`fromBlocks T₁₁ T₁₂ T₁₂ᴴ T₂₂` and reindexes it along `e`. -/
def hermitianBlockEquiv (e : Fin a ⊕ Fin b ≃ Fin c) :
    selfAdjoint.submodule ℝ (Matrix (Fin c) (Fin c) ℂ) ≃L[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin a) (Fin a) ℂ) × Matrix (Fin a) (Fin b) ℂ ×
        selfAdjoint.submodule ℝ (Matrix (Fin b) (Fin b) ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun T :=
        (⟨(T : Matrix (Fin c) (Fin c) ℂ).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl),
            T.property.isHermitian.submatrix _⟩,
          (T : Matrix (Fin c) (Fin c) ℂ).submatrix (e ∘ Sum.inl) (e ∘ Sum.inr),
          ⟨(T : Matrix (Fin c) (Fin c) ℂ).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr),
            T.property.isHermitian.submatrix _⟩)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun p :=
        ⟨(fromBlocks (p.1 : Matrix (Fin a) (Fin a) ℂ) p.2.1 p.2.1ᴴ
            (p.2.2 : Matrix (Fin b) (Fin b) ℂ)).submatrix e.symm e.symm,
          (p.1.property.isHermitian.fromBlocks rfl p.2.2.property.isHermitian).submatrix _⟩
      left_inv T := by
        refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
        obtain ⟨x, rfl⟩ := e.surjective i
        obtain ⟨y, rfl⟩ := e.surjective j
        rcases x with x | x <;> rcases y with y | y <;> simp
      right_inv p := by
        refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ (Subtype.ext ?_)) <;> ext <;> simp }

variable (e : Fin a ⊕ Fin b ≃ Fin c) (T : selfAdjoint.submodule ℝ (Matrix (Fin c) (Fin c) ℂ))

/-- The first component of `hermitianBlockEquiv e T` is the diagonal block of `T` on the indices
`e (Sum.inl i)`. -/
@[simp] theorem coe_hermitianBlockEquiv_fst :
    ((hermitianBlockEquiv e T).1 : Matrix (Fin a) (Fin a) ℂ) =
      (T : Matrix (Fin c) (Fin c) ℂ).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) := (rfl)

/-- The second component of `hermitianBlockEquiv e T` is the off-diagonal block of `T`, with rows
`e (Sum.inl i)` and columns `e (Sum.inr j)`. -/
@[simp] theorem hermitianBlockEquiv_snd_fst :
    (hermitianBlockEquiv e T).2.1 =
      (T : Matrix (Fin c) (Fin c) ℂ).submatrix (e ∘ Sum.inl) (e ∘ Sum.inr) := (rfl)

/-- The third component of `hermitianBlockEquiv e T` is the diagonal block of `T` on the indices
`e (Sum.inr j)`. -/
@[simp] theorem coe_hermitianBlockEquiv_snd_snd :
    ((hermitianBlockEquiv e T).2.2 : Matrix (Fin b) (Fin b) ℂ) =
      (T : Matrix (Fin c) (Fin c) ℂ).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) := (rfl)

/-- The inverse of `hermitianBlockEquiv e` assembles the block matrix with diagonal blocks `T₁` and
`T₂` and off-diagonal blocks `X` and `Xᴴ`, reindexed along `e`. -/
@[simp] theorem coe_hermitianBlockEquiv_symm_apply
    (p : selfAdjoint.submodule ℝ (Matrix (Fin a) (Fin a) ℂ) × Matrix (Fin a) (Fin b) ℂ ×
      selfAdjoint.submodule ℝ (Matrix (Fin b) (Fin b) ℂ)) :
    ((hermitianBlockEquiv e).symm p : Matrix (Fin c) (Fin c) ℂ) =
      (fromBlocks (p.1 : Matrix (Fin a) (Fin a) ℂ) p.2.1 p.2.1ᴴ
        (p.2.2 : Matrix (Fin b) (Fin b) ℂ)).submatrix e.symm e.symm := (rfl)

/-! ### Measure preservation -/

variable (a b) in
/-- The index set of the real coordinates of a Hermitian matrix of size `a + b`, sorted into
those of the upper left block, those of the real and imaginary parts of the upper right block, and
those of the lower right block. The pairs `(i, j)` of the imaginary parts index the entries
`(j, i)` of the lower left block. -/
private def hermitianBlockIndex :
    (Fin a × Fin a) ⊕ (((Fin a × Fin b) ⊕ (Fin a × Fin b)) ⊕ (Fin b × Fin b)) ≃
      Fin (a + b) × Fin (a + b) :=
  ((Equiv.sumProdDistrib _ _ _).trans <|
    ((Equiv.prodSumDistrib _ _ _).sumCongr (Equiv.prodSumDistrib _ _ _)).trans <|
      (Equiv.sumAssoc _ _ _).trans <| (Equiv.refl _).sumCongr <|
        (Equiv.sumAssoc _ _ _).symm.trans <|
          ((Equiv.refl _).sumCongr (Equiv.prodComm _ _)).sumCongr (Equiv.refl _)).symm.trans <|
    finSumFinEquiv.prodCongr finSumFinEquiv

variable (a b) in
/-- The real coordinates of a Hermitian matrix of size `a + b`, in the convention of
`TauCeti.hermitianCoordinates`, regrouped into the coordinates of the upper left block, the upper
right block as a complex matrix, and the coordinates of the lower right block. -/
private def hermitianBlockCoordinates :
    (Fin (a + b) × Fin (a + b) → ℝ) ≃ᵐ
      (Fin a × Fin a → ℝ) × Matrix (Fin a) (Fin b) ℂ × (Fin b × Fin b → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (hermitianBlockIndex a b)).symm.trans <|
    (MeasurableEquiv.sumPiEquivProdPi fun _ ↦ ℝ).trans <|
      MeasurableEquiv.prodCongr (.refl _) <|
        (MeasurableEquiv.sumPiEquivProdPi fun _ ↦ ℝ).trans <|
          MeasurableEquiv.prodCongr
            ((MeasurableEquiv.sumPiEquivProdPi fun _ ↦ ℝ).trans <|
              (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin a × Fin b)).symm.trans <|
                (MeasurableEquiv.piCongrRight fun _ ↦ Complex.measurableEquivRealProd.symm).trans <|
                  (MeasurableEquiv.curry (Fin a) (Fin b) ℂ).trans (Matrix.ofMeasurableEquiv _ _ _))
            (.refl _)

variable (a b) in
/-- Regrouping the coordinates preserves Lebesgue measure. -/
private theorem measurePreserving_hermitianBlockCoordinates :
    MeasurePreserving (hermitianBlockCoordinates a b) := by
  have h_complex : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : Fin a × Fin b ↦ Complex.measurableEquivRealProd.symm) :=
    volume_preserving_pi fun _ ↦ Complex.volume_preserving_equiv_real_prod.symm _
  have h_block := ((((volume_measurePreserving_sumPiEquivProdPi
    fun _ : (Fin a × Fin b) ⊕ (Fin a × Fin b) ↦ ℝ).trans
      ((volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin a × Fin b)).symm _)).trans
        h_complex).trans
          (measurePreserving_curry fun (_ : Fin a) (_ : Fin b) ↦ (volume : Measure ℂ))).trans
            (Matrix.volume_preserving_ofMeasurableEquiv (Fin a) (Fin b) ℂ)
  exact ((volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ)
    (hermitianBlockIndex a b)).symm _).trans
    ((volume_measurePreserving_sumPiEquivProdPi _).trans <| (MeasurePreserving.id _).prod <|
      (volume_measurePreserving_sumPiEquivProdPi _).trans <| h_block.prod (MeasurePreserving.id _))

/-- `hermitianBlockCoordinates` reads the coordinates of the diagonal blocks and the entries of the
upper right block. -/
private theorem hermitianBlockCoordinates_apply (x : Fin (a + b) × Fin (a + b) → ℝ) :
    hermitianBlockCoordinates a b x = (fun ij ↦ x (Fin.castAdd b ij.1, Fin.castAdd b ij.2),
      Matrix.of fun i j ↦
        ⟨x (Fin.castAdd b i, Fin.natAdd a j), x (Fin.natAdd a j, Fin.castAdd b i)⟩,
      fun ij ↦ x (Fin.natAdd a ij.1, Fin.natAdd a ij.2)) := by
  ext <;> simp [hermitianBlockCoordinates, hermitianBlockIndex, MeasurableEquiv.prodCongr,
    MeasurableEquiv.piCongrRight, MeasurableEquiv.arrowProdEquivProdArrow,
    MeasurableEquiv.coe_sumPiEquivProdPi, MeasurableEquiv.piCongrLeft, MeasurableEquiv.symm_mk,
    MeasurableEquiv.coe_mk, Equiv.piCongrLeft_symm_apply, Matrix.coe_ofMeasurableEquiv]

/-- The coordinates of the diagonal block of a Hermitian matrix along a strictly monotone map of
indices are coordinates of the matrix. -/
private theorem hermitianCoordinates_submatrix {p q : ℕ} {f : Fin p → Fin q} (hf : StrictMono f)
    (T : selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℂ)) (ij : Fin p × Fin p) :
    hermitianCoordinates p ⟨(T : Matrix (Fin q) (Fin q) ℂ).submatrix f f,
      T.property.isHermitian.submatrix f⟩ ij =
      hermitianCoordinates q T (f ij.1, f ij.2) := by
  obtain ⟨i, j⟩ := ij
  rcases le_or_gt i j with h | h
  · rw [hermitianCoordinates_apply_of_le _ _ h,
      hermitianCoordinates_apply_of_le _ _ (hf.monotone h)]
    rfl
  · rw [hermitianCoordinates_apply_of_gt _ _ h, hermitianCoordinates_apply_of_gt _ _ (hf h)]
    rfl

/-- In coordinates, the splitting along `finSumFinEquiv` is `hermitianBlockCoordinates`. -/
private theorem hermitianBlockEquiv_finSumFinEquiv_eq :
    ⇑(hermitianBlockEquiv (finSumFinEquiv (m := a) (n := b))) =
      Prod.map (hermitianCoordinates a).symm (Prod.map id (hermitianCoordinates b).symm) ∘
        hermitianBlockCoordinates a b ∘ hermitianCoordinates (a + b) := by
  funext T
  simp only [Function.comp_apply, hermitianBlockCoordinates_apply, Prod.map_apply, id_eq]
  refine Prod.ext ((hermitianCoordinates a).eq_symm_apply.2 (funext fun ij ↦ ?_))
    (Prod.ext (Matrix.ext fun i j ↦ ?_) ((hermitianCoordinates b).eq_symm_apply.2
      (funext fun ij ↦ ?_)))
  · exact hermitianCoordinates_submatrix (Fin.strictMono_castAdd b) T ij
  · have hij : Fin.castAdd b i < Fin.natAdd a j := by
      rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
      omega
    simp only [hermitianBlockEquiv_snd_fst, submatrix_apply, Function.comp_apply,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, of_apply,
      hermitianCoordinates_apply_of_le _ _ hij.le, hermitianCoordinates_apply_of_gt _ _ hij]
  · exact hermitianCoordinates_submatrix (Fin.strictMono_natAdd a) T ij

/-- Splitting along `finSumFinEquiv` preserves the measures. -/
private theorem measurePreserving_hermitianBlockEquiv_finSumFinEquiv :
    MeasurePreserving (hermitianBlockEquiv (finSumFinEquiv (m := a) (n := b)))
      (hermitianLebesgue (a + b))
      ((hermitianLebesgue a).prod (volume.prod (hermitianLebesgue b))) := by
  rw [hermitianBlockEquiv_finSumFinEquiv_eq]
  exact ((measurePreserving_hermitianCoordinates_symm a).prod ((MeasurePreserving.id _).prod
    (measurePreserving_hermitianCoordinates_symm b))).comp
      ((measurePreserving_hermitianBlockCoordinates a b).comp
        (measurePreserving_hermitianCoordinates (a + b)))

/-- **Splitting a Hermitian matrix into blocks preserves Lebesgue measure**: `hermitianBlockEquiv e`
carries `hermitianLebesgue c` to the product of `hermitianLebesgue a`, Lebesgue measure on complex
`a × b` matrices and `hermitianLebesgue b`. -/
theorem measurePreserving_hermitianBlockEquiv :
    MeasurePreserving (hermitianBlockEquiv e) (hermitianLebesgue c)
      ((hermitianLebesgue a).prod (volume.prod (hermitianLebesgue b))) := by
  obtain rfl : a + b = c := by simpa using Fintype.card_congr e
  -- `e` differs from `finSumFinEquiv` by the permutation `σ`, and reindexing along `σ` is
  -- conjugation by its permutation matrix.
  set σ : Equiv.Perm (Fin (a + b)) := finSumFinEquiv.symm.trans e
  have hconj (T : selfAdjoint.submodule ℝ (Matrix (Fin (a + b)) (Fin (a + b)) ℂ)) :
      (UnitaryGroup.hermitianConj ⟨σ.permMatrix ℂ, permMatrix_mem_unitary σ⟩ T :
        Matrix (Fin (a + b)) (Fin (a + b)) ℂ) =
        (T : Matrix (Fin (a + b)) (Fin (a + b)) ℂ).submatrix σ σ := by
    rw [UnitaryGroup.coe_hermitianConj_apply]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
      Equiv.Perm.inv_def]
  have h : ⇑(hermitianBlockEquiv e) = hermitianBlockEquiv finSumFinEquiv ∘
      UnitaryGroup.hermitianConj ⟨σ.permMatrix ℂ, permMatrix_mem_unitary σ⟩ := by
    funext T
    refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ (Subtype.ext ?_)) <;>
      simp [hconj, σ, Function.comp_def]
  rw [h]
  exact measurePreserving_hermitianBlockEquiv_finSumFinEquiv.comp
    (Matrix.UnitaryGroup.measurePreserving_hermitianConj_hermitianLebesgue _)

/-- Assembling a Hermitian matrix from its blocks preserves Lebesgue measure. -/
theorem measurePreserving_hermitianBlockEquiv_symm :
    MeasurePreserving (hermitianBlockEquiv e).symm
      ((hermitianLebesgue a).prod (volume.prod (hermitianLebesgue b))) (hermitianLebesgue c) :=
  (measurePreserving_hermitianBlockEquiv e).symm
    (hermitianBlockEquiv e).toHomeomorph.toMeasurableEquiv

end TauCeti

/-! ### Gram matrices of two blocks of columns -/

namespace Matrix

/-- The Gram matrix of the columns of `X₁` and `X₂`, in the order given by
`e : Fin a ⊕ Fin b ≃ Fin c`, is assembled by `TauCeti.hermitianBlockEquiv e` from the Gram matrices
of `X₁` and `X₂` and from the products `X₁ᴴ J X₂`. -/
theorem IsHermitian.gram_submatrix_fromCols {n : Type*} [Fintype n] {J : Matrix n n ℂ}
    (hJ : J.IsHermitian) {a b c : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c) (X₁ : Matrix n (Fin a) ℂ)
    (X₂ : Matrix n (Fin b) ℂ) :
    hJ.gram ((fromCols X₁ X₂).submatrix id e.symm) =
      (TauCeti.hermitianBlockEquiv e).symm (hJ.gram X₁, X₁ᴴ * J * X₂, hJ.gram X₂) := by
  apply Subtype.ext
  rw [hJ.coe_gram, TauCeti.coe_hermitianBlockEquiv_symm_apply, hJ.coe_gram, hJ.coe_gram,
    ← hJ.conjTranspose_fromCols_mul_mul_fromCols X₁ X₂]
  -- Both sides are `(Fᴴ J F) (e.symm i) (e.symm j)` entrywise, for `F = fromCols X₁ X₂`.
  rfl

end Matrix
