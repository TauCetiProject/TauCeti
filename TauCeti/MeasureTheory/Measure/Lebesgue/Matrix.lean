/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.LinearAlgebra.Matrix.CornerBlockSucc
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import TauCeti.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Topology.Instances.Matrix
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import TauCeti.LinearAlgebra.Matrix.Kronecker.MulLeftMulRight
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Lebesgue measure under matrix vectorization

Matrices over a measure space inherit the product measure on their entries via
`Matrix.ofMeasurableEquiv`. It is sigma-finite when the entry measure is and inherits additive Haar
volume from its entries. The volume of the matrices with entries in a set is the volume of that set
raised to the number of entries. Reindexing rows and columns along equivalences, joining two
matrices by rows or columns, appending a column (`Matrix.snocCol`), and reading a vector as a
one-column matrix only regroup the entries, so they preserve volume. So does the inverse of the
last, reading the single column of a matrix as a vector
(`Matrix.volume_preserving_replicateColHomeomorph_symm`).

Assembling a matrix from its corner, first row and column, and trailing block preserves product
volume. The corresponding lower integral splits into four iterated lower integrals.

Column-stacking vectorization and row-major flattening preserve product Lebesgue measure, also
when either index type is empty. Thus a density on Euclidean vector coordinates transfers to a
matrix density without a Jacobian factor. The proofs regroup product coordinates with
`TauCeti.measurePreserving_piCurry` and `TauCeti.measurePreserving_curry`, and use Mathlib's
`PiLp.volume_preserving_toLp` for the Euclidean volume normalization.

Conjugation by a unitary matrix preserves product Lebesgue measure on complex square matrices
(`Matrix.UnitaryGroup.measurePreserving_conjStarAlgAut_volume`), since as a real-linear map it has
determinant one.
-/

public section

noncomputable section

open MeasureTheory

universe u

namespace Matrix

/-- Matrices inherit the product measure of their entries. -/
instance instMeasureSpace {m n α : Type*} [Fintype m] [Fintype n] [MeasureSpace α] :
    MeasureSpace (Matrix m n α) where
  volume := (volume : Measure (m → n → α)).map (Matrix.ofMeasurableEquiv m n α)

/-- Reading an array of entries as a matrix preserves product volume. -/
theorem volume_preserving_ofMeasurableEquiv (m n α : Type*) [Fintype m] [Fintype n]
    [MeasureSpace α] : MeasurePreserving (Matrix.ofMeasurableEquiv m n α) volume volume :=
  ⟨(Matrix.ofMeasurableEquiv m n α).measurable, rfl⟩

/-- Product matrix volume is sigma-finite whenever entry volume is. -/
instance instSigmaFiniteVolume {m n α : Type*} [Fintype m] [Fintype n] [MeasureSpace α]
    [SigmaFinite (volume : Measure α)] : SigmaFinite (volume : Measure (Matrix m n α)) := by
  rw [← (volume_preserving_ofMeasurableEquiv m n α).map_eq]
  exact (Matrix.ofMeasurableEquiv m n α).sigmaFinite_map

/-- Assembling a matrix from its top-left entry, the rest of its first row and column, and its
trailing block carries the product of the four volumes to matrix volume. -/
theorem volume_preserving_fromBlocksFinSucc {α : Type u} [MeasureSpace α]
    [SigmaFinite (volume : Measure α)] (m n : ℕ) :
    MeasurePreserving
      (fun p : α × (Fin n → α) × (Fin m → α) × Matrix (Fin m) (Fin n) α ↦
        fromBlocksFinSucc p.1 p.2.1 p.2.2.1 p.2.2.2) volume volume := by
  have htail := (volume_preserving_pi fun _ : Fin m ↦ volume_preserving_finCons α n).comp <|
    (volume_measurePreserving_arrowProdEquivProdArrow α (Fin n → α) (Fin m)).symm _ |>.comp
      ((MeasurePreserving.id (volume : Measure (Fin m → α))).prod
        ((Matrix.volume_preserving_ofMeasurableEquiv (Fin m) (Fin n) α).symm _))
  -- The composed map assembles each row with `Fin.cons`, then prepends the first row.
  simp only [fromBlocksFinSucc_def]
  exact (Matrix.volume_preserving_ofMeasurableEquiv _ _ _).comp <|
    (volume_preserving_finCons (Fin (n + 1) → α) m).comp <|
      ((volume_preserving_finCons α n).prod htail).comp
        ((measurePreserving_prodAssoc volume volume volume).symm _)

open scoped ENNReal in
/-- Lower integration against product matrix volume splits into integrals over the corner,
the rest of the first row and column, and the trailing block. -/
theorem lintegral_fromBlocksFinSucc {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)]
    {m n : ℕ} {f : Matrix (Fin (m + 1)) (Fin (n + 1)) α → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ A, f A = ∫⁻ a : α, ∫⁻ row : Fin n → α, ∫⁻ col : Fin m → α,
      ∫⁻ A : Matrix (Fin m) (Fin n) α, f (fromBlocksFinSucc a row col A) := by
  let assemble (p : α × (Fin n → α) × (Fin m → α) × Matrix (Fin m) (Fin n) α) :=
    fromBlocksFinSucc p.1 p.2.1 p.2.2.1 p.2.2.2
  have hp : MeasurePreserving assemble volume volume := volume_preserving_fromBlocksFinSucc m n
  have hg : Measurable (fun p ↦ hf.mk f (assemble p)) := hf.measurable_mk.comp hp.measurable
  have he := hp.quasiMeasurePreserving.ae hf.ae_eq_mk
  rw [← hp.lintegral_comp' hf, lintegral_congr_ae he]
  rw [Measure.volume_eq_prod, lintegral_prod _ hg.aemeasurable]
  simp only [Measure.volume_eq_prod] at he
  refine lintegral_congr_ae ((Measure.ae_ae_eq_curry_of_prod he).mono fun a ha ↦ ?_)
  have hsection : Measurable (fun p ↦ hf.mk f (assemble (a, p))) :=
    hg.comp (measurable_const.prodMk measurable_id)
  simp only [Measure.volume_eq_prod]
  rw [Measure.lintegral_prod_three _ _ _ hsection]
  refine lintegral_congr_ae ((Measure.ae_ae_eq_curry_of_prod ha).mono fun row hrow ↦ ?_)
  exact lintegral_congr_ae
    ((Measure.ae_ae_eq_curry_of_prod hrow).mono fun _ hcol ↦ lintegral_congr_ae hcol.symm)

variable {r s A : Type*} [Fintype r] [Fintype s] [MeasureSpace A]
  [SigmaFinite (volume : Measure A)]

/-- The product volume of the matrices with entries in a set is its volume raised to the number
of entries. -/
@[simp]
theorem _root_.Set.volume_matrix (S : Set A) :
    volume (S.matrix : Set (Matrix r s A)) = volume S ^ (Fintype.card r * Fintype.card s) := by
  rw [← (volume_preserving_ofMeasurableEquiv r s A).map_eq, MeasurableEquiv.map_apply,
    Set.matrix_eq_pi, ← Set.preimage_comp]
  simp [volume_pi_pi, Function.comp_def, pow_mul, Nat.mul_comm (Fintype.card r)]

/-- Matrices over a group with additive Haar volume inherit additive Haar volume on their
entries. -/
instance instIsAddHaarMeasureVolume [AddGroup A] [TopologicalSpace A] [MeasurableAdd A]
    [Measure.IsAddHaarMeasure (volume : Measure A)] :
    (volume : Measure (Matrix r s A)).IsAddHaarMeasure := by
  have : (volume : Measure (s → A)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (volume : Measure (r → s → A)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  rw [← (volume_preserving_ofMeasurableEquiv r s A).map_eq]
  -- The matrix and array instances for addition, topology and measurable space coincide.
  -- On arrays the map underlying `Matrix.ofMeasurableEquiv` is the identity.
  change ((volume : Measure (r → s → A)).map id).IsAddHaarMeasure
  rwa [Measure.map_id]

/-- Reindexing the rows and the columns of matrices along equivalences preserves product
volume. -/
theorem volume_preserving_submatrix {r' s' : Type*} [Fintype r'] [Fintype s'] (e₁ : r' ≃ r)
    (e₂ : s' ≃ s) : MeasurePreserving (fun M : Matrix r s A ↦ M.submatrix e₁ e₂) := by
  have h := volume_preserving_arrowCongr' e₁.symm (MeasurableEquiv.arrowCongr' e₂.symm (.refl A))
    (volume_preserving_arrowCongr' e₂.symm (.refl A) (.id _))
  have h_of := (volume_preserving_ofMeasurableEquiv r s A).symm (Matrix.ofMeasurableEquiv r s A)
  convert (volume_preserving_ofMeasurableEquiv r' s' A).comp (h.comp h_of) using 1
  funext M
  ext i j
  -- Both sides unfold to the entry `M (e₁ i) (e₂ j)`.
  rfl

/-- Stacking two matrices vertically preserves product volume. -/
theorem volume_preserving_fromRows {r₁ r₂ : Type*} [Fintype r₁] [Fintype r₂] :
    MeasurePreserving (fun M : Matrix r₁ s A × Matrix r₂ s A ↦ fromRows M.1 M.2) := by
  have h₀ := ((volume_preserving_ofMeasurableEquiv r₁ s A).symm
    (Matrix.ofMeasurableEquiv r₁ s A)).prod
      ((volume_preserving_ofMeasurableEquiv r₂ s A).symm (Matrix.ofMeasurableEquiv r₂ s A))
  have h₁ := volume_measurePreserving_sumPiEquivProdPi_symm fun _ : r₁ ⊕ r₂ ↦ s → A
  convert (volume_preserving_ofMeasurableEquiv (r₁ ⊕ r₂) s A).comp (h₁.comp h₀) using 1
  funext M
  -- Both presentations select the same row from the corresponding input matrix.
  ext (i | i) j <;> rfl

/-- Placing the columns of two matrices side by side preserves product volume. -/
theorem volume_preserving_fromCols {s₁ s₂ : Type*} [Fintype s₁] [Fintype s₂] :
    MeasurePreserving (fun M : Matrix r s₁ A × Matrix r s₂ A ↦ fromCols M.1 M.2) := by
  have h₀ := ((volume_preserving_ofMeasurableEquiv r s₁ A).symm
    (Matrix.ofMeasurableEquiv r s₁ A)).prod
      ((volume_preserving_ofMeasurableEquiv r s₂ A).symm (Matrix.ofMeasurableEquiv r s₂ A))
  have h₁ := (volume_measurePreserving_arrowProdEquivProdArrow (s₁ → A) (s₂ → A) r).symm
    (MeasurableEquiv.arrowProdEquivProdArrow _ _ _)
  have h₂ := volume_preserving_pi fun _ : r ↦
    volume_measurePreserving_sumPiEquivProdPi_symm fun _ : s₁ ⊕ s₂ ↦ A
  convert (volume_preserving_ofMeasurableEquiv r (s₁ ⊕ s₂) A).comp (h₂.comp (h₁.comp h₀))
    using 1
  funext M
  -- Both sides unfold to the entry `M.1 i j` or `M.2 i j` of the corresponding block.
  ext i (j | j) <;> rfl

/-- Reading a vector as a matrix with a single column preserves product volume. -/
theorem volume_preserving_replicateCol (ι : Type*) [Fintype ι] [Unique ι] :
    MeasurePreserving (replicateCol ι : (r → A) → Matrix r ι A) := by
  -- `volume_preserving_funUnique` uses the `Fintype` instance of `Unique ι`.
  have h₁ : MeasurePreserving (MeasurableEquiv.funUnique ι A).symm (volume : Measure A)
      (volume : Measure (ι → A)) := by
    convert (volume_preserving_funUnique ι A).symm (MeasurableEquiv.funUnique ι A)
  have h := volume_preserving_pi fun _ : r ↦ h₁
  convert (volume_preserving_ofMeasurableEquiv r ι A).comp h using 1
  funext w
  ext i j
  -- Both sides unfold to `w i`.
  rfl

/-- Appending a column to a matrix preserves product volume. -/
theorem volume_preserving_snocCol {n : ℕ} :
    MeasurePreserving fun p : Matrix r (Fin n) A × (r → A) ↦ snocCol p.1 p.2 := by
  have h := ((volume_preserving_submatrix (A := A) (Equiv.refl r)
    (finSumFinEquiv (m := n) (n := 1)).symm).comp volume_preserving_fromCols).comp
      ((MeasurePreserving.id volume).prod (volume_preserving_replicateCol (Fin 1)))
  convert h using 1
  funext p
  exact (reindex_fromCols_replicateCol p.1 p.2).symm

/-- Reading the single column of a matrix as a vector preserves product volume. -/
theorem volume_preserving_replicateColHomeomorph_symm (ι : Type*) [Fintype ι] [Unique ι]
    [TopologicalSpace A] : MeasurePreserving (replicateColHomeomorph r ι A).symm := by
  have h := volume_preserving_replicateCol (r := r) (A := A) ι
  rw [← coe_replicateColHomeomorph r ι A] at h
  have hid : MeasurePreserving
      ((replicateColHomeomorph r ι A).symm ∘ replicateColHomeomorph r ι A) := by
    rw [Homeomorph.symm_comp_self]
    exact .id _
  have hg : Measurable (replicateColHomeomorph r ι A).symm :=
    .of_eval fun i ↦ by
      simpa only [replicateColHomeomorph_symm_apply] using
        Matrix.measurable_apply (i := i) (j := (default : ι))
  simpa only [h.map_eq] using hid.map_of_comp hg h.measurable

end Matrix

namespace TauCeti

/-- Column-stacking vectorization carries product Lebesgue measure on real matrices to Euclidean
volume on the vectorized coordinates. -/
theorem volume_preserving_matrixVecMeasurableEquiv {m n : Type*} [Fintype m] [Fintype n] :
    MeasurePreserving (matrixVecMeasurableEquiv (m := m) (n := n) (α := ℝ) 2) volume volume := by
  let e : n × m ≃ (Σ _ : m, n) :=
    (Equiv.prodComm n m).trans (Equiv.sigmaEquivProd m n).symm
  have hc := (measurePreserving_piCurry (fun _ : m => fun _ : n => (volume : Measure ℝ))).symm
    (MeasurableEquiv.piCurry _)
  have hr := (measurePreserving_piCongrLeft (fun _ : (Σ _ : m, n) => (volume : Measure ℝ)) e).symm
    (MeasurableEquiv.piCongrLeft _ e)
  have hp := PiLp.volume_preserving_toLp (n × m)
  rw [volume_pi] at hp
  have h := hp.comp (hr.comp hc)
  have ho := (Matrix.volume_preserving_ofMeasurableEquiv m n ℝ).symm
    (Matrix.ofMeasurableEquiv m n ℝ)
  simp only [volume_pi] at ho
  refine (h.comp ho).congr (MeasurableEquiv.measurable _) (ae_of_all _ fun X => ?_)
  rw [matrixVecMeasurableEquiv_apply]
  ext ⟨j, i⟩
  simp only [MeasurableEquiv.piCongrLeft, Equiv.trans_apply, Equiv.prodComm_apply,
    MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Function.comp_apply,
    Matrix.ofMeasurableEquiv_symm_apply, Equiv.piCongrLeft_symm_apply, Prod.swap_prod_mk,
    Equiv.sigmaEquivProd_symm_apply, MeasurableEquiv.piCurry_symm_apply, Sigma.uncurry,
    Matrix.of_symm_apply, Matrix.vec, e]

/-- Row-major flattening carries product Lebesgue measure on real matrices to Euclidean volume on
the flattened coordinates. -/
theorem volume_preserving_matrixRowMajorMeasurableEquiv {m n : Type*} [Fintype m] [Fintype n] :
    MeasurePreserving (matrixRowMajorMeasurableEquiv (m := m) (n := n) (α := ℝ) 2) volume
      volume := by
  have hc := (measurePreserving_curry fun (_ : m) (_ : n) ↦ (volume : Measure ℝ)).symm
    (MeasurableEquiv.curry m n ℝ)
  have ho := (Matrix.volume_preserving_ofMeasurableEquiv m n ℝ).symm
    (Matrix.ofMeasurableEquiv m n ℝ)
  simp only [← volume_pi] at hc ho
  refine ((PiLp.volume_preserving_toLp (m × n)).comp (hc.comp ho)).congr
    (MeasurableEquiv.measurable _) (ae_of_all _ fun A ↦ ?_)
  ext ⟨i, j⟩
  simp [MeasurableEquiv.coe_curry_symm, Matrix.coe_ofMeasurableEquiv_symm]

end TauCeti

namespace TauCeti

variable {ι R : Type*} [Fintype ι] [LinearOrder ι]

/-- Assembling a matrix from its upper and strict lower entries preserves product volume. -/
theorem measurePreserving_schurMatrixMeasurableEquiv [MeasureSpace R]
    [SigmaFinite (volume : Measure R)] :
    MeasurePreserving (schurMatrixMeasurableEquiv (ι := ι) (R := R)) volume volume := by
  let p (ij : ι × ι) := ij.1 ≤ ij.2
  have hread := (Matrix.volume_preserving_ofMeasurableEquiv (ι) (ι) R).symm
    (Matrix.ofMeasurableEquiv (ι) (ι) R)
  have hflat := (measurePreserving_curry
    (fun _ _ : ι ↦ (volume : Measure R))).symm (MeasurableEquiv.curry (ι) (ι) R)
  have hsplit := volume_preserving_piEquivPiSubtypeProd (fun _ : ι × ι ↦ R) p
  have hswap := (volume_measurePreserving_piCongrLeft (fun _ : {ij // ¬p ij} ↦ R)
    (schurLowerIndexEquiv ι)).symm (MeasurableEquiv.piCongrLeft _ (schurLowerIndexEquiv ι))
  have hsplitVolume := ((MeasurePreserving.id (volume : Measure ({ij // p ij} → R))).prod
    hswap).comp (hsplit.comp (hflat.comp hread))
  refine (hsplitVolume.congr schurMatrixMeasurableEquiv.symm.measurable
    (ae_of_all _ fun A ↦ ?_)).symm schurMatrixMeasurableEquiv.symm
  apply Prod.ext <;> funext ij
  · simp [Function.comp_apply, MeasurableEquiv.coe_curry_symm, Function.uncurry]
  · simp [Function.comp_apply, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_curry_symm,
      Function.uncurry]

/-- Linear assembly of a matrix from its upper and strict lower entries preserves product volume. -/
theorem measurePreserving_schurMatrixEquiv [Semiring R] [MeasureSpace R]
    [SigmaFinite (volume : Measure R)] :
    MeasurePreserving (schurMatrixEquiv (ι := ι) (R := R)) volume volume := by
  have h : (⇑(schurMatrixMeasurableEquiv (ι := ι) (R := R))) = schurMatrixEquiv :=
    funext schurMatrixMeasurableEquiv_apply
  rw [← h]
  exact measurePreserving_schurMatrixMeasurableEquiv

end TauCeti

namespace Matrix.UnitaryGroup

/-- Conjugation by a unitary matrix preserves product Lebesgue measure on complex square
matrices: as a real-linear map it has determinant one. -/
theorem measurePreserving_conjStarAlgAut_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    MeasurePreserving (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U) volume volume := by
  let e : Matrix ι ι ℂ ≃ₗ[ℝ] (ι → ι → ℂ) := (Matrix.ofLinearEquiv ℝ).symm
  let C : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ :=
    (Unitary.conjStarAlgAut ℂ _ U).toAlgEquiv.toLinearMap.restrictScalars ℝ
  let L : (ι → ι → ℂ) →ₗ[ℝ] ι → ι → ℂ := (e : Matrix ι ι ℂ →ₗ[ℝ] _) ∘ₗ C ∘ₗ (e.symm : _ →ₗ[ℝ] _)
  have hL : LinearMap.det L = 1 := by
    rw [LinearMap.det_conj C e]
    exact Matrix.UnitaryGroup.det_conjStarAlgAut_restrictScalars U
  have : (volume : Measure (ι → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (volume : Measure (ι → ι → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have hLm : MeasurePreserving L volume volume := by
    refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by simp [hL]), hL]
    simp
  have hof := Matrix.volume_preserving_ofMeasurableEquiv ι ι ℂ
  -- Reading the entries off, conjugating and reassembling the matrix is the conjugation.
  have hfun : ⇑(Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U) =
      Matrix.ofMeasurableEquiv ι ι ℂ ∘ L ∘ (Matrix.ofMeasurableEquiv ι ι ℂ).symm := by
    ext A : 1
    simp only [Function.comp_apply, Matrix.coe_ofMeasurableEquiv, Matrix.coe_ofMeasurableEquiv_symm,
      L, C, e, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_symm,
      Matrix.coe_ofLinearEquiv, Matrix.coe_ofLinearEquiv_symm, Equiv.apply_symm_apply,
      LinearMap.coe_restrictScalars]
    exact (AlgEquiv.toLinearMap_apply (Unitary.conjStarAlgAut ℂ _ U).toAlgEquiv A).symm
  rw [hfun]
  exact hof.comp (hLm.comp (hof.symm _))

end Matrix.UnitaryGroup
