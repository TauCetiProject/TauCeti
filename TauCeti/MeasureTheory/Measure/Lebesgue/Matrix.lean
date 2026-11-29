/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.RowCol

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Lebesgue measure under matrix vectorization

Matrices over a measure space inherit the product measure on their entries via
`Matrix.ofMeasurableEquiv`. It is sigma-finite when the entry measure is and inherits additive
Haar volume from its entries. The volume of the matrices with entries in a set is the volume
of that set raised to the number of entries. Reindexing rows and columns along equivalences,
placing the columns of two matrices side by side, and reading a vector as a one-column matrix
only regroup the entries, so they preserve volume.

Column-stacking vectorization preserves product Lebesgue measure, also when either index type
is empty. Thus a density on Euclidean vector coordinates transfers to a matrix density without
a Jacobian factor. The proof regroups product coordinates with `TauCeti.measurePreserving_piCurry`
and uses Mathlib's `PiLp.volume_preserving_toLp` for the Euclidean volume normalization.
-/

public section

noncomputable section

open MeasureTheory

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
  rfl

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
  rfl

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
