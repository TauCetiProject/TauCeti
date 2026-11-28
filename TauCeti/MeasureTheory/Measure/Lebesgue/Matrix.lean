/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Lebesgue measure under matrix vectorization

Matrices over a measure space inherit the product measure on their entries via
`Matrix.ofMeasurableEquiv`. It is sigma-finite when the entry measure is and inherits additive
Haar volume from its entries. The volume of the matrices with entries in a set is the volume
of that set raised to the number of entries.

Row-major coordinates preserve product Lebesgue measure by
`TauCeti.measurePreserving_curry` and `PiLp.volume_preserving_ofLp`. Column-stacking can
equivalently be constructed using `TauCeti.measurePreserving_piCurry` and
`PiLp.volume_preserving_toLp`; here it is derived from the row-major result using
`MeasureTheory.volume_measurePreserving_piCongrLeft`.
These results also cover empty index types, so densities transfer without a Jacobian factor.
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

end Matrix

namespace TauCeti

/-- Reading row-indexed Euclidean coordinates as a real matrix preserves volume. -/
theorem volume_preserving_matrixRowMajorMeasurableEquiv {m n : Type*} [Fintype m] [Fintype n] :
    MeasurePreserving (matrixRowMajorMeasurableEquiv (m := m) (n := n) (p := 2) (α := ℝ))
      volume volume := by
  have hrow := measurePreserving_curry (fun _ : m => fun _ : n => (volume : Measure ℝ))
  have hmatrix := Matrix.volume_preserving_ofMeasurableEquiv m n ℝ
  have hofLp := PiLp.volume_preserving_ofLp (m × n)
  rw [volume_pi] at hofLp
  have h := hmatrix.comp (hrow.comp hofLp)
  refine h.congr (MeasurableEquiv.measurable _) (ae_of_all _ fun X => ?_)
  ext i j
  simp only [Function.comp_apply, matrixRowMajorMeasurableEquiv_apply,
    Matrix.ofMeasurableEquiv_apply, MeasurableEquiv.coe_curry, Function.curry_apply,
    Matrix.of_apply]

/-- Column-stacking vectorization carries product Lebesgue measure on real matrices to Euclidean
volume on the vectorized coordinates. -/
theorem volume_preserving_matrixVecMeasurableEquiv {m n : Type*} [Fintype m] [Fintype n] :
    MeasurePreserving (matrixVecMeasurableEquiv (m := m) (n := n) (α := ℝ) 2) volume volume := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : m × n => ℝ) (Equiv.prodComm n m)
  have hreindex := (volume_measurePreserving_piCongrLeft
    (fun _ : m × n => ℝ) (Equiv.prodComm n m)).symm e
  have hswap := (PiLp.volume_preserving_toLp (n × m)).comp
    (hreindex.comp (PiLp.volume_preserving_ofLp (m × n)))
  have h := hswap.comp
    ((volume_preserving_matrixRowMajorMeasurableEquiv (m := m) (n := n)).symm
      (matrixRowMajorMeasurableEquiv 2))
  refine h.congr (MeasurableEquiv.measurable _) (ae_of_all _ fun X => ?_)
  ext ⟨j, i⟩
  simp [e, Function.comp_apply, MeasurableEquiv.piCongrLeft,
    Equiv.piCongrLeft_symm_apply, Matrix.vec]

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
