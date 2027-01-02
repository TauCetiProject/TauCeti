/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.UnitaryGroup.ColumnProjector
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The column projections of a Haar distributed unitary matrix

Let `U` be a Haar distributed orthogonal or unitary matrix over `𝕜 = ℝ` or `ℂ`, with a finite index
type `ι`, and let `Pᵢ = uᵢ uᵢ⋆` be the projections onto its columns
(`Matrix.UnitaryGroup.columnProjector`). The joint law of the family `(Pᵢ)ᵢ` is invariant under
simultaneous conjugation by a fixed orthogonal or unitary matrix, and each `Pᵢ` has the mean
`(card ι)⁻¹ I`.

## Main results

* `TauCeti.map_selfAdjointConj_map_columnProjector_haarProb`: the invariance of the joint law.
* `TauCeti.integral_columnProjector_apply_haarProb`, `TauCeti.integral_columnProjector_haarProb`:
  the mean of a column projection, for the entries and as a self-adjoint matrix.
-/

public section

noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure UnitaryGroup
open scoped TauCeti.SelfAdjointMatrix

namespace TauCeti

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

local notation "Herm" => selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)
local notation "Frames" => unitaryGroup ι 𝕜

/-- The law of the projections onto the columns of a Haar distributed matrix is invariant under
simultaneous conjugation. -/
theorem map_selfAdjointConj_map_columnProjector_haarProb (W : Frames) :
    ((haarProb Frames).map columnProjector).map (fun P i ↦ selfAdjointConj W (P i)) =
      (haarProb Frames).map (columnProjector : Frames → ι → Herm) := by
  have hP : Measurable (columnProjector : Frames → ι → Herm) :=
    .of_eval fun i ↦ ((continuous_apply i).comp continuous_columnProjector).measurable
  have hW : Measurable fun (P : ι → Herm) i ↦ selfAdjointConj W (P i) :=
    .of_eval fun i ↦ (selfAdjointConj W).continuous.measurable.comp (measurable_pi_apply i)
  rw [Measure.map_map hW hP]
  conv_rhs => rw [← (measurePreserving_mul_left (haarProb Frames) W).map_eq,
    Measure.map_map hP (measurable_const_mul W)]
  exact congrArg (Measure.map · _) (funext fun U ↦ funext fun i ↦ (columnProjector_mul W U i).symm)

/-- The entries of the projection onto a column of a Haar distributed matrix have the means
`E[Uₐᵢ conj(U_bᵢ)] = (card ι)⁻¹` if `a = b` and `0` otherwise. -/
theorem integral_columnProjector_apply_haarProb (i a b : ι) :
    ∫ U, (columnProjector U i : Matrix ι ι 𝕜) a b ∂haarProb Frames =
      (Fintype.card ι : 𝕜)⁻¹ * (1 : Matrix ι ι 𝕜) a b := by
  have hint (j : ι) : Integrable (fun U ↦ (columnProjector U j : Matrix ι ι 𝕜) a b)
      (haarProb Frames) :=
    ((continuous_subtypeVal.comp ((continuous_apply j).comp
      continuous_columnProjector)).matrix_elem a b).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  -- Permuting the columns shows that the mean does not depend on `i`.
  have hperm (j : ι) : ∫ U, (columnProjector U j : Matrix ι ι 𝕜) a b ∂haarProb Frames =
      ∫ U, (columnProjector U i : Matrix ι ι 𝕜) a b ∂haarProb Frames := by
    rw [← integral_mul_right_eq_self _ (permutationUnitary (Equiv.swap i j))]
    simp only [columnProjector_mul_permutationUnitary, Equiv.swap_apply_right]
  have hsum : ∑ j, ∫ U, (columnProjector U j : Matrix ι ι 𝕜) a b ∂haarProb Frames =
      (1 : Matrix ι ι 𝕜) a b := by
    rw [← integral_finsetSum _ fun j _ ↦ hint j]
    simp only [← Matrix.sum_apply, sum_coe_columnProjector, integral_const, probReal_univ, one_smul]
  have hn : (Fintype.card ι : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨i⟩).ne'
  rw [← hsum, Finset.sum_congr rfl fun j _ ↦ hperm j, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, inv_mul_cancel_left₀ hn]

/-- The projection onto a column of a Haar distributed `n × n` matrix has the mean `n⁻¹ I`, as a
self-adjoint matrix. -/
theorem integral_columnProjector_haarProb {n : ℕ} (i : Fin n) :
    ∫ U, columnProjector U i ∂haarProb (unitaryGroup (Fin n) 𝕜) =
      (n : ℝ)⁻¹ • selfAdjointDiagonal 1 := by
  have hint : Integrable (columnProjector · i) (haarProb (unitaryGroup (Fin n) 𝕜)) :=
    ((continuous_apply i).comp continuous_columnProjector).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  ext a b
  let e : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜) →L[ℝ] 𝕜 :=
    ((entryLinearMap ℝ 𝕜 a b).comp (Submodule.subtype _)).toContinuousLinearMap
  have he : e (∫ U, columnProjector U i ∂haarProb (unitaryGroup (Fin n) 𝕜)) =
      (Fintype.card (Fin n) : 𝕜)⁻¹ * (1 : Matrix (Fin n) (Fin n) 𝕜) a b :=
    (e.integral_comp_comm hint).symm.trans (integral_columnProjector_apply_haarProb i a b)
  refine he.trans ?_
  simp [RCLike.real_smul_eq_coe_mul]

end TauCeti
