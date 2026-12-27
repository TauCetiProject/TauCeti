/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.Basic
public import TauCeti.Analysis.Matrix.SkewAdjoint
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.Reindex
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Reindex

/-!
# Renumbering the unitary group of a sign vector

Let `ε : ι → ℤˣ` be signs, `U(ε) = TauCeti.Fock.unitaryGroup ε` the unitary group of the hermitian
form `diag(ε)`, and `e : m ≃ ι` a bijection of index types. Then `g ↦ (g_{e i, e j})` is an
isomorphism of topological groups from `U(ε)` to `U(ε ∘ e)`. It carries the Cayley measure of `U(ε)`
to the Cayley measure of `U(ε ∘ e)`. Taking `m = Fin n` transfers results about signs numbered by
`Fin n` to signs on any finite index type.

`Matrix.unitaryGroupOf.reindexContinuousMulEquiv` is the same isomorphism for the unitary group of
any matrix `A`, with values in the unitary group of the reindexed matrix. Here the target is again
the unitary group of a sign vector.

## Main definitions and results

* `TauCeti.Fock.signMatrix_comp_equiv`: the sign matrix of the renumbered signs.
* `TauCeti.Fock.reindexUnitaryGroup`: the isomorphism `U(ε) ≃ U(ε ∘ e)`.
* `TauCeti.Fock.map_reindexUnitaryGroup_cayleyMeasure`: the image of the Cayley measure.

## Attribution

`TauCeti.Fock.reindexUnitaryGroup` corresponds to `New.U.reindex` in
`src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descended from https://github.com/lsernau/grh-lean, which treats
the unitary group of any matrix over a ring. The statement on measures is not in that source.
-/

public section

open MeasureTheory Matrix

namespace TauCeti.Fock

variable {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]

omit [Fintype ι] [Fintype m] in
/-- Renumbering the signs reindexes the sign matrix. -/
theorem signMatrix_comp_equiv (ε : ι → ℤˣ) (e : m ≃ ι) :
    signMatrix (ε ∘ e) = (signMatrix ε).submatrix e e := by
  simp [signMatrix_eq_diagonal, Function.comp_def]

/-- **Renumbering the unitary group of signs `ε`** along `e : m ≃ ι`: the isomorphism of topological
groups `g ↦ (g_{e i, e j})` from `U(ε)` to `U(ε ∘ e)`. -/
noncomputable def reindexUnitaryGroup (ε : ι → ℤˣ) (e : m ≃ ι) :
    unitaryGroup ε ≃ₜ* unitaryGroup (ε ∘ e) :=
  (unitaryGroupOf.reindexContinuousMulEquiv e.symm (signMatrix ε)).trans <|
    (ContinuousMulEquiv.refl (GL m ℂ)).ofSubgroups _ _ <| by
      have hid : (ContinuousMulEquiv.refl (GL m ℂ)).toMulEquiv.toMonoidHom = MonoidHom.id _ :=
        ContinuousMulEquiv.toMonoidHom_refl
      rw [hid, Subgroup.map_id, unitaryGroup, signMatrix_comp_equiv, Equiv.symm_symm]

/-- The matrix of the renumbered element of `U(ε)`. -/
@[simp]
theorem coe_reindexUnitaryGroup_apply (ε : ι → ℤˣ) (e : m ≃ ι) (g : unitaryGroup ε) :
    ((reindexUnitaryGroup ε e g : GL m ℂ) : Matrix m m ℂ) =
      ((g : GL ι ℂ) : Matrix ι ι ℂ).submatrix e e := by
  rw [reindexUnitaryGroup, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.coe_ofSubgroups_apply,
    ContinuousMulEquiv.refl_apply, unitaryGroupOf.coe_reindexContinuousMulEquiv_apply,
    Equiv.symm_symm]

/-- The inverse of `TauCeti.Fock.reindexUnitaryGroup ε e` renumbers along `e.symm`. -/
@[simp]
theorem coe_symm_reindexUnitaryGroup_apply (ε : ι → ℤˣ) (e : m ≃ ι) (g : unitaryGroup (ε ∘ e)) :
    (((reindexUnitaryGroup ε e).symm g : GL ι ℂ) : Matrix ι ι ℂ) =
      ((g : GL m ℂ) : Matrix m m ℂ).submatrix e.symm e.symm := by
  have h := coe_reindexUnitaryGroup_apply ε e ((reindexUnitaryGroup ε e).symm g)
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  simp [h]

/-- **Renumbering the Cayley measure of `U(ε)`**: the isomorphism `U(ε) ≃ U(ε ∘ e)` carries the
Cayley measure built from a measure `μ` on the skew-Hermitian matrices to the one built from the
image of `μ` under the renumbering `S ↦ (S_{e i, e j})`. -/
theorem map_reindexUnitaryGroup_cayleyMeasure (ε : ι → ℤˣ) (e : m ≃ ι)
    [MeasurableSpace (unitaryGroup ε)] [BorelSpace (unitaryGroup ε)]
    [MeasurableSpace (unitaryGroup (ε ∘ e))] [BorelSpace (unitaryGroup (ε ∘ e))]
    (μ : Measure (skewAdjoint.submodule ℝ (Matrix ι ι ℂ))) :
    (unitaryGroupOf.cayleyMeasure (signMatrix ε) μ).map (reindexUnitaryGroup ε e) =
      unitaryGroupOf.cayleyMeasure (signMatrix (ε ∘ e)) (μ.map (reindexSkewAdjoint ℝ e.symm)) := by
  -- the statement for any form equal to the reindexed one, and any map that reindexes matrices
  have key (B : Matrix m m ℂ) (hB : B = (signMatrix ε).submatrix e.symm.symm e.symm.symm)
      [MeasurableSpace (unitaryGroupOf B)] [BorelSpace (unitaryGroupOf B)]
      (φ : unitaryGroup ε → unitaryGroupOf B)
      (hφ : ∀ g, ((φ g : GL m ℂ) : Matrix m m ℂ) = ((g : GL ι ℂ) : Matrix ι ι ℂ).submatrix e e) :
      (unitaryGroupOf.cayleyMeasure (signMatrix ε) μ).map φ =
        unitaryGroupOf.cayleyMeasure B (μ.map (reindexSkewAdjoint ℝ e.symm)) := by
    subst hB
    have h : φ = unitaryGroupOf.reindexContinuousMulEquiv e.symm (signMatrix ε) :=
      funext fun g ↦ unitaryGroupOf.ext <| by
        rw [hφ, unitaryGroupOf.coe_reindexContinuousMulEquiv_apply, Equiv.symm_symm]
    rw [h]
    exact unitaryGroupOf.map_reindexContinuousMulEquiv_cayleyMeasure conjTranspose_signMatrix
      e.symm μ
  exact key _ (signMatrix_comp_equiv ε e) _ (coe_reindexUnitaryGroup_apply ε e)

end TauCeti.Fock
