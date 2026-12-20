/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.NumberTheory.ThetaLift.StandardData.Basic
import TauCeti.Topology.Algebra.Support.Extend
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Instances.Matrix.LocallyConstant

/-!
# Local constancy and compact support of standard data

Let `O` be a subring of a commutative topological ring `A`, such as the integers of a finite
product of non-archimedean local fields. The standard row and column data of an integral matrix
`s` are extended by zero from integral matrices. They are locally constant when `O` is open and
the character `χ` of `O` is locally constant, and compactly supported when `O` is compact.

A tame character is locally constant: its inverse on units is inflated from a character of the
residue ring along the reduction modulo a uniformizer, which is locally constant
(`MulChar.isLocallyConstant_of_comp_eq_inv`, `TauCeti.isLocallyConstant_of_ker_eq_span`).

## Main results

* `Subring.isLocallyConstant_standardRowDatum`, `Subring.isLocallyConstant_standardColDatum`:
  the standard data of a locally constant character over an open subring are locally constant.
* `Subring.hasCompactSupport_standardRowDatum`, `Subring.hasCompactSupport_standardColDatum`:
  over a compact subring the standard data have compact support.
* `Subring.isLocallyConstant_standardRowDatum_reindex`,
  `Subring.hasCompactSupport_standardRowDatum_reindex`: the same for the standard row datum read
  with the columns in the order of an equivalence `b ⊕ a ≃ n`.

The support of the column datum consists of matrices with an integral left inverse by
`Subring.exists_leftInverse_of_standardColDatum_ne_zero`.

## References

These results follow [ShortProof] and `New.stdColDatum_mem_schwartzBruhat`,
`New.stdRowDatum_mem` in grh-lean @72fead1, `grh/src/Lib/SiegelWeil/Tower/LineGaussSums.lean`
(Apache 2.0). Here the primitivity of the residue character is not needed. The forms read with
the columns in the order of an equivalence `b ⊕ a ≃ n` serve the standard data in the coordinates
`σ' : b ⊕ r' ≃ n'` of `New.Exchange.planeDatum` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from grh-lean).
-/

public section

open Matrix Set Topology

namespace Subring

variable {A C b a : Type*} [CommRing A] [TopologicalSpace A] [CommGroupWithZero C]
  [Fintype b] [Fintype a] [DecidableEq b] [DecidableEq a]
  (O : Subring A) (χ : MulChar O C) (s : Matrix b (b ⊕ a) O)

/-- Over an open subring, the standard row datum of a locally constant character is locally
constant. -/
theorem isLocallyConstant_standardRowDatum [IsTopologicalRing A] (hO : IsOpen (O : Set A))
    (hχ : IsLocallyConstant χ) : IsLocallyConstant (O.standardRowDatum χ s) := by
  rw [standardRowDatum_def]
  -- An open additive subgroup is closed, so the integral matrices are open and closed.
  refine hO.isOpenEmbedding_subtypeVal.isLocallyConstant_extend_matrix_map
    (O.toAddSubgroup.isClosed_of_isOpen hO).isClosedEmbedding_subtypeVal.isClosed_range
    ((hχ.comp_continuous ?_).comp (·⁻¹))
  refine (continuous_matrix fun i j ↦ ?_).matrix_det
  cases i <;> simp only [fromRows_apply_inl, fromRows_apply_inr] <;> fun_prop

omit [DecidableEq a] in
/-- Over an open subring, the standard column datum of a locally constant character is locally
constant. -/
theorem isLocallyConstant_standardColDatum [IsTopologicalRing A] (hO : IsOpen (O : Set A))
    (hχ : IsLocallyConstant χ) : IsLocallyConstant (O.standardColDatum χ s) := by
  rw [standardColDatum_def]
  refine hO.isOpenEmbedding_subtypeVal.isLocallyConstant_extend_matrix_map
    (O.toAddSubgroup.isClosed_of_isOpen hO).isClosedEmbedding_subtypeVal.isClosed_range
    ((hχ.comp_continuous ?_).comp (·⁻¹))
  exact (continuous_const.matrix_mul continuous_id).matrix_det

/-- Over a compact subring, the standard row datum has compact support. -/
theorem hasCompactSupport_standardRowDatum [R1Space A] (hO : IsCompact (O : Set A)) :
    HasCompactSupport (O.standardRowDatum χ s) := by
  have : CompactSpace O := isCompact_iff_compactSpace.mp hO
  rw [standardRowDatum_def]
  exact Continuous.hasCompactSupport_extend_zero_of_compactSpace
    (continuous_id.matrix_map continuous_subtypeVal) _

omit [DecidableEq a] in
/-- Over a compact subring, the standard column datum has compact support. -/
theorem hasCompactSupport_standardColDatum [R1Space A] (hO : IsCompact (O : Set A)) :
    HasCompactSupport (O.standardColDatum χ s) := by
  have : CompactSpace O := isCompact_iff_compactSpace.mp hO
  rw [standardColDatum_def]
  exact Continuous.hasCompactSupport_extend_zero_of_compactSpace
    (continuous_id.matrix_map continuous_subtypeVal) _

section Reindex

variable {n : Type*} (σ : b ⊕ a ≃ n)

/-- Over an open subring, the standard row datum of a locally constant character, read on the
`a × n` matrices with the columns in the order `σ : b ⊕ a ≃ n`, is locally constant. -/
theorem isLocallyConstant_standardRowDatum_reindex [IsTopologicalRing A]
    (hO : IsOpen (O : Set A)) (hχ : IsLocallyConstant χ) :
    IsLocallyConstant fun x : a × n → A ↦ O.standardRowDatum χ s (Matrix.of fun i j ↦ x (i, σ j)) :=
  (O.isLocallyConstant_standardRowDatum χ s hO hχ).comp_continuous
    (continuous_matrix fun i j ↦ continuous_apply (i, σ j))

/-- Over a compact subring, the standard row datum, read on the `a × n` matrices with the columns
in the order `σ : b ⊕ a ≃ n`, has compact support. -/
theorem hasCompactSupport_standardRowDatum_reindex [R1Space A] (hO : IsCompact (O : Set A)) :
    HasCompactSupport fun x : a × n → A ↦
      O.standardRowDatum χ s (Matrix.of fun i j ↦ x (i, σ j)) := by
  -- Reading the columns in the order `σ` is a homeomorphism onto the matrices.
  convert (O.hasCompactSupport_standardRowDatum χ s hO).comp_homeomorph
    (((Homeomorph.piCongrLeft (Y := fun _ : a × n ↦ A) ((Equiv.refl a).prodCongr σ)).symm.trans
      Homeomorph.piCurry).trans Matrix.ofHomeomorph) using 1
  ext x
  simp only [Function.comp_apply, Homeomorph.trans_apply, Matrix.coe_ofHomeomorph,
    Homeomorph.piCongrLeft_symm_apply]
  -- `Homeomorph.piCurry` is `Function.curry`, so both matrices have entry `x (i, σ j)` at `(i, j)`.
  rfl

end Reindex

end Subring
