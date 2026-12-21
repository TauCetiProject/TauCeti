/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.NumberTheory.ThetaLift.StandardData.Basic
public import TauCeti.Topology.LocallyConstant.CompactSupport
import TauCeti.Topology.Algebra.Support.Extend
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Instances.Matrix.LocallyConstant

/-!
# Local constancy and compact support of standard data

Let `O` be a subring of a commutative topological ring `A`, such as the integers of a finite
product of non-archimedean local fields. The standard row and column data of an integral matrix
`s` are extended by zero from integral matrices. They are locally constant when `O` is open and
the character `χ` of `O` is locally constant, and compactly supported when `O` is compact. Over an
open compact subring, for a locally constant `χ`, they are packaged as compactly supported locally
constant functions (`LocallyConstant.compactlySupported`) of the matrix entries.

A tame character is locally constant: its inverse on units is inflated from a character of the
residue ring along the reduction modulo a uniformizer, which is locally constant
(`MulChar.isLocallyConstant_of_comp_eq_inv`, `TauCeti.isLocallyConstant_of_ker_eq_span`).

## Main definitions

* `Subring.standardRowSchwartzBruhat`, `Subring.standardColSchwartzBruhat`: over an open compact
  subring, the standard data of a locally constant character, as compactly supported
  locally constant functions of the entries `(i, j) ↦ x i j` of a matrix `x`.

## Main results

* `Subring.isLocallyConstant_standardRowDatum`, `Subring.isLocallyConstant_standardColDatum`:
  the standard data of a locally constant character over an open subring are locally constant.
* `Subring.hasCompactSupport_standardRowDatum`, `Subring.hasCompactSupport_standardColDatum`:
  over a compact subring the standard data have compact support.

The support of the column datum consists of matrices with an integral left inverse by
`Subring.exists_leftInverse_of_standardColDatum_ne_zero`.

## References

These results follow [ShortProof] and `New.stdColDatum_mem_schwartzBruhat`,
`New.stdRowDatum_mem` in grh-lean @72fead1, `grh/src/Lib/SiegelWeil/Tower/LineGaussSums.lean`
(Apache 2.0). Here the primitivity of the residue character is not needed.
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

end Subring

namespace Subring

variable {A C b a : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [Semifield C]
  [Fintype b] [Fintype a] [DecidableEq b] [DecidableEq a] (O : Subring A)
  (hO : IsOpen (O : Set A)) (hOc : IsCompact (O : Set A)) (χ : MulChar O C)
  (hχ : IsLocallyConstant χ) (s : Matrix b (b ⊕ a) O)

/-- Over an open compact subring `O`, the standard row datum of a locally constant character `χ`
as a compactly supported locally constant function of the entries `(i, j) ↦ x i j` of an
`a × (b ⊕ a)` matrix `x`: it sends `x` to `χ(det (s; x))⁻¹` if `x` is integral, and to `0`
otherwise. -/
noncomputable def standardRowSchwartzBruhat :
    LocallyConstant.compactlySupported C (a × (b ⊕ a) → A) C :=
  LocallyConstant.compactlySupported.congrLeftₗ C C
    (Homeomorph.piCurry.symm : Matrix a (b ⊕ a) A ≃ₜ (a × (b ⊕ a) → A))
    ⟨⟨O.standardRowDatum χ s, O.isLocallyConstant_standardRowDatum χ s hO hχ⟩,
      LocallyConstant.mem_compactlySupported.2 (O.hasCompactSupport_standardRowDatum χ s hOc)⟩

/-- The standard row datum, read on the entries of a matrix. -/
@[simp]
theorem standardRowSchwartzBruhat_apply (x : a × (b ⊕ a) → A) :
    (O.standardRowSchwartzBruhat hO hOc χ hχ s : LocallyConstant (a × (b ⊕ a) → A) C) x =
      O.standardRowDatum χ s (Matrix.of fun i j ↦ x (i, j)) := by
  rw [standardRowSchwartzBruhat, LocallyConstant.compactlySupported.congrLeftₗ_apply]
  -- `Homeomorph.piCurry` curries `x`
  rfl

omit [DecidableEq a] in
/-- Over an open compact subring `O`, the standard column datum of a locally constant character
`χ` as a compactly supported locally constant function of the entries `(i, j) ↦ y i j` of a
`(b ⊕ a) × b` matrix `y`: it sends `y` to `χ(det (s y))⁻¹` if `y` is integral, and to `0`
otherwise. -/
noncomputable def standardColSchwartzBruhat :
    LocallyConstant.compactlySupported C ((b ⊕ a) × b → A) C :=
  LocallyConstant.compactlySupported.congrLeftₗ C C
    (Homeomorph.piCurry.symm : Matrix (b ⊕ a) b A ≃ₜ ((b ⊕ a) × b → A))
    ⟨⟨O.standardColDatum χ s, O.isLocallyConstant_standardColDatum χ s hO hχ⟩,
      LocallyConstant.mem_compactlySupported.2 (O.hasCompactSupport_standardColDatum χ s hOc)⟩

omit [DecidableEq a] in
/-- The standard column datum, read on the entries of a matrix. -/
@[simp]
theorem standardColSchwartzBruhat_apply (y : (b ⊕ a) × b → A) :
    (O.standardColSchwartzBruhat hO hOc χ hχ s : LocallyConstant ((b ⊕ a) × b → A) C) y =
      O.standardColDatum χ s (Matrix.of fun i j ↦ y (i, j)) := by
  rw [standardColSchwartzBruhat, LocallyConstant.compactlySupported.congrLeftₗ_apply]
  -- `Homeomorph.piCurry` curries `y`
  rfl

end Subring
