/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Projective
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# The centre of the unitary group

The centre of `U(n)` consists of the unit scalars `c • 1`, since the unitary matrices span the
matrix algebra. Only finitely many of them have determinant `c ^ n = 1`.

## Main results

* `Matrix.UnitaryGroup.center_eq_range_scalarHom`: the centre of `U(n)` is the group of unit
  scalars.
* `Matrix.UnitaryGroup.finite_ker_detCircle_inf_center`: the central elements of `SU(n)` are finite
  in number.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Matrix.UnitaryGroup

open TauCeti

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- **The centre of `U(n)`** is the group of unit scalars. -/
theorem center_eq_range_scalarHom :
    Subgroup.center (unitaryGroup n ℂ) = (scalarHom n ℂ).range := by
  refine le_antisymm (fun U hU ↦ ?_) range_scalarHom_le_center
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, Subtype.ext (Subsingleton.elim _ _)⟩
  -- As the unitary matrices span, `U` commutes with every matrix.
  have h (X : Matrix n n ℂ) : Commute (U : Matrix n n ℂ) X := by
    have hX : X ∈ Submodule.span ℂ (unitary (Matrix n n ℂ) : Set (Matrix n n ℂ)) := by
      rw [CStarAlgebra.span_unitary]
      exact Submodule.mem_top
    induction hX using Submodule.span_induction with
    | mem X hX => exact congrArg Subtype.val (Subgroup.mem_center_iff.1 hU ⟨X, hX⟩).symm
    | zero => exact Commute.zero_right _
    | add X Y _ _ hX hY => exact hX.add_right hY
    | smul c X _ hX => exact hX.smul_right c
  obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_single fun i j _ ↦ (h (single i j 1)).symm
  exact mem_range_scalarHom_iff.2 ⟨c, hc.symm⟩

/-- The central elements of `U(n)` of determinant `1` are finite in number: they are the scalars
`c • 1` with `c ^ n = 1`. -/
theorem finite_ker_detCircle_inf_center :
    Finite ((detCircle : unitaryGroup n ℂ →* Circle).ker ⊓ Subgroup.center (unitaryGroup n ℂ) :
      Subgroup (unitaryGroup n ℂ)) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have : Subsingleton (unitaryGroup n ℂ) := ⟨fun _ _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    infer_instance
  refine Set.Finite.subset (((Polynomial.nthRootsFinset (Fintype.card n) (1 : ℂ)).finite_toSet.image
    (scalar n)).preimage Subtype.val_injective.injOn) fun U hU ↦ ?_
  obtain ⟨hdet, hcen⟩ := hU
  rw [SetLike.mem_coe, center_eq_range_scalarHom] at hcen
  obtain ⟨c, hc⟩ := mem_range_scalarHom_iff.1 hcen
  refine ⟨c, ?_, hc.symm⟩
  rw [SetLike.mem_coe, Polynomial.mem_nthRootsFinset Fintype.card_pos]
  have h := (mem_specialUnitaryGroup_iff.1
    (mem_ker_detCircle_iff_mem_specialUnitaryGroup.1 hdet)).2
  rwa [hc, scalar_apply, det_diagonal, Finset.prod_const, Finset.card_univ] at h

end Matrix.UnitaryGroup
