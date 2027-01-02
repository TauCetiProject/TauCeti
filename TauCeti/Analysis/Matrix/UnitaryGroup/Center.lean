/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Center

/-!
# The central unitary matrices of determinant one

A central element of `U(n)` of determinant `1` is central in `SU(n)`, so it is a scalar matrix
`c • 1` with `cⁿ = 1`. In particular there are only finitely many such elements.

## Main results

* `Matrix.UnitaryGroup.mem_center_inf_ker_detCircle_iff`: the central elements of determinant `1`
  are the scalar matrices of the `n`-th roots of unity.
* `Matrix.UnitaryGroup.finite_center_inf_ker_detCircle`: there are finitely many of them.
-/

public section

namespace Matrix.UnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The central unitary matrices of determinant `1`** are the scalar matrices `c • 1` with
`cⁿ = 1`. -/
theorem mem_center_inf_ker_detCircle_iff {U : unitaryGroup n ℂ} :
    U ∈ Subgroup.center (unitaryGroup n ℂ) ⊓ (detCircle : unitaryGroup n ℂ →* Circle).ker ↔
      ∃ c : ℂ, c ^ Fintype.card n = 1 ∧ scalar n c = (U : Matrix n n ℂ) := by
  rw [Subgroup.mem_inf, mem_ker_detCircle_iff_mem_specialUnitaryGroup]
  constructor
  · rintro ⟨hU, hd⟩
    refine (specialUnitaryGroup.mem_center_iff (A := ⟨(U : Matrix n n ℂ), hd⟩)).1 <|
      Subgroup.mem_center_iff.2 fun V ↦ Subtype.ext ?_
    have h := congrArg Subtype.val
      (Subgroup.mem_center_iff.1 hU ⟨V, specialUnitaryGroup_le_unitaryGroup V.property⟩)
    simpa only [Submonoid.coe_mul, Subtype.coe_mk] using h
  · rintro ⟨c, hc, h⟩
    refine ⟨Subgroup.mem_center_iff.2 fun V ↦ Subtype.ext ?_, ?_⟩
    · rw [UnitaryGroup.mul_val, UnitaryGroup.mul_val, ← h]
      exact (scalar_commute c (Commute.all c) (V : Matrix n n ℂ)).symm.eq
    · rw [← h, ← specialUnitaryGroup.coe_scalarCenter hc]
      exact Subtype.property _

/-- **The centre of `U(n)` has finitely many elements of determinant `1`.** -/
instance finite_center_inf_ker_detCircle :
    Finite (Subgroup.center (unitaryGroup n ℂ) ⊓
      (detCircle : unitaryGroup n ℂ →* Circle).ker : Subgroup (unitaryGroup n ℂ)) := by
  -- Such an element is an element of the centre of `SU(n)`.
  have h (U : (Subgroup.center (unitaryGroup n ℂ) ⊓
      (detCircle : unitaryGroup n ℂ →* Circle).ker : Subgroup (unitaryGroup n ℂ))) :
      ∃ z : Subgroup.center (specialUnitaryGroup n ℂ), ((z : specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) = (U : unitaryGroup n ℂ) := by
    obtain ⟨c, hc, hU⟩ := mem_center_inf_ker_detCircle_iff.1 U.property
    exact ⟨specialUnitaryGroup.scalarCenter hc, (specialUnitaryGroup.coe_scalarCenter hc).trans hU⟩
  choose z hz using h
  exact Finite.of_injective z fun U V hUV ↦ Subtype.ext <| Subtype.ext <| by
    rw [← hz, ← hz, hUV]

end Matrix.UnitaryGroup
