/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Determinant
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subgroups
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.IndexNormal

/-!
# Normal subgroups of projective linear groups

When `SL` is perfect, every nontrivial normal subgroup of `PGL` contains the image of `PSL`.
Over finite fields `Matrix.ProjectiveSpecialLinearGroup.index_range_toPGL_eq_gcd` gives
index one or two in degree two, so this image is the only possible proper nontrivial
normal subgroup. This controls the common quotients of two projective images.
-/

public section

open Matrix Subgroup
open scoped MatrixGroups

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

namespace Subgroup

open Matrix.ProjectiveSpecialLinearGroup

/-- For perfect `SL`, the normal subgroups of `PGL` are the trivial subgroup and all
subgroups containing the image of `PSL`. -/
theorem normal_iff_eq_bot_or_range_toPGL_le (N : Subgroup PGL(ι, F))
    (h : _root_.commutator (SpecialLinearGroup ι F) = ⊤) :
    N.Normal ↔ N = ⊥ ∨ toPGL.range ≤ N := by
  rw [← normal_comap_iff_of_surjective ProjGenLinGroup.mk_surjective,
    normal_iff_le_center_or_ker_det_le _ h]
  apply or_congr
  · rw [← ProjGenLinGroup.ker_mk, ← map_eq_bot_iff,
      map_comap_eq_self_of_surjective ProjGenLinGroup.mk_surjective]
  rw [range_toPGL,
    SpecialLinearGroup.toPGL, MonoidHom.range_comp, SpecialLinearGroup.range_toGL_eq_ker_det,
    map_le_iff_le_comap]

/-- For a finite field of order at least four, a proper nontrivial normal subgroup of
`PGL₂` exists exactly when the field order is odd. It is then the image of `PSL₂`. -/
theorem normal_and_ne_bot_and_ne_top_iff_odd_natCard_and_eq_range_toPGL_fin_two
    (N : Subgroup PGL(Fin 2, F))
    (hF : 4 ≤ Nat.card F) :
    N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ ↔ Odd (Nat.card F) ∧ N = toPGL.range := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have h := SpecialLinearGroup.commutator_eq_top_of_four_le_natCard (ι := Fin 2) hF
  have proper : (toPGL (n := Fin 2) (R := F)).range ≠ ⊤ ↔ Odd (Nat.card F) := by
    rw [Ne, MonoidHom.range_eq_top, toPGL_surjective_fin_two_iff, Nat.not_even_iff_odd]
  constructor
  · rintro ⟨hn, hb, ht⟩
    have hle := ((normal_iff_eq_bot_or_range_toPGL_le N h).mp hn).resolve_left hb
    have ho := proper.mp fun he ↦ ht (top_unique (he.ge.trans hle))
    have hi : (toPGL (n := Fin 2) (R := F)).range.index = 2 := by
      rw [index_range_toPGL_eq_gcd, Nat.card_units, Fintype.card_fin, Nat.gcd_eq_right_iff_dvd]
      rw [Nat.odd_iff] at ho
      omega
    refine ⟨ho, (hle.eq_or_lt.resolve_right fun hlt ↦ ?_).symm⟩
    exact ht ((isCoatom_of_index_prime (hi.symm ▸ Nat.prime_two)).2 N hlt)
  · rintro ⟨ho, rfl⟩
    refine ⟨inferInstance, ?_, proper.mpr ho⟩
    have := isSimpleGroup_of_commutator_eq_top h
    obtain ⟨x, hx⟩ := exists_ne (1 : ProjectiveSpecialLinearGroup (Fin 2) F)
    intro he
    apply hx
    apply toPGL_injective
    rw [map_one, ← mem_bot, ← he]
    exact ⟨x, rfl⟩

end Subgroup
