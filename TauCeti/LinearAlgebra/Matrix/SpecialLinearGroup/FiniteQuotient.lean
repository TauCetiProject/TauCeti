/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import Mathlib.GroupTheory.OrderOfElement

/-!
# Special linear groups have no finite quotients in characteristic zero

Every homomorphism from `SL n F` to a finite group is trivial when `F` has characteristic
zero. More generally, the target may be any finite monoid. Each elementary root subgroup
is a copy of the divisible additive group of `F`, and these subgroups generate `SL n F`.
No topology or continuity assumption is needed.

This is the algebraic reason that a finite representation of a general linear group over
a characteristic-zero field sees only its determinant. It applies in particular to
finite-dimensional representations over finite coefficient fields of `GL₂(ℚ_p)`.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique
  de la tour de Drinfeld*, Forum Math. Pi 11 (2023), proof of Lemma 4.28.
-/

public section

namespace MonoidHom

open Matrix Matrix.SpecialLinearGroup

variable {F ι H : Type*} [Field F] [CharZero F] [Fintype ι] [DecidableEq ι]
  [Monoid H] [Finite H]

/-- Every homomorphism from a special linear group over a characteristic-zero field to a
finite monoid is trivial, in every finite rank, including ranks zero and one. -/
theorem eq_one_of_specialLinearGroup_of_finite (f : SpecialLinearGroup ι F →* H) : f = 1 := by
  have hker : f.ker = ⊤ := by
    rw [eq_top_iff, ← closure_range_toSpecialLinearGroup_eq_top_of_field,
      Subgroup.closure_le]
    rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
    rw [TransvectionStruct.toSpecialLinearGroup_mk]
    apply MonoidHom.mem_ker.mpr
    -- A group homomorphism lands in units, even when the target is only a monoid.
    have hc : (Nat.card Hˣ) • (c / (Nat.card Hˣ : F)) = c := by
      rw [nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr
        (Nat.ne_of_gt Nat.card_pos))]
    rw [← hc, ← transvection_pow, map_pow]
    exact congrArg Units.val (pow_card_eq_one' (x := f.toHomUnits
      (transvection hij (c / (Nat.card Hˣ : F)))))
  ext g
  exact MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_top g)

end MonoidHom
