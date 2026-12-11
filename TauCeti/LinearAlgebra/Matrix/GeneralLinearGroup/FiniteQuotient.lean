/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.FiniteQuotient
import TauCeti.Algebra.Group.Hom.Lift

/-!
# Finite quotients of general linear groups factor through the determinant

Over a characteristic-zero field, every homomorphism from `GL n F` to a finite group
annihilates the determinant kernel. The same holds for maps to a monoid with finitely many
units. In positive rank it therefore factors uniquely through `det : GL n F →* Fˣ`. The target
need not be commutative: commutativity of the image is a consequence of the factorisation.

For finite-dimensional representations over finite fields this reduces the action to the
abelian group `Fˣ`, the first step in finding a character subrepresentation after extending
coefficients.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique
  de la tour de Drinfeld*, Forum Math. Pi 11 (2023), proof of Lemma 4.28.
-/

public section

namespace MonoidHom

open Matrix Matrix.GeneralLinearGroup

variable {F ι H : Type*} [Field F] [CharZero F] [Fintype ι] [DecidableEq ι]
  [Monoid H] [Finite Hˣ]

/-- A homomorphism from `GL n F` to a monoid with finitely many units kills every
determinant-one matrix when `F` has characteristic zero. -/
theorem ker_det_le_ker_of_finite (f : GL ι F →* H) : det.ker ≤ f.ker := by
  rw [← SpecialLinearGroup.range_toGL_eq_ker_det]
  exact (MonoidHom.range_le_ker_iff _ f).2
    (eq_one_of_specialLinearGroup_of_finite (f.comp SpecialLinearGroup.toGL))

/-- In positive rank, every homomorphism from a general linear group over a
characteristic-zero field to a monoid with finitely many units factors uniquely through
the determinant. -/
theorem existsUnique_comp_det_of_finite [Nonempty ι] (f : GL ι F →* H) :
    ∃! χ : Fˣ →* H, χ.comp det = f :=
  (MonoidHom.existsUnique_comp_eq_iff_ker_le f det det_surjective).mpr
    (ker_det_le_ker_of_finite f)

end MonoidHom
