/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FiniteQuotient
import Mathlib.Data.FunLike.Fintype

/-!
# General linear group representations on finite modules

A representation of `GL n F` on a finite module over any semiring is
trivial on `SL n F` if `F` has characteristic zero. In positive rank it factors uniquely
through a representation of `Fˣ` along the determinant. Continuity is not required.
For a finitely generated module over a finite semiring, `Module.finite_of_finite` supplies
the finiteness hypothesis.

In particular this applies to every finite-dimensional representation over a finite field,
such as the finite-dimensional subrepresentations of mod-p tower cohomology. It reduces
the search for a character subrepresentation to the corresponding question for the
abelian group `Fˣ`.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique
  de la tour de Drinfeld*, Forum Math. Pi 11 (2023), proof of Lemma 4.28.
-/

public section

namespace Representation

variable {F ι R V : Type*} [Field F] [CharZero F] [Fintype ι] [DecidableEq ι]
  [Semiring R] [AddCommMonoid V] [Module R V] [Finite V]

/-- In positive rank, a representation of a general linear group over a characteristic-zero
field on a finite module over any semiring factors uniquely through the
determinant. In particular this applies to finite-dimensional representations over finite
fields. -/
theorem existsUnique_comp_det_of_finite [Nonempty ι]
    (ρ : Representation R (Matrix.GeneralLinearGroup ι F) V) :
    ∃! χ : Representation R Fˣ V, χ.comp Matrix.GeneralLinearGroup.det = ρ := by
  have : Finite (V →ₗ[R] V) := FunLike.finite _
  exact MonoidHom.existsUnique_comp_det_of_finite ρ

end Representation
