/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
import TauCeti.Algebra.Homology.HomologicalComplex.Projective.ZeroDifferential

/-!
# K-projectivity of complexes with zero differential

A cochain complex of projective objects with zero differential is K-projective
(`CochainComplex.isKProjective_of_d_eq_zero`). Unlike `CochainComplex.isKProjective_of_projective`,
this needs no bound on the complex. `CochainComplex.isKProjective_graded` is the case of
`HomologicalComplex.graded`.
-/

public section

open CategoryTheory

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- A complex of projective objects with zero differential, bounded or not, is K-projective. -/
theorem isKProjective_of_d_eq_zero (K : CochainComplex C ℤ) [∀ n, Projective (K.X n)]
    (hd : ∀ i j, K.d i j = 0) : IsKProjective K where
  -- `L.Acyclic` is `∀ i, L.ExactAt i` by definition.
  nonempty_homotopy_zero f hL := HomologicalComplex.nonempty_homotopy_zero_of_d_eq_zero hd f hL

/-- The complex with zero differential and projective terms `X n` is K-projective. -/
instance isKProjective_graded (X : ℤ → C) [∀ n, Projective (X n)] :
    IsKProjective (HomologicalComplex.graded (.up ℤ) X) :=
  -- The term of `graded (.up ℤ) X` in degree `n` is `X n` by definition.
  have (n : ℤ) : Projective ((HomologicalComplex.graded (.up ℤ) X).X n) :=
    inferInstanceAs (Projective (X n))
  isKProjective_of_d_eq_zero _ (by simp)

end CochainComplex
