/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import TauCeti.RingTheory.GradedAlgebra.Generators

/-!
# Gradings of free algebras by generator degrees

An assignment of degrees to the generators of a free algebra gives a grading whose pieces are
the spans of words of the corresponding total degree. When the degrees count occurrences of
each generator, every piece is a finite module.
-/

public section

open scoped DirectSum

namespace FreeAlgebra

open TauCeti.GradedAlgebra (finite_wordSpan_single isInternal_wordSpan_of_algHom
  mem_wordSpan_self wordSpan)

variable {R I Γ : Type*} [CommSemiring R] [AddMonoid Γ] [DecidableEq Γ]

/-- Word spans for any assignment of degrees to free generators form an internal direct sum. -/
theorem isInternal_wordSpan_ι (deg : I → Γ) :
    DirectSum.IsInternal (wordSpan R (ι R) deg) := by
  let G := fun n => ↥(wordSpan R (ι R) deg n)
  let e (i : I) := DirectSum.of G (deg i) ⟨ι R i, mem_wordSpan_self (ι R) deg i⟩
  apply isInternal_wordSpan_of_algHom (ι R) deg (lift R e)
  · ext i
    simp only [Function.comp_apply, AlgHom.comp_apply, lift_ι_apply, AlgHom.id_apply]
    exact DirectSum.coeAlgHom_of (wordSpan R (ι R) deg) (deg i) _
  · intro i
    rw [lift_ι_apply]
    exact DirectSum.of_mem_summand _ _

/-- The grading of the free algebra induced by an assignment of generator degrees. -/
noncomputable instance instGradedAlgebraWordSpan (deg : I → Γ) :
    GradedAlgebra (wordSpan R (ι R) deg) :=
  (isInternal_wordSpan_ι deg).gradedAlgebra

/-- At each multidegree, the finitely many words span a finite module. -/
instance instFiniteWordSpanSingle (ν : I →₀ ℕ) :
    Module.Finite R (wordSpan R (ι R) (fun i : I => Finsupp.single i 1) ν) :=
  finite_wordSpan_single R (ι R) ν

end FreeAlgebra
