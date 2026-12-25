/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.Module.Submodule.Finite

/-!
# Finitely generated steps of a finite filtration

Let `F 0 ≤ F 1 ≤ ⋯ ≤ F n = V` be submodules of a finitely generated module `V` over a ring. The
steps `F j` need not be finitely generated, but they are if the subquotients `F (j + 1) / F j` are
projective: then `F j` is a direct summand of `F (j + 1)`.

## Main results

* `Submodule.finite_of_projective_subquotient`: if `F 0 ≤ ⋯ ≤ F n = V` has projective subquotients
  and `V` is finitely generated, every step is finitely generated.
-/

public section

/-- Let `V` be a finitely generated module over a ring and `F 0 ≤ F 1 ≤ ⋯ ≤ F n = V` submodules with
projective subquotients `F (j + 1) / F j`. Then every `F m` is finitely generated. -/
theorem Submodule.finite_of_projective_subquotient {R V : Type*} [Ring R] [AddCommGroup V]
    [Module R V] [Module.Finite R V] {n : ℕ} {F : Fin (n + 1) → Submodule R V}
    [∀ j : Fin n, Module.Projective R ((F j.succ).Subquotient (F j.castSucc))]
    (hF : ∀ j : Fin n, F j.castSucc ≤ F j.succ) (hn : F (Fin.last n) = ⊤) (m : Fin (n + 1)) :
    Module.Finite R (F m) := by
  induction m using Fin.reverseInduction with
  | last => exact .equiv (LinearEquiv.ofTop _ hn).symm
  | cast j ih =>
    -- `F j` is a direct summand of `F (j + 1)`, as the quotient is projective.
    obtain ⟨_, hW⟩ :=
      ((F j.castSucc).comap (F j.succ).subtype).isComplemented_of_projective_quotient
    have := Module.Finite.of_isCompl hW
    exact .equiv (Submodule.comapSubtypeEquivOfLe (hF j))
