/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, jcguu95
-/
module

public import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Partial derivatives under variable renaming

Renaming commutes with a partial derivative when the fiber of the differentiated variable
is a singleton. Other fibers may contain several variables.
-/

public section

namespace MvPolynomial

variable {R σ τ : Type*} [CommSemiring R]

/-- Partial differentiation commutes with renaming when the selected fiber is a singleton. -/
theorem pderiv_rename_of_fiber {e : σ → τ} {i : σ}
    (he : ∀ j, e j = e i → j = i) (P : MvPolynomial σ R) :
    pderiv (e i) (rename e P) = rename e (pderiv i P) := by
  classical
  have heq : ∀ j, e j = e i ↔ i = j := by
    intro j
    exact ⟨fun h ↦ (he j h).symm, fun h ↦ congrArg e h.symm⟩
  have hx : ∀ j, pderiv (R := R) (e i) ((X ∘ e) j) = if i = j then 1 else 0 := by
    intro j
    simp only [Function.comp_apply, pderiv_X, Pi.single_apply, heq j]
  simpa only [rename_eq_aeval] using
    Derivation.map_aeval_eq_aeval_pderiv (pderiv (R := R) (e i)) hx P

end MvPolynomial
