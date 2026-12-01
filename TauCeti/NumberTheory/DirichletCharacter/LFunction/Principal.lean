/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# The principal Dirichlet L-function on the positive real axis

The finite Euler factors do not introduce zeros on the positive real axis, where the Riemann
zeta function is nonzero away from its simple pole. Thus a positive real zero of a Dirichlet
L-function, counted by meromorphic order, can only occur for a nonprincipal character.
-/

public section

open scoped ComplexOrder

namespace DirichletCharacter

/-- A Dirichlet character with a positive real zero is nonprincipal. The meromorphic order
formulation does not count the value assigned to the principal character at its pole. -/
theorem ne_one_of_meromorphicOrderAt_LFunction_pos_ofReal {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {β : ℝ} (hβ : 0 < β)
    (hz : 0 < meromorphicOrderAt χ.LFunction (β : ℂ)) : χ ≠ 1 := by
  rintro rfl
  obtain ⟨hz, hpole⟩ := (meromorphicOrderAt_LFunction_pos_iff (χ :=
    (1 : DirichletCharacter ℂ N))).mp hz
  have hβ₁ : β < 1 := by
    simpa using (1 : DirichletCharacter ℂ N).re_lt_one_of_LFunction_eq_zero hpole hz
  have hβc : (β : ℂ) ≠ 1 := by exact_mod_cast hβ₁.ne
  have hζ : riemannZeta (β : ℂ) ≠ 0 := (TauCeti.riemannZeta_lt_zero hβ hβ₁).ne
  apply hζ
  rw [← LFunction_modOne_eq (χ := 1)]
  apply (LFunction_changeLevel_eq_zero_iff (1 : DirichletCharacter ℂ 1) (one_dvd N)
    (by simpa using hβ.ne') (.inr hβc)).mp
  simpa only [map_one] using hz

end DirichletCharacter
