/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Twisted

/-!
# Examples for the twisted Heisenberg Fock module

These examples exercise the ordinary public import of the twisted Fock module: the lowest
creation-annihilation commutator, the action of `θ` on a lowest creation state, the vacuum
eigenvalue of `L₀`, and the rank-24 ground weight `3/2`.
-/

public section
noncomputable section

namespace TauCeti.TwistedHeisenberg

/-- The lowest positive and negative modes have commutator `1/2`. -/
example (r : ℕ) (i : Fin r) :
    modeT r i 1 * modeT r i (-1) - modeT r i (-1) * modeT r i 1 =
      (1 / 2 : ℂ) • LinearMap.id := by
  simpa using (modeT_comm r i i (k := 1) (l := -1) (by norm_num [Odd]))

/-- The involution negates a state created by the lowest negative mode. -/
example (r : ℕ) (i : Fin r) :
    thetaT r (modeT r i (-1) (vacT r)) = -modeT r i (-1) (vacT r) := by
  rw [thetaT_modeT, thetaT_vacT]

/-- The vacuum has the shifted ground eigenvalue `r/16`. -/
example (r : ℕ) : L0T r (vacT r) = ((r : ℂ) / 16) • vacT r :=
  L0T_vacT r

/-- At rank 24 the shifted ground eigenvalue is `3/2`. -/
example : L0T 24 (vacT 24) = (3 / 2 : ℂ) • vacT 24 := by
  rw [L0T_vacT]
  norm_num

end TauCeti.TwistedHeisenberg
