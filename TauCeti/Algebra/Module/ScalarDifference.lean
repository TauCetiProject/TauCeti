/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic

/-!
# Scalar differences acting on modules

The commutation equation `u + Φ • v = v + Γ • u` gives an equality of scalar differences.
When the actions on `v` have compatible slopes, the same equality annihilates `u - s • v`.

## Provenance

Adapted from `src/New/Congruences/Selmer/Untied.lean` of https://github.com/lsernau/grh-lean
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC):
`New.Selmer.sub_one_smul_eq_of_commute` and
`New.Selmer.IsTiedPrimes.frob_sub_one_smul_tie_eq_zero_of_selmerOnLine`.
-/

public section

namespace TauCeti

variable {A V : Type*} [Ring A] [AddCommGroup V] [Module A V]

/-- From the cocycle commutation identity `u + Φ • v = v + Γ • u`, deduce
`(Φ - 1) • v = (Γ - 1) • u`. -/
theorem sub_one_smul_eq_of_cocycle_comm {Φ Γ : A} {u v : V} (h : u + Φ • v = v + Γ • u) :
    (Φ - 1) • v = (Γ - 1) • u := by
  rw [sub_smul, sub_smul, one_smul, one_smul]
  exact sub_eq_sub_iff_add_eq_add.2 (by rw [add_comm _ u, h, add_comm])

/-- If `(Φ - 1) • u = (Γ - 1) • v`, `Γ • v = (1 + s * y) • v`, and either `s = 0` or
`Φ • v = (1 + y) • v`, then `(Φ - 1) • (u - s • v) = 0`. -/
theorem sub_one_smul_sub_smul_eq_zero {O : Type*} [CommSemiring O] [Algebra O A] [Module O V]
    [IsScalarTower O A V] {Φ Γ : A} {u v : V} {s y : O}
    (hrel : (Φ - 1) • u = (Γ - 1) • v) (hΓ : Γ • v = (1 + s * y) • v)
    (hΦ : s = 0 ∨ Φ • v = (1 + y) • v) :
    (Φ - 1) • (u - s • v) = 0 := by
  have hcomm : (Φ - 1) • u = (s * y) • v := by simp [hrel, hΓ, sub_smul, add_smul]
  have hslope : (s * y) • v = s • ((Φ - 1) • v) := by
    rcases hΦ with rfl | hΦ
    · simp
    · simp [hΦ, sub_smul, add_smul, mul_smul]
  rw [smul_sub, hcomm, smul_algebra_smul_comm, hslope, sub_self]


end TauCeti
