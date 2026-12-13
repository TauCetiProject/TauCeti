/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Units.Haar.Basic
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded

/-!
# The normalized Haar measure of the higher unit groups

Let `K` be a nonarchimedean local field whose residue field has `q` elements, and let
`d^×x = TauCeti.unitsHaar K` be the Haar measure on `Kˣ` giving the units `𝒪[K]ˣ = U(K,0)` mass
one. Each step `U(K,n)` of the unit filtration is an open subgroup of the compact group `U(K,0)`,
so its cosets partition `U(K,0)` into `[U(K,0) : U(K,n)]` pieces of equal mass, and
`d^×x(U(K,n)) = [U(K,0) : U(K,n)]⁻¹`. The index of `U(K,n+1)` in `U(K,0)` is `(q - 1) q ^ n`,
so `d^×x(U(K,n+1)) = ((q - 1) q ^ n)⁻¹`; for instance `d^×x(1 + 4ℤ₂) = 1/2`.

## Main results

* `TauCeti.unitsHaar_unitFiltration`: `d^×x(U(K,n)) = [U(K,0) : U(K,n)]⁻¹`.
* `TauCeti.unitsHaar_unitFiltration_succ`: `d^×x(U(K,n+1)) = ((q - 1) q ^ n)⁻¹`.
-/

public section

open MeasureTheory Measure ValuativeRel
open scoped ENNReal

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- **The mass of `U(K,n)`.** The normalized Haar measure `d^×x` on `Kˣ`, which gives
`U(K,0) = 𝒪[K]ˣ` mass one, gives the `n`-th step of the unit filtration the mass
`[U(K,0) : U(K,n)]⁻¹`. -/
theorem unitsHaar_unitFiltration (n : ℕ) :
    unitsHaar K (unitFiltration K n) =
      ((unitFiltration K n).relIndex (unitFiltration K 0) : ℝ≥0∞)⁻¹ := by
  have h := Subgroup.measure_inf_eq_inv_relIndex (isCompact_unitFiltration 0)
    (isOpen_unitFiltration n) (unitsHaar K) (unitsHaar_unitFiltration_zero K)
  rwa [inf_eq_left.mpr (unitFiltration_antitone (Nat.zero_le n))] at h

/-- **The mass of `U(K,n+1)`.** If the residue field of `K` has `q` elements, the normalized Haar
measure `d^×x` on `Kˣ` gives `U(K,n+1) = 1 + 𝔪^(n+1)` the mass `((q - 1) q ^ n)⁻¹`. -/
theorem unitsHaar_unitFiltration_succ (n : ℕ) :
    unitsHaar K (unitFiltration K (n + 1)) =
      (((Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [unitsHaar_unitFiltration, relIndex_unitFiltration_succ_zero]

end TauCeti
