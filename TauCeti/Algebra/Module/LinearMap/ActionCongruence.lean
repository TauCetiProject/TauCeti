/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Ring.Action.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Bounded-denominator congruence transfer for semilinear endomorphisms

Elementary congruence transfer identities for a `φ`-semilinear endomorphism `ψ : M →ₛₗ[φ] M`
over a commutative ring `B`, together with the `MulSemiringAction` specialization on an arbitrary
`B`-submodule `P`:

* `LinearMap.sq_smul_map_sub_eq`: exact displacement identity
  `E ^ 2 • (ψ x - x) = v • (E • (ψ s - s) - (φ E - E) • s)` when `E = φ E * v` and `E • x = s`.
* `LinearMap.sq_smul_map_sub_mem`: if `φ E ∣ E`, `E • x = s`, and both `ψ s - s` and
  `(φ E - E) • s` lie in a `B`-submodule `P`, then `E ^ 2 • (ψ x - x) ∈ P`.
* `LinearMap.pow_two_mul_smul_map_sub_mem`: power-denominator transfer—if `φ E ∣ E`,
  `E ^ m • x = s`, `ψ s - s ∈ P`, and `(φ E - E) • s ∈ P`, then `E ^ (2 * m) • (ψ x - x) ∈ P`.
* `TauCeti.pow_two_mul_smul_sub_mem`: `MulSemiringAction` specialization of
  `LinearMap.pow_two_mul_smul_map_sub_mem` for an arbitrary `B`-submodule `P`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/FrameTheorem.lean`
(`New.Lift.KummerChart.JumpLattice.pow_smul_gal_sub_mem_span_of_dvd`).
-/

public section

namespace LinearMap

variable {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]

/-- Exact displacement identity for a `φ`-semilinear endomorphism `ψ : M →ₛₗ[φ] M` on an element
`x : M` with bounded denominator `E • x = s` when `E = φ E * v`. -/
theorem sq_smul_map_sub_eq {φ : B →+* B} (ψ : M →ₛₗ[φ] M) {E v : B} {x s : M}
    (hv : E = φ E * v) (hx : E • x = s) :
    E ^ 2 • (ψ x - x) = v • (E • (ψ s - s) - (φ E - E) • s) := by
  have h1 : E ^ 2 • ψ x = v • (E • ψ s) := by
    have hE2 : E ^ 2 = v * E * φ E := by linear_combination E * hv
    calc E ^ 2 • ψ x = (v * E) • (φ E • ψ x) := by rw [hE2, mul_smul]
      _ = v • (E • ψ (E • x)) := by rw [mul_smul, ψ.map_smulₛₗ]
      _ = v • (E • ψ s) := by rw [hx]
  have h2 : E ^ 2 • x = v • (φ E • s) := by
    calc E ^ 2 • x = E • (E • x) := by rw [sq, mul_smul]
      _ = (v * φ E) • s := by rw [hx, mul_comm v (φ E), ← hv]
      _ = v • (φ E • s) := mul_smul v (φ E) s
  calc E ^ 2 • (ψ x - x) = E ^ 2 • ψ x - E ^ 2 • x := smul_sub _ _ _
    _ = v • (E • ψ s) - v • (φ E • s) := by rw [h1, h2]
    _ = v • (E • (ψ s - s) - (φ E - E) • s) := by module

/-- If `ψ : M →ₛₗ[φ] M` is `φ`-semilinear, `φ E ∣ E`, `E • x = s`, and both `ψ s - s` and
`(φ E - E) • s` lie in a `B`-submodule `P`, then `E ^ 2 • (ψ x - x) ∈ P`. -/
theorem sq_smul_map_sub_mem {φ : B →+* B} (ψ : M →ₛₗ[φ] M) {P : Submodule B M} {E : B} {x s : M}
    (hE : φ E ∣ E) (hx : E • x = s) (hs : ψ s - s ∈ P) (hEs : (φ E - E) • s ∈ P) :
    E ^ 2 • (ψ x - x) ∈ P := by
  obtain ⟨v, hv⟩ := hE
  rw [ψ.sq_smul_map_sub_eq hv hx]
  exact P.smul_mem v (P.sub_mem (P.smul_mem E hs) hEs)

/-- Power-denominator congruence transfer for an arbitrary `B`-submodule `P`: if `φ E ∣ E`,
`E ^ m • x = s`, `ψ s - s ∈ P`, and `(φ E - E) • s ∈ P`, then `E ^ (2 * m) • (ψ x - x) ∈ P`. -/
theorem pow_two_mul_smul_map_sub_mem {φ : B →+* B} (ψ : M →ₛₗ[φ] M) {P : Submodule B M} {E : B}
    {m : ℕ} {x s : M} (hE : φ E ∣ E) (hx : E ^ m • x = s) (hs : ψ s - s ∈ P)
    (hEs : (φ E - E) • s ∈ P) :
    E ^ (2 * m) • (ψ x - x) ∈ P := by
  have hEm : φ (E ^ m) ∣ E ^ m := map_pow φ E m ▸ pow_dvd_pow_of_dvd hE m
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (φ E) E m
  have hEms : (φ (E ^ m) - E ^ m) • s ∈ P := by
    rw [map_pow, hc, mul_comm, mul_smul]
    exact P.smul_mem c hEs
  rw [mul_comm, pow_mul]
  exact ψ.sq_smul_map_sub_mem hEm hx hs hEms

end LinearMap

namespace TauCeti

/-- `MulSemiringAction` version of `LinearMap.pow_two_mul_smul_map_sub_mem` for an arbitrary
`B`-submodule `P`. -/
theorem pow_two_mul_smul_sub_mem {G B M : Type*} [Monoid G] [CommRing B] [MulSemiringAction G B]
    [AddCommGroup M] [Module B M] [DistribMulAction G M] [SMulDistribClass G B M] (g : G)
    {P : Submodule B M} {E : B} {m : ℕ} {x s : M} (hE : g • E ∣ E) (hx : E ^ m • x = s)
    (hs : g • s - s ∈ P) (hEs : (g • E - E) • s ∈ P) :
    E ^ (2 * m) • (g • x - x) ∈ P :=
  LinearMap.pow_two_mul_smul_map_sub_mem (φ := MulSemiringAction.toRingHom G B g)
    { toFun := (g • ·), map_add' := smul_add g, map_smul' := smul_distrib_smul g }
    hE hx hs hEs

end TauCeti
