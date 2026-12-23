/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# The congruence levels over `ℚ` and the congruence subgroups of `SL₂(ℤ)`

Over `ℚ`, the levels `K(N) ≤ K₁(N) ≤ K₀(N)` of `GL₂(𝔸_f)` attached to the ideal `(N)` of `ℤ`,
`N ≠ 0`, meet `SL₂(ℤ)` in the congruence subgroups `Γ(N) ≤ Γ₁(N) ≤ Γ₀(N)`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.map_algebraMap_mem_principalLevel_iff_mem_Gamma`:
  `K(N) ∩ SL₂(ℤ) = Γ(N)`.
* `IsDedekindDomain.FiniteAdeleRing.map_algebraMap_mem_level1_iff_mem_Gamma1`:
  `K₁(N) ∩ SL₂(ℤ) = Γ₁(N)`.
* `IsDedekindDomain.FiniteAdeleRing.map_algebraMap_mem_level0_iff_mem_Gamma0`:
  `K₀(N) ∩ SL₂(ℤ) = Γ₀(N)`.
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

open CongruenceSubgroup Matrix.GeneralLinearGroup
open scoped MatrixGroups

variable {N : ℕ} [NeZero N]

/-- **`K(N) ∩ SL₂(ℤ) = Γ(N)`**: an element of `SL₂(ℤ)` has its image in the principal level of
`(N) ⊆ ℤ` exactly when it lies in the principal congruence subgroup `Γ(N)`. -/
theorem map_algebraMap_mem_principalLevel_iff_mem_Gamma (γ : SL(2, ℤ)) :
    map (algebraMap ℤ (FiniteAdeleRing ℤ ℚ)) γ.toGL ∈
      principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)}) ↔ γ ∈ Gamma N := by
  rw [map_algebraMap_mem_principalLevel_iff (K := ℚ)
    (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)), mem_Gamma_iff_dvd]
  simp [Fin.forall_fin_two, Ideal.mem_span_singleton, and_assoc]

/-- **`K₁(N) ∩ SL₂(ℤ) = Γ₁(N)`**: an element of `SL₂(ℤ)` has its image in the level `K₁` of
`(N) ⊆ ℤ` exactly when it lies in `Γ₁(N)`. -/
theorem map_algebraMap_mem_level1_iff_mem_Gamma1 (γ : SL(2, ℤ)) :
    map (algebraMap ℤ (FiniteAdeleRing ℤ ℚ)) γ.toGL ∈ level1 ℚ (Ideal.span {(N : ℤ)}) ↔
      γ ∈ Gamma1 N := by
  rw [map_algebraMap_mem_level1_iff (K := ℚ)
    (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)), mem_Gamma1_iff_dvd_lowerRow]
  simp [Ideal.mem_span_singleton]

/-- **`K₀(N) ∩ SL₂(ℤ) = Γ₀(N)`**: an element of `SL₂(ℤ)` has its image in the level `K₀` of
`(N) ⊆ ℤ` exactly when it lies in `Γ₀(N)`. -/
theorem map_algebraMap_mem_level0_iff_mem_Gamma0 (γ : SL(2, ℤ)) :
    map (algebraMap ℤ (FiniteAdeleRing ℤ ℚ)) γ.toGL ∈ level0 ℚ (Ideal.span {(N : ℤ)}) ↔
      γ ∈ Gamma0 N := by
  rw [map_algebraMap_mem_level0_iff (K := ℚ)
    (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)), mem_Gamma0_iff_dvd]
  simp [Ideal.mem_span_singleton]

end IsDedekindDomain.FiniteAdeleRing
