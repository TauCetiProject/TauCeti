/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup
import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Integral
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# The congruence groups at the levels `K₀(N)` and `K₁(N)`

For `N ≥ 1` the rational intersections `GL₂(ℚ)^+ ∩ K₀(N)` and `GL₂(ℚ)^+ ∩ K₁(N)`, that is, the
groups `Γ_{1,U}` (`TauCeti.AdelicExamples.GL2.componentGroup`) for `U = K₀(N)` and `U = K₁(N)`, are
the congruence subgroups `Γ₀(N)` and `Γ₁(N)` of `SL₂(ℤ)`. The principal level `K(N)` is treated in
`TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.PrincipalLevel`.

## Main results

* `TauCeti.AdelicExamples.GL2.componentGroup_level0`: `Γ_{1,K₀(N)} = Γ₀(N)`.
* `TauCeti.AdelicExamples.GL2.componentGroup_level1`: `Γ_{1,K₁(N)} = Γ₁(N)`.
-/

public section

open CongruenceSubgroup IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
open scoped MatrixGroups

namespace TauCeti

namespace AdelicExamples.GL2

variable (N : ℕ) [NeZero N]

/-- **The rational intersection of `K₀(N)` is `Γ₀(N)`**: `Γ_{1,K₀(N)}` is the image in `GL₂(ℚ)` of
the congruence subgroup `Γ₀(N)` of `SL₂(ℤ)`. -/
theorem componentGroup_level0 :
    componentGroup (level0 ℚ (Ideal.span {(N : ℤ)})) 1 =
      (Gamma0 N).map (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ) :=
  componentGroup_one_eq_map (level0_top (R := ℤ) ℚ ▸ level0_mono ℚ le_top) fun δ ↦ by
    rw [map_algebraMap_mem_level0_iff (by simp [NeZero.ne N]), mem_Gamma0_iff_dvd]
    simp [Ideal.mem_span_singleton]

/-- **The rational intersection of `K₁(N)` is `Γ₁(N)`**: `Γ_{1,K₁(N)}` is the image in `GL₂(ℚ)` of
the congruence subgroup `Γ₁(N)` of `SL₂(ℤ)`. -/
theorem componentGroup_level1 :
    componentGroup (level1 ℚ (Ideal.span {(N : ℤ)})) 1 =
      (Gamma1 N).map (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ) :=
  componentGroup_one_eq_map (level1_top (R := ℤ) ℚ ▸ level1_mono ℚ le_top) fun δ ↦ by
    rw [map_algebraMap_mem_level1_iff (by simp [NeZero.ne N]), mem_Gamma1_iff_dvd_lowerRow]
    simp [Ideal.mem_span_singleton]

end AdelicExamples.GL2

end TauCeti
