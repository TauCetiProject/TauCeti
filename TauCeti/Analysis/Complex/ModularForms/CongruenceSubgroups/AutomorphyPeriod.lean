/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.AutomorphyDivisor

/-!
# Periods of the even automorphy divisor on modular curves

A shift by weight twice `m` adds a fixed divisor at every even weight exactly when
every elliptic order divides `m`. The weight-two test detects both possible orders.
In particular a shift by twelve always works, even on curves with elliptic points.
-/

public section

open MulAction UpperHalfPlane TauCeti TauCeti.RiemannSurface Subgroup.CompactifiedQuotient
open scoped MatrixGroups

namespace Subgroup

variable (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
  (ω : OneForm (H.map sl2zToPSL2R).CompactifiedQuotient)

/-- A weight shift preserves additivity of the divisor precisely when its half-weight
is divisible by the stabilizer order at each elliptic orbit. -/
theorem automorphyDivisor_add_forall_iff (m : ℕ) :
    (∀ n, automorphyDivisor ω (m + n) = automorphyDivisor ω m + automorphyDivisor ω n) ↔
      ∀ q ∈ (H.map sl2zToPSL2R).ellipticOrbits, cardStabilizerOnOrbit q ∣ m := by
  constructor
  · intro h q hq
    have he := DFunLike.congr_fun (h 1) (ofQuotient q)
    simp only [Finsupp.add_apply, automorphyDivisor_apply,
      Nat.cast_add, add_mul] at he
    rw [add_add_add_comm (↑m * ω.divisor _) ⌊_⌋, add_right_inj, ← add_mul, ← Nat.cast_add] at he
    simp only [floor_mul_orbifoldDefect_ofQuotient] at he
    rcases (H.mem_ellipticOrbits_map_sl2zToPSL2R_iff q).mp hq with h₂ | h₃
    · norm_num [h₂] at he ⊢
      omega
    · norm_num [h₃] at he ⊢
      omega
  · intro h n
    refine Finsupp.ext fun x ↦ ?_
    simp only [Finsupp.add_apply, automorphyDivisor_apply, Nat.cast_add, add_mul]
    rw [add_add_add_comm (↑m * ω.divisor x) ⌊_⌋]
    congr 1
    rw [← add_mul, ← Nat.cast_add]
    cases x with
    | ofCusp C => simp only [floor_mul_orbifoldDefect_ofCusp]; exact Nat.cast_add m n
    | ofQuotient q =>
      by_cases hq : q ∈ (H.map sl2zToPSL2R).ellipticOrbits
      · have hd := h q hq
        simp only [floor_mul_orbifoldDefect_ofQuotient]
        rcases (H.mem_ellipticOrbits_map_sl2zToPSL2R_iff q).mp hq with h₂ | h₃
        · norm_num [h₂] at hd ⊢
          omega
        · norm_num [h₃] at hd ⊢
          omega
      · simp [not_not.mp (mt (orbifoldDefect_ofQuotient_ne_zero_iff q).mp hq)]

/-- Shifting the weight by twelve introduces no rounding correction. -/
theorem automorphyDivisor_six_add (n : ℕ) :
    automorphyDivisor ω (6 + n) = automorphyDivisor ω 6 + automorphyDivisor ω n := by
  refine (H.automorphyDivisor_add_forall_iff ω 6).mpr ?_ n
  intro q hq
  rcases (H.mem_ellipticOrbits_map_sl2zToPSL2R_iff q).mp hq with h | h <;> rw [h] <;> decide

end Subgroup
