/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Field
public import TauCeti.NumberTheory.NumberField.Cyclotomic.SubfieldSplitting

/-!
# Complete splitting of the theta-lift level primes

The level primes are chosen in the class `1` modulo `q₂(s)²`. In fact the congruence
modulo `q₂(s)` already forces complete splitting in any field embedded in the
cyclotomic field of order `q₁(s) d`, because `q₁(s) d` divides `q₂(s)`.

The splitting condition is the input for the residue degree and place count in
`New.Parameters.q_eq_of_modEq_one` of `lsernau/grh-lean` (`72fead1`,
`grh/src/New/Derivatives/Field/WeilData.lean`).
-/

public section

open NumberField Ideal Module IntermediateField

namespace TauCeti.OneSidedBound.Parameters

/-- A level prime splits completely in the host field. Only congruence modulo `q₂(s)`
is needed, rather than modulo its square. The host is supplied by its rational embedding
into the cyclotomic field of order `q₁(s) d`. -/
theorem ncard_primesOver_eq_finrank_of_level_modEq_one (P : Parameters) (s : ℕ)
    {E F : Type*} [Field E] [Field F] [CharZero E] [CharZero F]
    [IsCyclotomicExtension {P.q₁ s * P.d} ℚ F] (e : E →ₐ[ℚ] F)
    {p : ℕ} [Fact p.Prime] (hp : p ≡ 1 [MOD P.q₂ s]) :
    ((span {(p : ℤ)}).primesOver (𝓞 E)).ncard = finrank ℚ E :=
  e.ncard_primesOver_eq_finrank_of_modEq_one_cyclotomic (hp.of_dvd (P.q₁_mul_d_dvd_q₂ s))

/-- A prime congruent to one modulo `q₂(s)` has as many primes above it in the cyclotomic
host as the absolute degree of the host. -/
theorem ncard_primesOver_hostField_eq_finrank (P : Parameters) (s : ℕ)
    {p : ℕ} [Fact p.Prime] (hp : p ≡ 1 [MOD P.q₂ s]) :
    ((span {(p : ℤ)}).primesOver (𝓞 (P.hostField s))).ncard = finrank ℚ (P.hostField s) := by
  let n := P.q₁ s * P.d
  let ξ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hξ : IsPrimitiveRoot ξ n :=
    Complex.isPrimitiveRoot_exp n (Nat.mul_ne_zero (P.q₁_pos s).ne' P.prime_d.ne_zero)
  let : IsCyclotomicExtension {n} ℚ ℚ⟮ξ⟯ := hξ.intermediateField_adjoin_isCyclotomicExtension ℚ
  exact P.ncard_primesOver_eq_finrank_of_level_modEq_one s
    (IntermediateField.inclusion (P.hostField_le_cyclotomic s hξ)) hp

end TauCeti.OneSidedBound.Parameters
