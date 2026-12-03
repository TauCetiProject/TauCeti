/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.EtaleMassFormula.Main
public import TauCeti.NumberTheory.LocalField.MassFormula.Quadratic.Basic

/-!
# Checks: the étale mass in degree two in odd residue characteristic

Checks of Bhargava's mass formula for étale algebras in degree two over a nonarchimedean local
field `K` of odd residue characteristic, whose residue field has `q` elements, and over `ℚ_p` for
an odd prime `p`. Every value is computed from the explicit quadratic extensions of `K`,
independently of Serre's and Bhargava's mass formulas.

* `σ_K(2)` has exactly two members, `K(√ϖ)` and `K(√(u ϖ))` for a uniformizer `ϖ` and a
  nonsquare unit `u` (`TauCeti.encard_totallyRamifiedOfDegree_two`). Both are tamely ramified,
  so both have discriminant exponent `1`
  (`IntermediateField.discriminantExponent_eq_sub_one_iff`), and together they weigh `2 q⁻¹`.
  They are the quadratic subextensions of residue degree `1`, so this is the value
  `e · q ^ (-f (e - 1))` of the subfield count `TauCeti.tsum_inertiaDegree_eq` at
  `(f, e) = (1, 2)`; over `ℚ_p` it is `2 / p`.
* The only other quadratic subextension is the unramified quadratic extension `K_2`, of
  discriminant exponent `0`, so the quadratic subextensions weigh `1 + 2 q⁻¹`.
* A Galois set of size two is trivial or transitive, so the étale mass is
  `M_2(K) = (1 + (1 + 2 q⁻¹)) / 2! = 1 + q⁻¹`
  (`TauCeti.etaleMass_two_eq_tsum_finrank_eq_two`), the value of `TauCeti.etaleMass_two`.

The companion checks over `ℚ_2`, where the six ramified quadratic fields are wildly ramified, are
in `TauCeti.Examples.NumberTheory.LocalField.EtaleMassFormula.PadicTwo`.

## Main results

* `TauCeti.tsum_totallyRamifiedOfDegree_two_one_div_natCard_residueField_pow_discriminantExponent`:
  `∑_{L ∈ σ_K(2)} q ^ (-d(L)) = 2 / q` in odd residue characteristic.
* `TauCeti.tsum_finrank_eq_two_one_div_natCard_residueField_pow_discriminantExponent`:
  `∑_{[L : K] = 2} q ^ (-d(L)) = 1 + 2 / q` in odd residue characteristic.

## References

* M. Bhargava, *Mass formulae for extensions of local fields, and conjectures on the density of
  number field discriminants*, IMRN **2007**, rnm052, Thm. 1.1.
* J.-P. Serre, *A Course in Arithmetic*, Chapter II, §3, for the square classes of `ℚ_p`.
-/

public section
noncomputable section

open ValuativeRel
open scoped ENNReal

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **The ramified quadratic weight in odd residue characteristic**: the two members of `σ_K(2)`
are tamely ramified, of discriminant exponent `1`, so `∑_{L ∈ σ_K(2)} q ^ (-d(L)) = 2 / q`. -/
theorem tsum_totallyRamifiedOfDegree_two_one_div_natCard_residueField_pow_discriminantExponent
    (h2 : ¬ ringChar 𝓀[K] ∣ 2) :
    ∑' L : totallyRamifiedOfDegree K 2,
        1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ L.val.discriminantExponent =
      2 / (Nat.card 𝓀[K] : ℝ≥0∞) := by
  rw [tsum_congr fun L : totallyRamifiedOfDegree K 2 ↦ by
      rw [(IntermediateField.discriminantExponent_eq_sub_one_iff L.property).2 h2],
    ENNReal.tsum_set_const, encard_totallyRamifiedOfDegree_two h2]
  simp [ENNReal.div_eq_inv_mul, mul_comm]

/-- **The subfield count at `(f, e) = (1, 2)`**, from the fields: in odd residue characteristic
the quadratic subextensions of residue degree `1` weigh `2 · q ^ (-1)`, as
`TauCeti.tsum_inertiaDegree_eq` predicts. -/
example (h2 : ¬ ringChar 𝓀[K] ∣ 2) :
    ∑' L : {L : IntermediateField K (SeparableClosure K) //
        Module.finrank K L = 1 * 2 ∧ L.inertiaDegree = 1},
      1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ L.val.discriminantExponent =
      2 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (1 * (2 - 1)) := by
  -- Residue degree `1` is total ramification.
  let e : {L : IntermediateField K (SeparableClosure K) //
      Module.finrank K L = 1 * 2 ∧ L.inertiaDegree = 1} ≃ totallyRamifiedOfDegree K 2 :=
    Equiv.subtypeEquivRight fun L ↦ by
      rw [one_mul, mem_totallyRamifiedOfDegree_iff,
        IntermediateField.isTotallyRamified_iff_inertiaDegree_eq_one]
  have h :=
    tsum_totallyRamifiedOfDegree_two_one_div_natCard_residueField_pow_discriminantExponent h2
  rw [← e.tsum_eq] at h
  simpa [e] using h

/-- **The quadratic weight in odd residue characteristic**: the quadratic subextensions of
`SeparableClosure K` are the unramified `K_2`, of weight `1`, and the two members of `σ_K(2)`, so
`∑_{[L : K] = 2} q ^ (-d(L)) = 1 + 2 / q`. -/
theorem tsum_finrank_eq_two_one_div_natCard_residueField_pow_discriminantExponent
    (h2 : ¬ ringChar 𝓀[K] ∣ 2) :
    ∑' L : {L : IntermediateField K (SeparableClosure K) // Module.finrank K L = 2},
        1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ L.val.discriminantExponent =
      1 + 2 / (Nat.card 𝓀[K] : ℝ≥0∞) := by
  -- Read the subtype as the coercion of a set, so that the set can be rewritten.
  change ∑' L : ({L | Module.finrank K L = 2} :
    Set (IntermediateField K (SeparableClosure K))),
      1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^
        (L : IntermediateField K (SeparableClosure K)).discriminantExponent = _
  rw [setOf_finrank_eq_of_prime Nat.prime_two,
    tsum_insert (f := fun L : IntermediateField K (SeparableClosure K) ↦
      1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ L.discriminantExponent)
      (unramifiedExtension_notMem_totallyRamifiedOfDegree one_lt_two),
    IntermediateField.discriminantExponent_unramifiedExtension, pow_zero, div_one,
    tsum_totallyRamifiedOfDegree_two_one_div_natCard_residueField_pow_discriminantExponent h2]

/-- **Bhargava's mass formula in degree two in odd residue characteristic**, from the fields:
`M_2(K) = (1 + (1 + 2 / q)) / 2 = 1 + 1 / q`, the value of `TauCeti.etaleMass_two`. -/
example (h2 : ¬ ringChar 𝓀[K] ∣ 2) :
    etaleMass K 2 = 1 + 1 / (Nat.card 𝓀[K] : ℝ≥0∞) := by
  rw [etaleMass_two_eq_tsum_finrank_eq_two,
    tsum_finrank_eq_two_one_div_natCard_residueField_pow_discriminantExponent h2,
    ← add_assoc, one_add_one_eq_two, div_eq_mul_inv 2, ← mul_one_add, mul_comm,
    ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top, one_div]

section Padic

variable {p : ℕ} [Fact p.Prime]

/-- **The subfield count at `(f, e) = (1, 2)` over `ℚ_p`**, `p` odd: the two ramified quadratic
extensions `ℚ_p(√p)` and `ℚ_p(√(u p))` have discriminant exponent `1`, and weigh `2 / p`. -/
example (hp : p ≠ 2) :
    ∑' L : totallyRamifiedOfDegree ℚ_[p] 2,
      1 / (p : ℝ≥0∞) ^ L.val.discriminantExponent = 2 / p := by
  have h2 : ¬ ringChar 𝓀[ℚ_[p]] ∣ 2 := IsLocalRing.isUnit_natCast_iff_not_dvd.1
    (by exact_mod_cast _root_.Padic.isUnit_two_integerRing hp)
  simpa using
    TauCeti.tsum_totallyRamifiedOfDegree_two_one_div_natCard_residueField_pow_discriminantExponent
      h2

/-- **The quadratic weight over `ℚ_p`**, `p` odd, from the fields: the unramified quadratic
extension and the two ramified ones weigh `1 + 2 / p`. -/
example (hp : p ≠ 2) :
    ∑' L : {L : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p]) //
        Module.finrank ℚ_[p] L = 2},
      1 / (p : ℝ≥0∞) ^ L.val.discriminantExponent = 1 + 2 / p := by
  have h2 : ¬ ringChar 𝓀[ℚ_[p]] ∣ 2 := IsLocalRing.isUnit_natCast_iff_not_dvd.1
    (by exact_mod_cast _root_.Padic.isUnit_two_integerRing hp)
  simpa using TauCeti.tsum_finrank_eq_two_one_div_natCard_residueField_pow_discriminantExponent h2

end Padic

end TauCeti
