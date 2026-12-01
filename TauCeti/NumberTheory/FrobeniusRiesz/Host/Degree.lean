/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.Quadratic.Degree
import TauCeti.NumberTheory.FundamentalDiscriminant
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield

/-!
# Degrees of dyadic host fields

A dyadic host field is a compositum `ℚ_n · M · ℚ(√D₁) · ℚ(√D₂)` of the real dyadic
cyclotomic layer `ℚ_n = ℚ(ζ + ζ⁻¹)` at level `2 ^ (n + 2)`, a base subfield `M` of a
cyclotomic field, and two quadratic fields, the second imaginary. Adjoining the two quadratic
fields, whose conductors are coprime to each other and to the lcm of the base and dyadic
levels, multiplies the degree by four; the base and dyadic levels need not be coprime. The
resulting field is CM, so its maximal real subfield has twice the degree of the
base-and-dyadic compositum. This gives the number of archimedean places and its dyadic
divisibility without needing the exact conductor of the host. The cyclic hosts
`E_n(ψ, {q, d})` of the Frobenius-restricted Riesz sums roadmap are a special case.

For the cyclic host setup, see Levent Alpöge's `UpperTheory.Top.IsChiField` in
`Development/AutomorphicArithmetic/CharacterBoxes/ExistsPageN.lean`.
-/

public section

open IntermediateField Module NumberField
open TauCeti.Cyclotomic

namespace TauCeti

/-- For the dyadic host field obtained from a base subfield of `ℚ(ζ_f)`, the real dyadic layer
at level `2 ^ (n + 2)` and two auxiliary quadratic fields (the second imaginary), the real
degree is twice the degree before adjoining the auxiliary fields. The base and dyadic
levels need not be coprime to one another. -/
theorem finrank_maximalRealSubfield_dyadicHost {f : ℕ}
    {M : IntermediateField ℚ ℂ} (hM : M ≤ complexField f) {n : ℕ}
    {D₁ D₂ : ℤ} (hD₁ : D₁.IsFundamentalDiscr) (hD₂ : D₂.IsFundamentalDiscr)
    (h₁ : D₁ ≠ 1) (h₂ : D₂ < 0)
    (hcop : (Nat.lcm (2 ^ (n + 2)) f).Coprime (D₁.natAbs * D₂.natAbs))
    (hcop' : D₁.natAbs.Coprime D₂.natAbs) {x y ζ : ℂ}
    (hx : x ^ 2 = (D₁ : ℂ)) (hy : y ^ 2 = (D₂ : ℂ)) (hζ : IsPrimitiveRoot ζ (2 ^ (n + 2))) :
    let B := ℚ⟮ζ + ζ⁻¹⟯ ⊔ M
    finrank ℚ (maximalRealSubfield ↥(B ⊔ ℚ⟮x⟯ ⊔ ℚ⟮y⟯)) = 2 * finrank ℚ B := by
  let m := Nat.lcm (2 ^ (n + 2)) f
  have : NeZero f := ⟨fun hf ↦ by
    have hcop₀ : Nat.Coprime 0 D₂.natAbs := by
      simpa [hf] using (Nat.coprime_mul_iff_right.mp hcop).2
    have heq := hD₂.natAbs_eq_one_iff.mp ((Nat.coprime_zero_left _).mp hcop₀)
    omega⟩
  have : NeZero m := ⟨Nat.lcm_ne_zero (by positivity) (NeZero.ne f)⟩
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  apply Multiquadratic.finrank_maximalRealSubfield_adjoin_two_quadratic
    (m := m) _ hD₁ hD₂ h₁ h₂ hcop hcop' hx hy
  refine sup_le ?_ (hM.trans (_root_.IntermediateField.isCyclotomicExtension_le_of_dvd
    ℚ ℂ f m (complexField f) (complexField m) (Nat.dvd_lcm_right _ _)))
  refine (adjoin_simple_le_iff.mpr ?_ : ℚ⟮ζ + ζ⁻¹⟯ ≤ ℚ⟮ζ⟯).trans
    (_root_.IntermediateField.isCyclotomicExtension_le_of_dvd
      ℚ ℂ (2 ^ (n + 2)) m ℚ⟮ζ⟯ (complexField m) (Nat.dvd_lcm_left _ _))
  exact add_mem (mem_adjoin_simple_self ℚ ζ) (inv_mem (mem_adjoin_simple_self ℚ ζ))

/-- The real degree of the dyadic host field is divisible by `2 ^ (n + 1)`. In particular it is
a multiple of four at every positive layer. -/
theorem two_pow_dvd_finrank_maximalRealSubfield_dyadicHost {f : ℕ}
    {M : IntermediateField ℚ ℂ} (hM : M ≤ complexField f) {n : ℕ}
    {D₁ D₂ : ℤ} (hD₁ : D₁.IsFundamentalDiscr) (hD₂ : D₂.IsFundamentalDiscr)
    (h₁ : D₁ ≠ 1) (h₂ : D₂ < 0)
    (hcop : (Nat.lcm (2 ^ (n + 2)) f).Coprime (D₁.natAbs * D₂.natAbs))
    (hcop' : D₁.natAbs.Coprime D₂.natAbs) {x y ζ : ℂ}
    (hx : x ^ 2 = (D₁ : ℂ)) (hy : y ^ 2 = (D₂ : ℂ)) (hζ : IsPrimitiveRoot ζ (2 ^ (n + 2))) :
    2 ^ (n + 1) ∣ finrank ℚ (maximalRealSubfield ↥(ℚ⟮ζ + ζ⁻¹⟯ ⊔ M ⊔ ℚ⟮x⟯ ⊔ ℚ⟮y⟯)) := by
  rw [finrank_maximalRealSubfield_dyadicHost hM hD₁ hD₂ h₁ h₂ hcop hcop' hx hy hζ,
    pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
  have hlevel : 2 < 2 ^ (n + 2) := by
    rw [pow_add]
    have : 0 < 2 ^ n := by positivity
    omega
  have hdeg := hζ.finrank_adjoin_add_inv_rat hlevel
  rw [Nat.totient_prime_pow_succ Nat.prime_two] at hdeg
  simp only [Nat.reduceSub, mul_one, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)] at hdeg
  rw [← hdeg]
  exact finrank_dvd_of_le_right le_sup_left

end TauCeti
