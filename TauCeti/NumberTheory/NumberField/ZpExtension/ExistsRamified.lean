/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.ZpExtension.Unramified
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Unramified

/-!
# A ramified prime in a ℤₚ-extension

A `ℤ_p`-extension is infinite and abelian, so the finiteness theorem for extensions with
trivial finite inertia forces a finite prime to ramify. Unramifiedness away from `p` then
locates this prime above `p`.

## References

* R. Sharifi, *Iwasawa theory*, Proposition 3.1.9.
* The contradiction by finiteness follows `MvZpExtension.exists_inertiaSubgroup_ne_bot_of_hcf`
  in `acmepjz/lean-iwasawa` (commit `07c82683ec20b663a8dfabe59a0c64450c289a32`).
-/

public section

open NumberField IsDedekindDomain

namespace TauCeti.ZpExtension

/-- Some prime above `p` has nontrivial inertia in a `ℤ_p`-extension of a number field. -/
theorem exists_inertia_ne_bot {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [NumberField K]
    [Field L] [Algebra K L] (E : ZpExtension p K L) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ (p : 𝓞 K) ∈ Q.under (𝓞 K) ∧ Q.inertia Gal(L/K) ≠ ⊥ := by
  have := E.isAbelianGalois
  by_contra! h
  apply E.not_finiteDimensional
  apply ClassFieldTheory.finiteDimensional_of_forall_inertia_eq_bot
  intro Q hQ
  by_cases hp : (p : 𝓞 K) ∈ Q.under (𝓞 K)
  · exact h Q hQ hp
  · have hmax := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := 𝓞 K) Q
    let v : HeightOneSpectrum (𝓞 K) := ⟨_, hmax.isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField hmax (RingOfIntegers.not_isField K)⟩
    exact E.inertia_eq_bot_of_natCast_notMem (v := v) hp Q rfl

end TauCeti.ZpExtension
