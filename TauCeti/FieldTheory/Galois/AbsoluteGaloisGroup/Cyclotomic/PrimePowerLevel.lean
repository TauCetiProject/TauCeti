/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Exponent
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
import TauCeti.Data.ZMod.PrincipalUnits

/-!
# Lowering a prime-power level of the cyclotomic character

Let `K` be a field and `l` a natural number nonzero in `K`. The cyclotomic characters
`χ_{l ^ (a + 1)}` and `χ_l` of `G_K` are related by reduction modulo `l`
(`TauCeti.unitsMap_localModularCyclotomicCharacter`), and a unit of `ZMod (l ^ (a + 1))` that
is `1` modulo `l` has `l ^ a`-th power `1` (`ZMod.pow_eq_one_of_unitsMap_eq_one`). So if a
homomorphism `ψ` from `G_K` to a group whose exponent is prime to `l` is trivial on the kernel of
`χ_{l ^ (a + 1)}`, it is trivial on the kernel of `χ_l`: for `σ` with `χ_l(σ) = 1`, the element
`σ ^ (l ^ a)` lies in the kernel of `χ_{l ^ (a + 1)}`, so the order of `ψ(σ)` divides both
`l ^ a` and the exponent.

In Galois-theoretic terms, the fixed field of `ψ` lies in `K(ζ_l)` as soon as it lies in
`K(ζ_{l ^ (a + 1)})` and has degree prime to `l`. Over `ℚ`, where the Kronecker–Weber theorem
puts the field cut out by a character unramified outside `l` inside some `ℚ(ζ_{l ^ (a + 1)})`,
this shows that such a character with values of order prime to `l` is a character of
`Gal(ℚ(ζ_l)/ℚ)`.

## Main results

* `TauCeti.ker_localModularCyclotomicCharacter_le_ker_of_coprime_exponent`: a homomorphism to a
  group of exponent prime to `l` that is trivial on the kernel of `χ_{l ^ (a + 1)}` is trivial on
  the kernel of `χ_l`.
-/

public section

namespace TauCeti

variable {K : Type*} [Field K] {l a : ℕ} [NeZero (l : K)] [NeZero ((l ^ (a + 1) : ℕ) : K)]

/-- **Lowering the level from `l ^ (a + 1)` to `l`.** A homomorphism `ψ` from `G_K` to a group
whose exponent is prime to `l` and which is trivial on the kernel of the cyclotomic character
mod `l ^ (a + 1)` is trivial on the kernel of the cyclotomic character mod `l`. -/
theorem ker_localModularCyclotomicCharacter_le_ker_of_coprime_exponent {A : Type*} [Group A]
    {ψ : Field.absoluteGaloisGroup K →* A} (hA : (Monoid.exponent A).Coprime l)
    (hψ : (localModularCyclotomicCharacter K (l ^ (a + 1))).ker ≤ ψ.ker) :
    (localModularCyclotomicCharacter K l).ker ≤ ψ.ker := by
  intro σ hσ
  have hdvd : l ∣ l ^ (a + 1) := dvd_pow_self l a.succ_ne_zero
  -- `χ_{l ^ (a + 1)}(σ)` is `1` modulo `l`, so its `l ^ a`-th power is `1`.
  have hpow : localModularCyclotomicCharacter K (l ^ (a + 1)) (σ ^ l ^ a) = 1 := by
    rw [map_pow]
    refine ZMod.pow_eq_one_of_unitsMap_eq_one (h := hdvd) ?_
    rw [unitsMap_localModularCyclotomicCharacter]
    exact hσ
  have h1 : ψ σ ^ l ^ a = 1 := by
    rw [← map_pow]
    exact hψ hpow
  exact (pow_eq_one_iff_of_coprime (hA.pow_right a)).1 ⟨Monoid.pow_exponent_eq_one _, h1⟩

end TauCeti
