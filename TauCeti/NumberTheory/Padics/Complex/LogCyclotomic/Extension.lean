/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.LogCyclotomic.Basic
public import TauCeti.RepresentationTheory.Continuous.BanachRep.CharacterExtension

/-!
# The `log χ` extension of `ℚ_p` by `ℚ_p`

Let `K` be a field between `ℚ_p` and `PadicAlgCl p`, let `G_K = Gal(PadicAlgCl p / K)` and let
`χ : G_K → ℤ_pˣ` be the cyclotomic character. Composing with the `p`-adic logarithm of units
gives the continuous additive character `log χ : G_K → ℚ_p`
(`TauCeti.padicAlgClLogCyclotomicCharacter`). The associated extension
representation `E(log χ)` is `ℚ_p²` with `σ` acting by `[[1, log χ(σ)], [0, 1]]`, and it sits in
the conflation `0 → ℚ_p → E(log χ) → ℚ_p → 0` of Banach representations of `G_K` over `ℚ_p`
(`TauCeti.BanachRep.characterExtensionShortComplex_conflation`).

For `K` finite over `ℚ_p` this conflation does not split equivariantly, since `log χ` is not
trivial (`TauCeti.padicAlgClLogCyclotomicCharacter_ne_one`).

## Main results

* `TauCeti.not_nonempty_splitting_characterExtensionShortComplex_padicAlgClLogCyclotomicCharacter`:
  the conflation `0 → ℚ_p → E(log χ) → ℚ_p → 0` does not split for `K` finite over `ℚ_p`.

## References

* J.-M. Fontaine, *Presque `C_p`-représentations*, Documenta Mathematica, Extra Volume Kato
  (2003), 285–385, §1.2.
-/

public section

open CategoryTheory

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- **The `log χ` extension of `ℚ_p` by `ℚ_p` does not split** for `K` finite over `ℚ_p`: the
conflation `0 → ℚ_p → E(log χ) → ℚ_p → 0` of Banach representations of `G_K` has no splitting,
although it is a conflation of the strict exact structure
(`TauCeti.BanachRep.characterExtensionShortComplex_conflation`). -/
theorem not_nonempty_splitting_characterExtensionShortComplex_padicAlgClLogCyclotomicCharacter
    [FiniteDimensional ℚ_[p] K] :
    ¬Nonempty (BanachRep.characterExtensionShortComplex
      (padicAlgClLogCyclotomicCharacter p K)).Splitting :=
  (BanachRep.nonempty_splitting_characterExtensionShortComplex_iff _).not.mpr
    (padicAlgClLogCyclotomicCharacter_ne_one p K)

end TauCeti
