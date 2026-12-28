/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.TateTwist
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.UnitLog
public import TauCeti.RepresentationTheory.Continuous.BanachRep.CharacterExtension

import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.Padics.Complex.LogCyclotomic.Basic

/-!
# The `log χ` extension of `ℚ_p` by `ℚ_p`

Let `K` be a field between `ℚ_p` and `PadicAlgCl p`, let `G_K = Gal(PadicAlgCl p / K)` and let
`χ : G_K → ℤ_pˣ` be the cyclotomic character. Composing with the `p`-adic logarithm of units
gives the continuous additive character `log χ : G_K → ℚ_p`. The associated extension
representation `E(log χ)` is `ℚ_p²` with `σ` acting by `[[1, log χ(σ)], [0, 1]]`, and it sits in
the conflation `0 → ℚ_p → E(log χ) → ℚ_p → 0` of Banach representations of `G_K` over `ℚ_p`
(`TauCeti.BanachRep.characterExtensionShortComplex_conflation`).

For `K` finite over `ℚ_p` this conflation does not split equivariantly, since `log χ` is not
trivial: it is not even a coboundary in `ℂ_p`
(`PadicComplex.not_eventually_smul_sub_eq_padicUnitLog`).

## Main definitions

* `TauCeti.padicAlgClLogCyclotomicCharacter p K`: the continuous additive character
  `log χ : G_K → ℚ_p`.

## Main results

* `TauCeti.padicAlgClLogCyclotomicCharacter_ne_one`: `log χ` is not trivial on `G_K` for `K`
  finite over `ℚ_p`.
* `TauCeti.not_nonempty_splitting_characterExtensionShortComplex_padicAlgClLogCyclotomicCharacter`:
  the conflation `0 → ℚ_p → E(log χ) → ℚ_p → 0` does not split for `K` finite over `ℚ_p`.

## References

* J.-M. Fontaine, *Presque `C_p`-représentations*, Documenta Mathematica, Extra Volume Kato
  (2003), 285–385, §1.2.
-/

public section

open CategoryTheory Filter

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- **The character `log χ`** of `G_K = Gal(PadicAlgCl p / K)`: the `p`-adic logarithm of the
cyclotomic character, as a continuous homomorphism to `Multiplicative ℚ_p`. -/
noncomputable def padicAlgClLogCyclotomicCharacter :
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →ₜ* Multiplicative ℚ_[p] :=
  (padicUnitLogHom p).comp (padicAlgClContinuousCyclotomicCharacter p K)

/-- `log χ(σ)` is the unit logarithm of `χ(σ)`. -/
@[simp]
theorem padicAlgClLogCyclotomicCharacter_apply (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    (padicAlgClLogCyclotomicCharacter p K σ).toAdd =
      padicUnitLog p (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv) := by
  simp [padicAlgClLogCyclotomicCharacter]

/-- **`log χ` is not trivial on `G_K`** for `K` finite over `ℚ_p`. -/
theorem padicAlgClLogCyclotomicCharacter_ne_one [FiniteDimensional ℚ_[p] K] :
    padicAlgClLogCyclotomicCharacter p K ≠ 1 := by
  -- Otherwise `0 ∈ ℂ_p` would exhibit `log χ` as a coboundary on an open subgroup.
  intro h
  refine PadicComplex.not_eventually_smul_sub_eq_padicUnitLog (0 : ℂ_[p]) <| eventually_of_mem
    (AlgEquiv.range_restrictScalarsHom_mem_nhds_one ℚ_[p] K (PadicAlgCl p)) ?_
  rintro _ ⟨σ, rfl⟩
  have hσ : padicUnitLog p (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv) = 0 := by
    simpa [h] using (padicAlgClLogCyclotomicCharacter_apply p K σ).symm
  rw [AlgEquiv.restrictScalarsHom_apply, AlgEquiv.toRingEquiv_restrictScalars, hσ]
  simp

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
