/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.HabiroRing
public import TauCeti.NumberTheory.NumberField.Unramified.LocalizationAway

/-!
# The Habiro ring of a number field

Let `K` be a number field with ring of integers `𝓞 K`, and let `Δ` be an integer divisible by the
discriminant of `K`. The ring `R = (𝓞 K)[1/Δ]` is étale over `ℤ`, so the arithmetic Habiro ring
`TauCeti.arithmeticHabiroRing R` is defined. This is the **Habiro ring of the number field** `K`
with `Δ` inverted: the ring of families of power series `f_m ∈ A_m(R)⟦q - ζ_m⟧`, for `m ≥ 1`, such
that for every prime `p` not dividing `Δ` and every `m` the re-expansion of `f_m` around `ζ_{pm}` is
the Frobenius twist of `f_{pm}` over the `p`-adic completion of `R`.

## Main definitions

* `NumberField.habiroRing R hΔ`: the Habiro ring of `K` with `Δ` inverted, for `hΔ : discr K ∣ Δ`
  and any localization `R` of `𝓞 K` away from `Δ`.

## Main results

* `NumberField.habiroRing_eq_arithmeticHabiroRing`: it is the arithmetic Habiro ring of `R`, so the
  components, extensionality and functoriality of `TauCeti.arithmeticHabiroRing` apply.
* `NumberField.mem_habiroRing_iff`: membership is the system of gluing equations at the primes that
  do not divide `Δ`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), §1.4, Definition 1.1, pp. 6–7.
-/

public section

open Ideal TauCeti TauCeti.DeltaRing

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {Δ : ℤ} (R : Type*) [CommRing R] [Algebra (𝓞 K) R]

/-- The **Habiro ring of the number field** `K` with `Δ` inverted, where `discr K ∣ Δ`: the
arithmetic Habiro ring of a localization `R` of `𝓞 K` away from `Δ`, which is étale over `ℤ`. -/
noncomputable def habiroRing (hΔ : discr K ∣ Δ) [IsLocalization.Away (algebraMap ℤ (𝓞 K) Δ) R] :
    Subring (TaylorProduct R) :=
  haveI := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
  arithmeticHabiroRing R

/-- The Habiro ring of a number field is the arithmetic Habiro ring of the étale `ℤ`-algebra
`R = (𝓞 K)[1/Δ]`. -/
theorem habiroRing_eq_arithmeticHabiroRing (hΔ : discr K ∣ Δ)
    [IsLocalization.Away (algebraMap ℤ (𝓞 K) Δ) R] :
    haveI := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
    habiroRing R hΔ = arithmeticHabiroRing R :=
  (rfl)

variable {R}

/-- **The gluing equations of the Habiro ring of a number field.** A family belongs to the Habiro
ring exactly when for every prime `p ∤ Δ` and every edge `m → n = p * m` the re-expansion of its
component of order `m` is the Frobenius twist of its component of order `n`, over the `p`-adic
completion of `R = (𝓞 K)[1/Δ]`. -/
theorem mem_habiroRing_iff (hΔ : discr K ∣ Δ) [IsLocalization.Away (algebraMap ℤ (𝓞 K) Δ) R]
    {f : TaylorProduct R} :
    haveI := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
    f ∈ habiroRing R hΔ ↔ ∀ (p : ℕ) [Fact p.Prime] ⦃m n : ℕ+⦄ (h : (n : ℕ) = p * m),
      ¬(p : ℤ) ∣ Δ →
      cyclotomicReexpand (AdicCompletion (span {(p : R)}) R) p h
          (TaylorProduct.map (algebraMap R _) f m) =
        TaylorProduct.map (isFrobeniusLift_id_int.completedEtaleFrobenius R)
          (TaylorProduct.map (algebraMap R (AdicCompletion (span {(p : R)}) R)) f) n :=
  haveI := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
  mem_arithmeticHabiroRing_iff_of_isUnit <| by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := R) (algebraMap ℤ (𝓞 K) Δ)

end NumberField
