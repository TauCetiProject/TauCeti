/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.HabiroRing
public import TauCeti.NumberTheory.NumberField.Unramified.LocalizationAway
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# The Habiro ring of a number field

Let `K` be a number field with ring of integers `𝓞 K`, and let `Δ` be an integer divisible by the
discriminant of `K`. The ring `R = (𝓞 K)[1/Δ]` is étale over `ℤ`, so the arithmetic Habiro ring
`TauCeti.arithmeticHabiroRing R` is defined. This is the **Habiro ring of the number field** `K`
with `Δ` inverted: the ring of families of power series `f_m ∈ A_m(R)⟦q - ζ_m⟧`, for `m ≥ 1`, such
that for every prime `p` not dividing `Δ` and every `m` the re-expansion of `f_m` around `ζ_{pm}` is
the Frobenius twist of `f_{pm}` over the `p`-adic completion of `R`.

For `K = ℚ` the ring `R = ℤ[1/Δ]` is a localization of `ℤ`, and there is no Frobenius twist. Taylor
expansion at the roots `ζ_m` then identifies the completion of `R[q]` at all cyclotomic polynomials
with the Habiro ring (`NumberField.cycloCompletionEquivHabiroRingRat`).

## Main definitions

* `NumberField.habiroRing R hΔ`: the Habiro ring of `K` with `Δ` inverted, for `hΔ : discr K ∣ Δ`
  and any localization `R` of `𝓞 K` away from `Δ`.
* `NumberField.habiroRing.constAlgebra R A hΔ`: the `A`-algebra structure on the Habiro ring given
  by the constant families, for example for `A = ℤ[1/Δ]`.
* `NumberField.cycloCompletionEquivHabiroRingRat R hΔ`: for `K = ℚ`, the isomorphism from the
  completion of `R[q]` at all cyclotomic polynomials to the Habiro ring, by Taylor expansion.

## Main results

* `NumberField.habiroRing_eq_arithmeticHabiroRing`: it is the arithmetic Habiro ring of `R`, so the
  components, extensionality and functoriality of `TauCeti.arithmeticHabiroRing` apply.
* `NumberField.mem_habiroRing_iff`: membership is the system of gluing equations at the primes that
  do not divide `Δ`.
* `NumberField.mem_habiroRing_rat_iff_exists_taylorAt`: for `K = ℚ` the elements of the Habiro ring
  are the Taylor families of the elements of the completion of `R[q]`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), §1.4, Definition 1.1, pp. 6–7, and Proposition 5.3, p. 65.
-/

public section

open Ideal Polynomial TauCeti TauCeti.DeltaRing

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

namespace habiroRing

variable (R) (A : Type*) [CommRing A] [Algebra.IsEpi ℤ A] [Algebra A R] (hΔ : discr K ∣ Δ)
  [IsLocalization.Away (algebraMap ℤ (𝓞 K) Δ) R]

/-- The `A`-algebra structure on the Habiro ring of `K` given by the constant families, for a ring
`A` that is epi over `ℤ`, in particular for `A = ℤ[1/Δ]`. It is not an instance, as for `A = ℤ`
there is already the canonical `ℤ`-algebra structure. -/
@[implicit_reducible]
noncomputable def constAlgebra : Algebra A (habiroRing R hΔ) :=
  haveI := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
  letI := arithmeticHabiroRing.constAlgebra R A
  ((RingEquiv.subringCongr (habiroRing_eq_arithmeticHabiroRing R hΔ).symm : _ →+* _).comp
    (algebraMap A (arithmeticHabiroRing R))).toAlgebra

/-- The structure map of `constAlgebra` sends `a` to the constant family of the image of `a`. -/
@[simp]
theorem coe_algebraMap_constAlgebra (a : A) :
    letI := constAlgebra R A hΔ
    (algebraMap A (habiroRing R hΔ) a : TaylorProduct R) =
      algebraMap R _ (algebraMap A R a) := by
  have := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
  simp [RingHom.algebraMap_toAlgebra, RingEquiv.coe_subringCongr_apply]

end habiroRing

section Rat

variable (R : Type*) [CommRing R] [Algebra (𝓞 ℚ) R]

variable {R} in
/-- **The Habiro ring of `ℚ`.** For `R = ℤ[1/Δ]`, the localization of `𝓞 ℚ` away from `Δ`, a family
belongs to the Habiro ring of `ℚ` with `Δ` inverted exactly when it consists of the Taylor
expansions at the roots `ζ_m` of an element of the completion of `R[q]` at all cyclotomic
polynomials. -/
theorem mem_habiroRing_rat_iff_exists_taylorAt (hΔ : discr ℚ ∣ Δ)
    [IsLocalization.Away (algebraMap ℤ (𝓞 ℚ) Δ) R] {f : TaylorProduct R} :
    f ∈ habiroRing R hΔ ↔ ∃ x : CycloCompletion R {n | 0 < n},
      ∀ m : ℕ+, CycloCompletion.taylorAt m.pos _ (aeval_root_cyclotomic R R m) x = f m :=
  haveI := etale_localization_away_of_discr_dvd ℚ (𝓞 ℚ) hΔ (R := R)
  haveI := Rat.isEpi_int_of_isLocalization (.powers (algebraMap ℤ (𝓞 ℚ) Δ)) R
  mem_arithmeticHabiroRing_iff_exists_taylorAt

/-- **The Habiro ring of `ℚ` is a cyclotomic completion.** For `R = ℤ[1/Δ]`, the localization of
`𝓞 ℚ` away from `Δ`, Taylor expansion at the roots `ζ_m` is an isomorphism from the completion of
`R[q]` at all cyclotomic polynomials to the Habiro ring of `ℚ` with `Δ` inverted. -/
noncomputable def cycloCompletionEquivHabiroRingRat (hΔ : discr ℚ ∣ Δ)
    [IsLocalization.Away (algebraMap ℤ (𝓞 ℚ) Δ) R] :
    CycloCompletion R {n | 0 < n} ≃+* habiroRing R hΔ :=
  haveI := etale_localization_away_of_discr_dvd ℚ (𝓞 ℚ) hΔ (R := R)
  haveI := Rat.isEpi_int_of_isLocalization (.powers (algebraMap ℤ (𝓞 ℚ) Δ)) R
  arithmeticHabiroRing.cycloCompletionEquiv R

variable {R}

/-- The component of order `m` of the image of `x` is the Taylor expansion of `x` at `ζ_m`. -/
@[simp]
theorem coe_cycloCompletionEquivHabiroRingRat_apply (hΔ : discr ℚ ∣ Δ)
    [IsLocalization.Away (algebraMap ℤ (𝓞 ℚ) Δ) R] (x : CycloCompletion R {n | 0 < n}) (m : ℕ+) :
    (cycloCompletionEquivHabiroRingRat R hΔ x : TaylorProduct R) m =
      CycloCompletion.taylorAt m.pos _ (aeval_root_cyclotomic R R m) x :=
  haveI := etale_localization_away_of_discr_dvd ℚ (𝓞 ℚ) hΔ (R := R)
  haveI := Rat.isEpi_int_of_isLocalization (.powers (algebraMap ℤ (𝓞 ℚ) Δ)) R
  congr(($(arithmeticHabiroRing.cycloCompletionEquiv_apply x) : TaylorProduct R) m).trans
    (arithmeticHabiroRing.coe_ofCycloCompletion_apply x m)

/-- The Taylor expansions of the element of the completion that corresponds to `f` are the
components of `f`. -/
@[simp]
theorem taylorAt_cycloCompletionEquivHabiroRingRat_symm (hΔ : discr ℚ ∣ Δ)
    [IsLocalization.Away (algebraMap ℤ (𝓞 ℚ) Δ) R] (f : habiroRing R hΔ) (m : ℕ+) :
    CycloCompletion.taylorAt (S := {n | 0 < n}) m.pos _ (aeval_root_cyclotomic R R m)
      ((cycloCompletionEquivHabiroRingRat R hΔ).symm f) = (f : TaylorProduct R) m := by
  rw [← coe_cycloCompletionEquivHabiroRingRat_apply hΔ, RingEquiv.apply_symm_apply]

end Rat

end NumberField
