/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.LocalProperties.Projective

/-!
# Rings of integers are étale over `ℤ` away from the discriminant

Let `K` be a number field with ring of integers `𝒪` and let `Δ` be an integer such that every
rational prime dividing `NumberField.discr K` divides `Δ`. Then every localization `R` of `𝒪`
away from `Δ` is étale over `ℤ`. For instance, `𝒪[1/Δ]` is étale over `ℤ` whenever
`discr K ∣ Δ`. Over `ℤ[1/Δ]` the same ring is étale, and for `Δ ≠ 0` it has rank `[K : ℚ]`.

Primes dividing `Δ` are units in `R`, so the fibres of `ℤ → R` over them are empty, while every
prime of `𝒪` not containing `Δ` is unramified over `ℤ` by the discriminant criterion
`NumberField.not_dvd_discr_iff_forall_mem`. Only the radical of `discr K` matters, and `Δ = 0` is
allowed (then `R` is the zero ring).

The hypothesis on `Δ` is also necessary. If a rational prime `p` divides `discr K` but not `Δ`,
then some prime of `𝒪` over `p` is ramified, and it survives in `R` because `p` and `Δ` are
coprime. So `R` is formally unramified, or étale, over `ℤ` exactly when every prime factor of
`discr K` divides `Δ`. For instance `ℤ[i]` itself is not étale over `ℤ`, while `ℤ[i][1/2]` is.

These rings `𝒪[1/Δ]` are the coefficient rings of the Habiro ring of a number field.

## Main results

* `NumberField.isUnramifiedAt_of_notMem_of_prime_dvd`: a prime of `𝒪` not containing `Δ` is
  unramified over `ℤ` when every prime factor of `discr K` divides `Δ`.
* `NumberField.formallyUnramified_localization_away_of_prime_dvd`: a localization of `𝒪` away
  from `Δ` is formally unramified over `ℤ` under the same hypothesis.
* `NumberField.etale_localization_away_of_prime_dvd`: under the same hypothesis it is étale.
* `NumberField.etale_localization_away_of_discr_dvd`: it is étale when `discr K ∣ Δ`.
* `NumberField.formallyUnramified_localization_away_iff`,
  `NumberField.etale_localization_away_iff`: conversely, it is formally unramified, or étale, over
  `ℤ` only if every prime factor of `discr K` divides `Δ`.
* `NumberField.etale_localizationLocalization_of_prime_dvd`,
  `NumberField.etale_localizationLocalization_of_discr_dvd`: under the same hypotheses it is étale
  over any localization `A` of `ℤ` away from `Δ`.
* `NumberField.etale_localizationLocalization_iff`: the same criterion over `A`.
* `NumberField.finite_localizationLocalization`: it is a finite module over `A`.
* `NumberField.finrank_localizationLocalization`: for `Δ ≠ 0` its rank over `A` is `[K : ℚ]`.

## References

* Stavros Garoufalidis, Peter Scholze, Campbell Wheeler and Don Zagier,
  *The Habiro ring of a number field*, arXiv:2412.04241v2, §1.4, Definition 1.1.
* Ferdinand Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, §2.2,
  Corollary 2.13.
-/

public section

namespace NumberField

variable {K 𝒪 R : Type*} [Field K] [NumberField K] [CommRing 𝒪] [Algebra 𝒪 K]
  [IsIntegralClosure 𝒪 ℤ K] [CommRing R] [Algebra 𝒪 R] [Algebra ℤ R]

variable (K 𝒪) in
/-- A prime of `𝒪` that does not contain the integer `Δ` is unramified over `ℤ`, provided every
rational prime dividing `discr K` divides `Δ`. -/
theorem isUnramifiedAt_of_notMem_of_prime_dvd {Δ : ℤ}
    (hΔ : ∀ p : ℤ, Prime p → p ∣ discr K → p ∣ Δ) (q : Ideal 𝒪) [q.IsPrime]
    (hq : algebraMap ℤ 𝒪 Δ ∉ q) : Algebra.IsUnramifiedAt ℤ q := by
  have := (IsIntegralClosure.algebraMap_injective 𝒪 ℤ K).isDomain
  have := IsIntegralClosure.isIntegral_algebra ℤ (A := 𝒪) K
  have := CharZero.of_module (R := 𝒪) K
  rcases eq_or_ne q ⊥ with rfl | hq₀
  · exact Algebra.isUnramifiedAt_bot
  -- `q` lies over a nonzero prime `(p)` of `ℤ`, and `p ∤ discr K` since `p ∤ Δ`.
  have hu : q.under ℤ ≠ ⊥ := Ideal.under_ne_bot ℤ hq₀
  set p := Submodule.IsPrincipal.generator (q.under ℤ)
  have hp : Prime p := Submodule.IsPrincipal.prime_generator_of_isPrime _ hu
  have hpq : algebraMap ℤ 𝒪 p ∈ q := Submodule.IsPrincipal.generator_mem (q.under ℤ)
  have hpd : ¬ p ∣ discr K := fun h ↦ hq <| by
    obtain ⟨c, hc⟩ := hΔ p hp h
    rw [hc, map_mul]
    exact q.mul_mem_right _ hpq
  exact (not_dvd_discr_iff_forall_mem K 𝒪 hp).mp hpd q inferInstance hpq

variable (K 𝒪) in
/-- **A ring of integers is formally unramified over `ℤ` away from its discriminant.** If every
rational prime dividing `discr K` divides `Δ`, then every localization of `𝒪` away from `Δ` is
formally unramified over `ℤ`. -/
theorem formallyUnramified_localization_away_of_prime_dvd {Δ : ℤ}
    (hΔ : ∀ p : ℤ, Prime p → p ∣ discr K → p ∣ Δ) [IsLocalization.Away (algebraMap ℤ 𝒪 Δ) R] :
    Algebra.FormallyUnramified ℤ R := by
  -- There is only one `ℤ`-algebra structure on `R`; use the canonical one.
  obtain rfl : ‹Algebra ℤ R› = Ring.toIntAlgebra R := Subsingleton.elim _ _
  have : Algebra.FormallyUnramified ℤ (Localization.Away (algebraMap ℤ 𝒪 Δ)) :=
    Algebra.basicOpen_subset_unramifiedLocus_iff.mp fun q hq ↦
      isUnramifiedAt_of_notMem_of_prime_dvd K 𝒪 hΔ q.asIdeal hq
  exact .of_equiv ((IsLocalization.algEquiv (.powers (algebraMap ℤ 𝒪 Δ))
    (Localization.Away (algebraMap ℤ 𝒪 Δ)) R).restrictScalars ℤ)

variable (K 𝒪) in
/-- **The unramified criterion away from `Δ`.** A localization of `𝒪` away from `Δ` is formally
unramified over `ℤ` if and only if every rational prime dividing `discr K` divides `Δ`. -/
theorem formallyUnramified_localization_away_iff {Δ : ℤ}
    [IsLocalization.Away (algebraMap ℤ 𝒪 Δ) R] :
    Algebra.FormallyUnramified ℤ R ↔ ∀ p : ℤ, Prime p → p ∣ discr K → p ∣ Δ := by
  refine ⟨fun _ p hp hpd ↦ ?_, fun hΔ ↦ formallyUnramified_localization_away_of_prime_dvd K 𝒪 hΔ⟩
  -- There is only one `ℤ`-algebra structure on `R`; use the canonical one.
  obtain rfl : ‹Algebra ℤ R› = Ring.toIntAlgebra R := Subsingleton.elim _ _
  have : Algebra.FormallyUnramified ℤ (Localization.Away (algebraMap ℤ 𝒪 Δ)) :=
    .of_equiv ((IsLocalization.algEquiv (.powers (algebraMap ℤ 𝒪 Δ)) R
      (Localization.Away (algebraMap ℤ 𝒪 Δ))).restrictScalars ℤ)
  have hU := Algebra.basicOpen_subset_unramifiedLocus_iff.mpr this
  by_contra hpΔ
  -- Every prime of `𝒪` containing `p` avoids `Δ`, as `p` and `Δ` are coprime; so it is
  -- unramified, and then `p ∤ discr K`.
  refine (not_dvd_discr_iff_forall_mem K 𝒪 hp).mpr (fun P hP hpP ↦ ?_) hpd
  refine hU (a := ⟨P, hP⟩) ((PrimeSpectrum.mem_basicOpen _ _).mpr fun hΔP ↦ ?_)
  obtain ⟨u, v, huv⟩ := hp.coprime_iff_not_dvd.mpr hpΔ
  apply hP.ne_top
  rw [Ideal.eq_top_iff_one, ← map_one (algebraMap ℤ 𝒪), ← huv, map_add, map_mul, map_mul]
  exact add_mem (P.mul_mem_left _ (by simpa using hpP)) (P.mul_mem_left _ hΔP)

variable (K 𝒪) in
/-- **A ring of integers is étale over `ℤ` away from its discriminant.** If every rational prime
dividing `discr K` divides `Δ`, then every localization of `𝒪` away from `Δ` is étale over `ℤ`.
Only the prime factors of `discr K` matter, not their multiplicities. -/
theorem etale_localization_away_of_prime_dvd {Δ : ℤ}
    (hΔ : ∀ p : ℤ, Prime p → p ∣ discr K → p ∣ Δ) [IsLocalization.Away (algebraMap ℤ 𝒪 Δ) R] :
    Algebra.Etale ℤ R := by
  obtain rfl : ‹Algebra ℤ R› = Ring.toIntAlgebra R := Subsingleton.elim _ _
  have := formallyUnramified_localization_away_of_prime_dvd K 𝒪 hΔ (R := R)
  have := IsIntegralClosure.finite ℤ ℚ K 𝒪
  have := IsIntegralClosure.module_free ℤ ℚ K 𝒪
  have : Module.Flat 𝒪 R := IsLocalization.flat _ (.powers (algebraMap ℤ 𝒪 Δ))
  have : Module.Flat ℤ R := .trans ℤ 𝒪 R
  have : Algebra.FinitePresentation ℤ 𝒪 := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.FinitePresentation 𝒪 R :=
    IsLocalization.Away.finitePresentation (algebraMap ℤ 𝒪 Δ)
  have : Algebra.FinitePresentation ℤ R := .trans ℤ 𝒪 R
  exact .of_formallyUnramified_of_flat

variable (K 𝒪) in
/-- **The étale criterion away from `Δ`.** A localization of `𝒪` away from `Δ` is étale over `ℤ`
if and only if every rational prime dividing `discr K` divides `Δ`. -/
theorem etale_localization_away_iff {Δ : ℤ} [IsLocalization.Away (algebraMap ℤ 𝒪 Δ) R] :
    Algebra.Etale ℤ R ↔ ∀ p : ℤ, Prime p → p ∣ discr K → p ∣ Δ :=
  ⟨fun _ ↦ (formallyUnramified_localization_away_iff K 𝒪 (R := R)).mp inferInstance,
    fun hΔ ↦ etale_localization_away_of_prime_dvd K 𝒪 hΔ⟩

variable (K 𝒪) in
/-- **A ring of integers with its discriminant inverted is étale over `ℤ`.** If `discr K ∣ Δ`,
then every localization of `𝒪` away from `Δ` is étale over `ℤ`. -/
theorem etale_localization_away_of_discr_dvd {Δ : ℤ} (hΔ : discr K ∣ Δ)
    [IsLocalization.Away (algebraMap ℤ 𝒪 Δ) R] : Algebra.Etale ℤ R :=
  etale_localization_away_of_prime_dvd K 𝒪 fun _ _ hp ↦ hp.trans hΔ

/-! ### Over `ℤ[1/Δ]` -/

section LocalizationLocalization

omit [Algebra ℤ R]

variable {A : Type*} [CommRing A] [Algebra ℤ A] [Algebra A R]

variable (K 𝒪) in
/-- **A ring of integers is étale over `ℤ[1/Δ]` away from its discriminant.** If every rational
prime dividing `discr K` divides `Δ`, then every localization of `𝒪` away from `Δ` is étale over
every localization `A` of `ℤ` away from `Δ`. -/
theorem etale_localizationLocalization_of_prime_dvd {Δ : ℤ}
    (hΔ : ∀ p : ℤ, Prime p → p ∣ discr K → p ∣ Δ) [IsLocalization.Away Δ A]
    [IsLocalization.Away (algebraMap ℤ 𝒪 Δ) R] : Algebra.Etale A R := by
  -- There is only one `ℤ`-algebra structure on `A`; use the canonical one.
  obtain rfl : ‹Algebra ℤ A› = Ring.toIntAlgebra A := Subsingleton.elim _ _
  have := etale_localization_away_of_prime_dvd K 𝒪 hΔ (R := R)
  have := Algebra.Etale.of_isLocalizationAway (A := A) Δ
  exact .of_restrictScalars ℤ A R

variable (K 𝒪) in
/-- **The étale criterion over `ℤ[1/Δ]`.** A localization of `𝒪` away from `Δ` is étale over a
localization `A` of `ℤ` away from `Δ` if and only if every rational prime dividing `discr K`
divides `Δ`. -/
theorem etale_localizationLocalization_iff {Δ : ℤ} [IsLocalization.Away Δ A]
    [IsLocalization.Away (algebraMap ℤ 𝒪 Δ) R] :
    Algebra.Etale A R ↔ ∀ p : ℤ, Prime p → p ∣ discr K → p ∣ Δ := by
  refine ⟨fun _ ↦ ?_, fun hΔ ↦ etale_localizationLocalization_of_prime_dvd K 𝒪 hΔ⟩
  -- There is only one `ℤ`-algebra structure on `A`; use the canonical one.
  obtain rfl : ‹Algebra ℤ A› = Ring.toIntAlgebra A := Subsingleton.elim _ _
  have := Algebra.Etale.of_isLocalizationAway (A := A) Δ
  have : Algebra.Etale ℤ R := .comp ℤ A R
  exact (etale_localization_away_iff K 𝒪).mp this

variable (K 𝒪) in
/-- **A ring of integers with its discriminant inverted is étale over `ℤ[1/Δ]`.** If
`discr K ∣ Δ`, then every localization of `𝒪` away from `Δ` is étale over every localization of
`ℤ` away from `Δ`. -/
theorem etale_localizationLocalization_of_discr_dvd {Δ : ℤ} (hΔ : discr K ∣ Δ)
    [IsLocalization.Away Δ A] [IsLocalization.Away (algebraMap ℤ 𝒪 Δ) R] : Algebra.Etale A R :=
  etale_localizationLocalization_of_prime_dvd K 𝒪 fun _ _ hp ↦ hp.trans hΔ

variable (K 𝒪) in
include K in
/-- A localization of `𝒪` away from an integer `Δ` is a finite module over a localization of `ℤ`
away from `Δ`. -/
theorem finite_localizationLocalization (Δ : ℤ) [IsLocalization.Away Δ A]
    [IsLocalization.Away (algebraMap ℤ 𝒪 Δ) R] : Module.Finite A R := by
  -- There is only one `ℤ`-algebra structure on `A`; use the canonical one.
  obtain rfl : ‹Algebra ℤ A› = Ring.toIntAlgebra A := Subsingleton.elim _ _
  have := IsIntegralClosure.finite ℤ ℚ K 𝒪
  exact .of_isLocalization ℤ 𝒪 (.powers Δ)

variable (K 𝒪) in
/-- For a nonzero integer `Δ`, a localization of `𝒪` away from `Δ` has rank `[K : ℚ]` over a
localization of `ℤ` away from `Δ`. -/
theorem finrank_localizationLocalization {Δ : ℤ} (hΔ : Δ ≠ 0) [IsLocalization.Away Δ A]
    [IsLocalization.Away (algebraMap ℤ 𝒪 Δ) R] : Module.finrank A R = Module.finrank ℚ K := by
  -- There is only one `ℤ`-algebra structure on `A`; use the canonical one.
  obtain rfl : ‹Algebra ℤ A› = Ring.toIntAlgebra A := Subsingleton.elim _ _
  have := IsIntegralClosure.module_free ℤ ℚ K 𝒪
  have : Nontrivial A :=
    (IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors hΔ)).nontrivial
  rw [Module.finrank_of_isLocalizedModule_of_free A (.powers Δ)
    (IsScalarTower.toAlgHom ℤ 𝒪 R).toLinearMap, IsIntegralClosure.rank ℤ ℚ K 𝒪]

end LocalizationLocalization

end NumberField
