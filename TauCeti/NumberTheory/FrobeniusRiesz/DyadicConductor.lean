/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.CharacterSubgroupConductor
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RealCyclotomic.Conductor
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic
public import TauCeti.NumberTheory.FrobeniusRiesz.Host.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Quadratic

/-!
# Conductors of dyadic hosts with two auxiliary primes

The compositum of a real dyadic cyclotomic layer, the field cut out by the base character,
and two Legendre character fields has conductor the least common multiple of their levels
(using the primitive conductor for the base character). This gives the level needed for the
Frobenius restrictions and the conductor input to uniform prime estimates on the host.
Starting at layer one, the same formula holds for the dyadic host `dyadicHost M {q, d}`
over an arbitrary base field `M`, with the finite conductor of `M` in place of the character
conductor.

The host and conductor formula are those used in Levent Alpöge's [formalization][alpoege],
`UpperTheory.Top.IsChiField`; the computation here uses the character-subgroup correspondence.

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005
-/

public section

open DirichletCharacter IsCyclotomicExtension.Rat
open TauCeti.IsCyclotomicExtension.Rat (realCyclotomicSubfield)

namespace TauCeti.ClassFieldTheory

/-- The finite conductor of the compositum of the real dyadic layer, the field of `χ`, and the
fields of the Legendre characters at `q` and `d` is the least common multiple of their conductors.
For a primitive base character and distinct odd auxiliary primes not dividing its level, this is
`lcm(2 ^ (n + 3), M) * q * d`. -/
theorem absNorm_abelianConductor_finitePart_realCyclotomicSubfield_sup_eq_lcm
    {N M n q d : ℕ} [NeZero N] [Fact q.Prime] [Fact d.Prime]
    {L : Type} [Field L] [NumberField L] [IsCyclotomicExtension {N} ℚ L] [IsAbelianGalois ℚ L]
    (h₂ : 2 ^ (n + 3) ∣ N) (hM : M ∣ N) (hq : q ∣ N) (hd : d ∣ N)
    (χ : DirichletCharacter ℂ M) :
    Ideal.absNorm (abelianConductor ℚ (realCyclotomicSubfield (L := L) h₂ ⊔
      (intermediateFieldEquivSubgroupChar N L ℂ).symm
        (Subgroup.closure {changeLevel hM χ} ⊔
          Subgroup.closure {changeLevel hq ((quadraticChar (ZMod q)).ringHomComp
            (Int.castRingHom ℂ))} ⊔
          Subgroup.closure {changeLevel hd ((quadraticChar (ZMod d)).ringHomComp
            (Int.castRingHom ℂ))}) : IntermediateField ℚ L)).finitePart =
      (((2 ^ (n + 3)).lcm χ.conductor).lcm q).lcm d := by
  have auxiliary {p : ℕ} [Fact p.Prime] (hp : p ∣ N) {r : ℕ} (hr : 2 ∣ r) :
      r.lcm (changeLevel hp ((quadraticChar (ZMod p)).ringHomComp
        (Int.castRingHom ℂ))).conductor = r.lcm p := by
    by_cases h : p = 2
    · subst p
      rw [Nat.lcm_eq_left hr, Nat.lcm_eq_left]
      rw [conductor_changeLevel]
      exact (conductor_dvd_level _).trans hr
    · rw [conductor_changeLevel_quadraticChar (by simp : ringChar ℂ ≠ 2) h]
  rw [absNorm_abelianConductor_finitePart_sup,
    absNorm_abelianConductor_finitePart_realCyclotomicSubfield_two_pow h₂,
    absNorm_abelianConductor_finitePart_eq_dirichletConductor (N := N), OrderIso.apply_symm_apply]
  simp only [Subgroup.dirichletConductor_sup, Subgroup.dirichletConductor_closure_singleton,
    conductor_changeLevel χ, ← Nat.lcm_assoc]
  have hs : 2 ∣ (2 ^ (n + 3)).lcm χ.conductor :=
    (dvd_pow_self 2 (by omega : n + 3 ≠ 0)).trans (Nat.dvd_lcm_left ..)
  rw [auxiliary hq hs, auxiliary hd (hs.trans (Nat.dvd_lcm_left ..))]

end TauCeti.ClassFieldTheory

namespace TauCeti.FrobeniusRiesz

open TauCeti.ClassFieldTheory

/-- From layer one on, the finite conductor of the two-prime dyadic host is the least common
multiple of the dyadic level, the finite conductor of the base field and the two primes. -/
theorem absNorm_abelianConductor_finitePart_dyadicHost {N n q d : ℕ} [NeZero N] {L : Type}
    [Field L] [NumberField L] [IsCyclotomicExtension {N} ℚ L] (M : IntermediateField ℚ L)
    (hn : 1 ≤ n) (h₂ : 2 ^ (n + 2) ∣ N) (hQ : ∀ p : ({q, d} : Finset ℕ), (p : ℕ) ∣ N)
    (hq : q.Prime) (hd : d.Prime) (hq₄ : q % 4 = 3) (hd₄ : d % 4 = 3) :
    Ideal.absNorm (abelianConductor ℚ (dyadicHost M {q, d} h₂ hQ)).finitePart =
      ((2 ^ (n + 2)).lcm (Ideal.absNorm (abelianConductor ℚ M).finitePart)).lcm (q.lcm d) := by
  let : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
  obtain ⟨Q, D, hE, hQ₂, hD₂, hQdisc, hDdisc⟩ :=
    exists_dyadicHost_pair_eq_sup_quadratic M h₂ hQ hq hd hq₄ hd₄
  have hQf : Ideal.absNorm (abelianConductor ℚ Q).finitePart = q := by
    have h := absNorm_finitePart_abelianConductor_pow Q (hQ₂ ▸ Nat.prime_two)
    simpa [hQ₂, hQdisc] using h
  have hDf : Ideal.absNorm (abelianConductor ℚ D).finitePart = d := by
    have h := absNorm_finitePart_abelianConductor_pow D (hD₂ ▸ Nat.prime_two)
    simpa [hD₂, hDdisc] using h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  rw [hE, absNorm_abelianConductor_finitePart_sup, absNorm_abelianConductor_finitePart_sup,
    absNorm_abelianConductor_finitePart_sup, hQf, hDf,
    absNorm_abelianConductor_finitePart_realCyclotomicSubfield_two_pow (n := k) h₂,
    Nat.lcm_comm (Ideal.absNorm (abelianConductor ℚ M).finitePart)]

/-- From layer one on, a dyadic host with distinct auxiliary primes `q, d ≡ 3 mod 4` has finite
conductor divisible by `2 ^ (n + 2) * q * d`; from layer two on this contains `16 * q * d`. The
base conductor may already contain one or both auxiliary primes. -/
theorem two_pow_mul_mul_dvd_absNorm_abelianConductor_finitePart_dyadicHost {N n q d : ℕ}
    [NeZero N] {L : Type} [Field L] [NumberField L] [IsCyclotomicExtension {N} ℚ L]
    (M : IntermediateField ℚ L) (hn : 1 ≤ n) (h₂ : 2 ^ (n + 2) ∣ N)
    (hQ : ∀ p : ({q, d} : Finset ℕ), (p : ℕ) ∣ N) (hq : q.Prime) (hd : d.Prime)
    (hq₄ : q % 4 = 3) (hd₄ : d % 4 = 3) (hqd : q ≠ d) :
    2 ^ (n + 2) * q * d ∣
      Ideal.absNorm (abelianConductor ℚ (dyadicHost M {q, d} h₂ hQ)).finitePart := by
  have hq₂ : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  have hd₂ : Nat.Coprime 2 d := (Nat.coprime_primes Nat.prime_two hd).mpr (by omega)
  rw [absNorm_abelianConductor_finitePart_dyadicHost M hn h₂ hQ hq hd hq₄ hd₄, mul_assoc]
  exact ((hq₂.mul_right hd₂).pow_left _).mul_dvd_of_dvd_of_dvd
    ((Nat.dvd_lcm_left ..).trans (Nat.dvd_lcm_left ..))
    ((((Nat.coprime_primes hq hd).mpr hqd).mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left ..)
      (Nat.dvd_lcm_right ..)).trans (Nat.dvd_lcm_right ..))

end TauCeti.FrobeniusRiesz
