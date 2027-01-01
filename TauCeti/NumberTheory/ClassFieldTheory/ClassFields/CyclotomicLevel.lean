/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Cyclotomic.Conductor
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes

import TauCeti.FieldTheory.IntermediateField.NormalSubfield.Basic
import TauCeti.NumberTheory.Chebotarev.RationalRamifiedPrimes
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RaySubgroup
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.Cyclotomic.OddLevel
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootDiscr
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm

/-!
# The least cyclotomic field containing an abelian extension of `ℚ`

By the Kronecker–Weber theorem every finite abelian extension `E/ℚ` embeds in some cyclotomic
field `ℚ(ζ_n)`, and it does so exactly when the absolute norm `f` of the finite part of the
conductor `abelianConductor ℚ E` divides `n`
(`nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd`). In particular `f` is the least
cyclotomic level of `E` (`isLeast_absNorm_abelianConductor_finitePart`). Inside an abelian number
field, an intermediate field lies in an `m`-th cyclotomic subfield exactly when `f` divides `m`
(`le_iff_absNorm_abelianConductor_finitePart_dvd`). Consequently the root discriminant of `E` is
at most `f` (`rootDiscr_le_absNorm_abelianConductor_finitePart`).

The level `f` is never `2` modulo `4` (`absNorm_abelianConductor_finitePart_mod_four_ne_two`):
for odd `m` the fields `ℚ(ζ_{2m})` and `ℚ(ζ_m)` coincide, so a level `2m` can always be halved.
Its prime factors are the primes ramified in `E`
(`prime_dvd_absNorm_abelianConductor_finitePart_iff`).

For the cyclotomic field `F = ℚ(ζ_n)` itself, the norm group is the ray subgroup of `(n)·∞`, so the
conductor of `F/ℚ` is the conductor of the trivial subgroup of the ray class group modulo `(n)·∞`
(`abelianConductor_cyclotomic_eq_rayClassConductor_bot`). So it is the conductor
`NumberField.Chebotarev.cyclotomicConductor ℚ F n` of the cyclotomic Artin map
(`abelianConductor_cyclotomic_eq_cyclotomicConductor`), and hence the conductor of `ℚ(ζ_n)/ℚ` is
trivial for `n ≤ 2` (`abelianConductor_cyclotomic_eq_one_of_le_two`), `(n)·∞` for `n > 2` with
`n ≢ 2 mod 4` (`abelianConductor_cyclotomic_eq_ratModulus`), and `(n / 2)·∞` for `n > 2` with
`n ≡ 2 mod 4` (`abelianConductor_cyclotomic_eq_ratModulus_of_mod_four_eq_two`).

## Main results

* `TauCeti.ClassFieldTheory.isLeast_absNorm_abelianConductor_finitePart`: the absolute norm of the
  finite part of the conductor is the least cyclotomic level of `E`.
* `TauCeti.ClassFieldTheory.le_iff_absNorm_abelianConductor_finitePart_dvd`: an intermediate field
  of an abelian number field lies in an `m`-th cyclotomic subfield iff its finite conductor
  divides `m`.
* `TauCeti.ClassFieldTheory.absNorm_abelianConductor_finitePart_mod_four_ne_two`: the least
  cyclotomic level is not `2` modulo `4`.
* `TauCeti.ClassFieldTheory.prime_dvd_absNorm_abelianConductor_finitePart_iff`: the prime factors
  of the least cyclotomic level are the ramified primes.
* `TauCeti.ClassFieldTheory.abelianConductor_cyclotomic_eq_rayClassConductor_bot`: the conductor of
  `ℚ(ζ_n)/ℚ` is the conductor of the trivial subgroup of the ray class group modulo `(n)·∞`.
* `TauCeti.ClassFieldTheory.abelianConductor_cyclotomic_eq_cyclotomicConductor`: the conductor of
  `ℚ(ζ_n)/ℚ` is the conductor of its cyclotomic Artin map.
* `TauCeti.ClassFieldTheory.abelianConductor_cyclotomic_eq_one_of_le_two`,
  `TauCeti.ClassFieldTheory.abelianConductor_cyclotomic_eq_ratModulus` and
  `TauCeti.ClassFieldTheory.abelianConductor_cyclotomic_eq_ratModulus_of_mod_four_eq_two`: the
  conductor of `ℚ(ζ_n)/ℚ`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §6 (the conductor of an abelian extension)
  and Chapter VI, Corollary 7.8.
* L. C. Washington, *Introduction to Cyclotomic Fields*, Chapter 3 (the conductor of an abelian
  number field as its least cyclotomic level).
-/

public section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain _root_.NumberField TauCeti.GlobalNumberFields

/-! ### The least cyclotomic level -/

/-- The root discriminant of an abelian number field is at most its finite conductor. -/
theorem rootDiscr_le_absNorm_abelianConductor_finitePart (E : Type) [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] :
    rootDiscr E ≤ (Ideal.absNorm (abelianConductor ℚ E).finitePart : ℝ) := by
  let f := Ideal.absNorm (abelianConductor ℚ E).finitePart
  let F := CyclotomicField f ℚ
  have : NeZero f := inferInstanceAs (NeZero (Ideal.absNorm (abelianConductor ℚ E).finitePart))
  have : IsCyclotomicExtension {f} ℚ F := CyclotomicField.isCyclotomicExtension f ℚ
  obtain ⟨g⟩ := (nonempty_algHom_cyclotomicField_iff E f).mpr dvd_rfl
  let : Algebra E F := g.toRingHom.toAlgebra
  exact (TauCeti.NumberField.rootDiscr_le_of_extension E F).trans
    (IsCyclotomicExtension.Rat.rootDiscr_le f F)

/-- An intermediate field of an abelian number field lies in an `m`-th cyclotomic subfield `F`
exactly when its finite conductor divides `m`. -/
theorem le_iff_absNorm_abelianConductor_finitePart_dvd {L : Type} [Field L] [NumberField L]
    [IsAbelianGalois ℚ L] (E F : IntermediateField ℚ L) (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} ℚ F] :
    E ≤ F ↔ Ideal.absNorm (abelianConductor ℚ E).finitePart ∣ m := by
  rw [← nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd E m F]
  exact ⟨fun h ↦ ⟨IntermediateField.inclusion h⟩,
    fun ⟨g⟩ ↦ IntermediateField.le_of_algHom_of_normal le_rfl g⟩

section LeastLevel

variable (E : Type) [Field E] [NumberField E] [IsAbelianGalois ℚ E]

/-- **The least cyclotomic level of a finite abelian extension `E/ℚ`** is the absolute norm of the
finite part of its conductor: it is the least `n ≠ 0` such that `E` embeds in `ℚ(ζ_n)`. -/
theorem isLeast_absNorm_abelianConductor_finitePart :
    IsLeast {n : ℕ | n ≠ 0 ∧ Nonempty (E →ₐ[ℚ] CyclotomicField n ℚ)}
      (Ideal.absNorm (abelianConductor ℚ E).finitePart) := by
  have hf := NeZero.ne (Ideal.absNorm (abelianConductor ℚ E).finitePart)
  refine ⟨⟨hf, (nonempty_algHom_cyclotomicField_iff E _).mpr dvd_rfl⟩, fun n ⟨hn, hE⟩ ↦ ?_⟩
  have : NeZero n := ⟨hn⟩
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ((nonempty_algHom_cyclotomicField_iff E n).mp hE)

/-- **The least cyclotomic level of a finite abelian extension of `ℚ` is not `2` modulo `4`**: for
odd `m` the cyclotomic field `ℚ(ζ_{2m})` is also `ℚ(ζ_m)`. -/
theorem absNorm_abelianConductor_finitePart_mod_four_ne_two :
    Ideal.absNorm (abelianConductor ℚ E).finitePart % 4 ≠ 2 := by
  generalize hf : Ideal.absNorm (abelianConductor ℚ E).finitePart = f
  intro h4
  have : NeZero f := ⟨by omega⟩
  have : NeZero (f / 2) := ⟨by omega⟩
  -- `ℚ(ζ_f)` contains `E`, and it is also the cyclotomic field of level `f / 2`.
  have hE := (nonempty_algHom_cyclotomicField_iff E f).mpr hf.dvd
  -- The cyclotomic instance of `CyclotomicField f ℚ` is supplied explicitly, as in
  -- `nonempty_algHom_cyclotomicField_iff`.
  have : IsCyclotomicExtension {f} ℚ (CyclotomicField f ℚ) :=
    CyclotomicField.isCyclotomicExtension f ℚ
  have : IsCyclotomicExtension {f / 2} ℚ (CyclotomicField f ℚ) :=
    IsCyclotomicExtension.singleton_div_two_of_mod_four_eq_two h4
  have hdvd := (nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd E (f / 2)
    (CyclotomicField f ℚ)).mp hE
  rw [hf] at hdvd
  exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

/-- **The prime factors of the least cyclotomic level** of a finite abelian extension `E/ℚ` are the
primes ramified in `E`. -/
theorem prime_dvd_absNorm_abelianConductor_finitePart_iff {p : ℕ} (hp : p.Prime) :
    p ∣ Ideal.absNorm (abelianConductor ℚ E).finitePart ↔ p ∈ ramifiedPrimes E := by
  obtain ⟨v, rfl⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq (𝓞 ℚ) hp
  rw [← NumberField.Chebotarev.mem_ramifiedPrimes_rat_iff, ← mem_support_rat_iff, ← not_iff_not,
    notMem_support_abelianConductor_iff,
    NumberField.Chebotarev.notMem_ramifiedPrimes_iff_isUnramifiedIn]

end LeastLevel

/-! ### The conductor of `ℚ(ζ_n)/ℚ` -/

section Cyclotomic

variable (n : ℕ) [NeZero n] (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {n} ℚ F]

/-- **The conductor of `ℚ(ζ_n)/ℚ` is the conductor of the trivial subgroup of the ray class group
modulo `(n)·∞`**: the norm group of `ℚ(ζ_n)` is the ray subgroup of `(n)·∞`. -/
theorem abelianConductor_cyclotomic_eq_rayClassConductor_bot :
    abelianConductor ℚ F =
      Subgroup.rayClassConductor (⊥ : Subgroup (RayClassGroup (ratModulus n (NeZero.ne n)))) :=
  abelianConductor_eq_rayClassConductor_bot_of_range_eq
    (range_ideleClassNormMap_eq_raySubgroup_ratModulus n F)

/-- **The conductor of `ℚ(ζ_n)/ℚ` is the conductor of its cyclotomic Artin map**: over `ℚ` both
are the conductor of the trivial subgroup of the ray class group modulo `(n)·∞`. -/
theorem abelianConductor_cyclotomic_eq_cyclotomicConductor [IsGalois ℚ F] :
    abelianConductor ℚ F = NumberField.Chebotarev.cyclotomicConductor ℚ F n :=
  (abelianConductor_cyclotomic_eq_rayClassConductor_bot n F).trans
    (NumberField.Chebotarev.cyclotomicConductor_rat_eq_rayClassConductor_bot F).symm

/-- **The conductor of `ℚ(ζ_n)/ℚ` is trivial** for `n ≤ 2`. -/
theorem abelianConductor_cyclotomic_eq_one_of_le_two (h2 : n ≤ 2) :
    abelianConductor ℚ F = Modulus.one ℚ := by
  have := IsCyclotomicExtension.isGalois {n} ℚ F
  rw [abelianConductor_cyclotomic_eq_cyclotomicConductor n F,
    NumberField.Chebotarev.cyclotomicConductor_rat_of_le_two F h2]

/-- **The conductor of `ℚ(ζ_n)/ℚ` is `(n)·∞`** for `n > 2` not equal to `2` modulo `4`. -/
theorem abelianConductor_cyclotomic_eq_ratModulus (h2 : 2 < n) (h4 : n % 4 ≠ 2) :
    abelianConductor ℚ F = ratModulus n (NeZero.ne n) := by
  have := IsCyclotomicExtension.isGalois {n} ℚ F
  rw [abelianConductor_cyclotomic_eq_cyclotomicConductor n F,
    NumberField.Chebotarev.cyclotomicConductor_rat F h2 h4]

omit [NeZero n] in
/-- **The conductor of `ℚ(ζ_n)/ℚ` is `(n / 2)·∞`** for `n > 2` equal to `2` modulo `4`, as
`ℚ(ζ_n) = ℚ(ζ_{n / 2})`. -/
theorem abelianConductor_cyclotomic_eq_ratModulus_of_mod_four_eq_two (h2 : 2 < n) (h4 : n % 4 = 2) :
    abelianConductor ℚ F = ratModulus (n / 2) (by omega) := by
  have : NeZero n := ⟨by omega⟩
  have := IsCyclotomicExtension.isGalois {n} ℚ F
  rw [abelianConductor_cyclotomic_eq_cyclotomicConductor n F,
    NumberField.Chebotarev.cyclotomicConductor_rat_of_mod_four_eq_two F h2 h4]

end Cyclotomic

end TauCeti.ClassFieldTheory
