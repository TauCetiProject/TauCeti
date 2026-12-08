/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Global Artin symbols in cyclotomic fields

At a prime not dividing the cyclotomic level, the global Artin symbol raises roots of unity
to the absolute norm of the prime. Over the rationals its cyclotomic coordinate is therefore
the residue class of the rational prime, so the symbol is trivial exactly when the prime is `1`
modulo the level, and its order is the order of the prime modulo the level.

In the fifth cyclotomic field the symbol at `2` sends a primitive root to its square and has order
four, and the symbol at `3` sends it to its cube; as `2` and `3` are inverse modulo `5`, these
values distinguish arithmetic Frobenius from geometric Frobenius. The symbol at `11` is trivial. In
the eighth cyclotomic field the symbols at `3`, `5` and `7` raise an eighth root of unity to the
powers `3`, `5` and `7`, each has order two, and the first two multiply to the third. These
exponents are their own inverses modulo `8`, so these values test the identification of the
Galois group with `(ℤ/8ℤ)ˣ`, a Klein four group, rather than the direction of Frobenius.

The maps are the existing global Artin map and Mathlib's `galEquivZMod`; no separate
cyclotomic reciprocity map is constructed.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, §3, and Chapter VII, Example 8.2.
* L. C. Washington, *Introduction to Cyclotomic Fields*, Chapter 2.
-/

public noncomputable section

open IsDedekindDomain NumberField IsCyclotomicExtension

namespace TauCeti.ClassFieldTheory

variable {m : ℕ} {K E : Type} [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra K E] [IsCyclotomicExtension {m} K E] [IsGalois K E]

/-- The global Artin symbol at a prime not dividing the cyclotomic level raises every root
of unity of that level to the absolute norm of the prime. No primitivity is required. -/
theorem globalArtinMap_cyclotomic_prime (ι : E →ₐ[K] SeparableClosure K)
    {ζ : E} (hζ : ζ ^ m = 1) (v : HeightOneSpectrum (𝓞 K))
    (hm : (m : 𝓞 K) ∉ v.asIdeal) {σ : E ≃ₐ[K] E}
    (hσ : globalArtinMap K E ι (.ofMul (primeIdeleClass K v)) =
      .ofMul (Group.Abelianization.of σ)) :
    σ ζ = ζ ^ Ideal.absNorm v.asIdeal := by
  classical
  let _ := IsCyclotomicExtension.isAbelianGalois {m} K E
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
  have := IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem E m hm Q
  exact (globalArtinMap_isArithFrobAt E ι v Q hσ).apply_eq_pow_absNorm_of_pow_eq_one hζ v hm Q

variable [NeZero m] [IsCyclotomicExtension {m} ℚ E] [IsGalois ℚ E]

/-- In a rational cyclotomic field, the coordinate of the global Artin symbol at a prime
not dividing the level is the absolute norm of that prime modulo the level. -/
theorem galEquivZMod_globalArtinMap_prime (ι : E →ₐ[ℚ] SeparableClosure ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hm : (m : 𝓞 ℚ) ∉ v.asIdeal) {σ : E ≃ₐ[ℚ] E}
    (hσ : globalArtinMap ℚ E ι (.ofMul (primeIdeleClass ℚ v)) =
      .ofMul (Group.Abelianization.of σ)) :
    (Rat.galEquivZMod m E σ : ZMod m) = Ideal.absNorm v.asIdeal := by
  let _ := IsCyclotomicExtension.isAbelianGalois {m} ℚ E
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
  have := IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem E m hm Q
  exact (TauCeti.NumberField.isArithFrobAt_iff_galEquivZMod_eq_absNorm v hm Q σ).1
    (globalArtinMap_isArithFrobAt E ι v Q hσ)

omit [IsGalois ℚ E] in
/-- In a rational cyclotomic field, the coordinate under `Rat.galEquivZMod` of the finite Artin
symbol `ideleClassArtinMap ℚ E (primeIdeleClass ℚ v)` at a prime not dividing the level is the
absolute norm of that prime modulo the level. The instance `IsAbelianGalois ℚ E` is supplied by
`IsCyclotomicExtension.isAbelianGalois`. -/
theorem galEquivZMod_ideleClassArtinMap_prime [IsAbelianGalois ℚ E]
    (v : HeightOneSpectrum (𝓞 ℚ)) (hm : (m : 𝓞 ℚ) ∉ v.asIdeal) :
    (Rat.galEquivZMod m E (ideleClassArtinMap ℚ E (primeIdeleClass ℚ v)) : ZMod m) =
      Ideal.absNorm v.asIdeal :=
  galEquivZMod_globalArtinMap_prime (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ) v hm
    (globalArtinMap_eq_ofMul_ideleClassArtinMap ℚ E _ _)

/-- In a rational cyclotomic field, the global Artin symbol at a prime not dividing the level is
trivial exactly when the prime is `1` modulo the level. -/
theorem globalArtinMap_rat_cyclotomic_prime_eq_zero_iff (ι : E →ₐ[ℚ] SeparableClosure ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hm : (m : 𝓞 ℚ) ∉ v.asIdeal) :
    globalArtinMap ℚ E ι (.ofMul (primeIdeleClass ℚ v)) = 0 ↔
      (Ideal.absNorm v.asIdeal : ZMod m) = 1 := by
  let _ := IsCyclotomicExtension.isAbelianGalois {m} ℚ E
  obtain ⟨σ, hσ⟩ := Group.Abelianization.exists_eq_ofMul_of
    (globalArtinMap ℚ E ι (.ofMul (primeIdeleClass ℚ v)))
  rw [← galEquivZMod_globalArtinMap_prime ι v hm hσ, hσ, ofMul_eq_zero,
    ← map_one Group.Abelianization.of, Group.Abelianization.of_injective.eq_iff,
    Units.val_eq_one, MulEquiv.map_eq_one_iff]

/-- In a rational cyclotomic field, an automorphism representing the global Artin symbol at a
prime not dividing the level has the order of that prime modulo the level. -/
theorem orderOf_eq_orderOf_absNorm_of_globalArtinMap_prime (ι : E →ₐ[ℚ] SeparableClosure ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hm : (m : 𝓞 ℚ) ∉ v.asIdeal) {σ : E ≃ₐ[ℚ] E}
    (hσ : globalArtinMap ℚ E ι (.ofMul (primeIdeleClass ℚ v)) =
      .ofMul (Group.Abelianization.of σ)) :
    orderOf σ = orderOf (Ideal.absNorm v.asIdeal : ZMod m) := by
  rw [← galEquivZMod_globalArtinMap_prime ι v hm hσ, orderOf_units, MulEquiv.orderOf_eq]

/-- A rational prime ideal whose norm `ℓ` does not divide `n` does not contain `n`. -/
private theorem natCast_notMem_asIdeal_of_absNorm_eq (n : ℕ) {v : HeightOneSpectrum (𝓞 ℚ)}
    {ℓ : ℕ} (hv : Ideal.absNorm v.asIdeal = ℓ) (h : ¬ ℓ ∣ n) : (n : 𝓞 ℚ) ∉ v.asIdeal := fun hm ↦
  h (hv ▸ (_root_.Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd v).mp hm)

/-- In the fifth cyclotomic field, the global Artin symbol at `2` sends a primitive fifth
root to its square and has order four: its square is nontrivial and its fourth power is one. -/
theorem globalArtinMap_zeta5_two (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {5} ℚ E] [IsGalois ℚ E] (ι : E →ₐ[ℚ] SeparableClosure ℚ)
    {ζ : E} (hζ : IsPrimitiveRoot ζ 5) (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : Ideal.absNorm v.asIdeal = 2) {σ : E ≃ₐ[ℚ] E}
    (hσ : globalArtinMap ℚ E ι (.ofMul (primeIdeleClass ℚ v)) =
      .ofMul (Group.Abelianization.of σ)) :
    σ ζ = ζ ^ 2 ∧ σ ^ 4 = 1 ∧ σ ^ 2 ≠ 1 := by
  have hm : (5 : 𝓞 ℚ) ∉ v.asIdeal := natCast_notMem_asIdeal_of_absNorm_eq 5 hv (by norm_num)
  have hc : (Rat.galEquivZMod 5 E σ : ZMod 5) = 2 := by
    simpa only [hv, Nat.cast_ofNat] using galEquivZMod_globalArtinMap_prime ι v hm hσ
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hv] using globalArtinMap_cyclotomic_prime ι hζ.pow_eq_one v hm hσ
  · apply (Rat.galEquivZMod 5 E).injective
    apply Units.ext
    simp only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one, hc]
    decide
  · intro h
    have h' := congrArg (fun τ ↦ (Rat.galEquivZMod 5 E τ : ZMod 5)) h
    simp only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one, hc] at h'
    exact (by decide : (4 : ZMod 5) ≠ 1) h'

/-- In the fifth cyclotomic field, the global Artin symbol at `3` sends a fifth root of unity
to its cube and has order four. With `globalArtinMap_zeta5_two` this separates arithmetic from
geometric Frobenius: as `3⁻¹ ≡ 2` modulo `5`, the geometric normalization would send `ζ` to
`ζ ^ 2` here. -/
theorem globalArtinMap_zeta5_three (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {5} ℚ E] [IsGalois ℚ E] (ι : E →ₐ[ℚ] SeparableClosure ℚ)
    {ζ : E} (hζ : ζ ^ 5 = 1) (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : Ideal.absNorm v.asIdeal = 3) {σ : E ≃ₐ[ℚ] E}
    (hσ : globalArtinMap ℚ E ι (.ofMul (primeIdeleClass ℚ v)) =
      .ofMul (Group.Abelianization.of σ)) :
    σ ζ = ζ ^ 3 ∧ orderOf σ = 4 := by
  have hm : (5 : 𝓞 ℚ) ∉ v.asIdeal := natCast_notMem_asIdeal_of_absNorm_eq 5 hv (by norm_num)
  refine ⟨by simpa only [hv] using globalArtinMap_cyclotomic_prime ι hζ v hm hσ, ?_⟩
  rw [orderOf_eq_orderOf_absNorm_of_globalArtinMap_prime ι v hm hσ, hv, Nat.cast_ofNat,
    orderOf_eq_iff (by norm_num)]
  decide

/-- In the fifth cyclotomic field, the global Artin symbol at `11` is trivial, since
`11 ≡ 1` modulo `5`; in particular it fixes every fifth root of unity. -/
theorem globalArtinMap_zeta5_eleven (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {5} ℚ E] [IsGalois ℚ E] (ι : E →ₐ[ℚ] SeparableClosure ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : Ideal.absNorm v.asIdeal = 11) :
    globalArtinMap ℚ E ι (.ofMul (primeIdeleClass ℚ v)) = 0 := by
  rw [globalArtinMap_rat_cyclotomic_prime_eq_zero_iff ι v
    (natCast_notMem_asIdeal_of_absNorm_eq 5 hv (by norm_num)), hv]
  decide

/-- The global Artin symbol in the eighth cyclotomic field at a prime `ℓ` of order two modulo
`8` raises an eighth root of unity to the power `ℓ` and has order two. -/
private theorem globalArtinMap_zeta8_of_orderOf_eq_two (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {8} ℚ E] [IsGalois ℚ E] (ι : E →ₐ[ℚ] SeparableClosure ℚ)
    {ζ : E} (hζ : ζ ^ 8 = 1) (v : HeightOneSpectrum (𝓞 ℚ)) {ℓ : ℕ}
    (hv : Ideal.absNorm v.asIdeal = ℓ) (hℓ : ¬ ℓ ∣ 8) (hord : orderOf (ℓ : ZMod 8) = 2)
    {σ : E ≃ₐ[ℚ] E}
    (hσ : globalArtinMap ℚ E ι (.ofMul (primeIdeleClass ℚ v)) =
      .ofMul (Group.Abelianization.of σ)) :
    σ ζ = ζ ^ ℓ ∧ orderOf σ = 2 := by
  have hm : (8 : 𝓞 ℚ) ∉ v.asIdeal := natCast_notMem_asIdeal_of_absNorm_eq 8 hv hℓ
  refine ⟨?_, ?_⟩
  · rw [← hv]
    exact globalArtinMap_cyclotomic_prime ι hζ v hm hσ
  · rw [orderOf_eq_orderOf_absNorm_of_globalArtinMap_prime ι v hm hσ, hv, hord]

/-- In the eighth cyclotomic field, the global Artin symbol at `3` sends an eighth root of
unity to its cube and has order two. -/
theorem globalArtinMap_zeta8_three (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {8} ℚ E] [IsGalois ℚ E] (ι : E →ₐ[ℚ] SeparableClosure ℚ)
    {ζ : E} (hζ : ζ ^ 8 = 1)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : Ideal.absNorm v.asIdeal = 3) {σ : E ≃ₐ[ℚ] E}
    (hσ : globalArtinMap ℚ E ι (.ofMul (primeIdeleClass ℚ v)) =
      .ofMul (Group.Abelianization.of σ)) :
    σ ζ = ζ ^ 3 ∧ orderOf σ = 2 :=
  globalArtinMap_zeta8_of_orderOf_eq_two E ι hζ v hv (by norm_num)
    (orderOf_eq_prime_iff.mpr ⟨by decide, by decide⟩) hσ

/-- In the eighth cyclotomic field, the global Artin symbol at `5` sends an eighth root of
unity to its fifth power and has order two. -/
theorem globalArtinMap_zeta8_five (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {8} ℚ E] [IsGalois ℚ E] (ι : E →ₐ[ℚ] SeparableClosure ℚ)
    {ζ : E} (hζ : ζ ^ 8 = 1)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : Ideal.absNorm v.asIdeal = 5) {σ : E ≃ₐ[ℚ] E}
    (hσ : globalArtinMap ℚ E ι (.ofMul (primeIdeleClass ℚ v)) =
      .ofMul (Group.Abelianization.of σ)) :
    σ ζ = ζ ^ 5 ∧ orderOf σ = 2 :=
  globalArtinMap_zeta8_of_orderOf_eq_two E ι hζ v hv (by norm_num)
    (orderOf_eq_prime_iff.mpr ⟨by decide, by decide⟩) hσ

/-- In the eighth cyclotomic field, the global Artin symbol at `7` sends an eighth root of
unity to its seventh power, that is, to its inverse, and has order two. -/
theorem globalArtinMap_zeta8_seven (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {8} ℚ E] [IsGalois ℚ E] (ι : E →ₐ[ℚ] SeparableClosure ℚ)
    {ζ : E} (hζ : ζ ^ 8 = 1)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : Ideal.absNorm v.asIdeal = 7) {σ : E ≃ₐ[ℚ] E}
    (hσ : globalArtinMap ℚ E ι (.ofMul (primeIdeleClass ℚ v)) =
      .ofMul (Group.Abelianization.of σ)) :
    σ ζ = ζ ^ 7 ∧ orderOf σ = 2 :=
  globalArtinMap_zeta8_of_orderOf_eq_two E ι hζ v hv (by norm_num)
    (orderOf_eq_prime_iff.mpr ⟨by decide, by decide⟩) hσ

/-- In the eighth cyclotomic field, the product of the global Artin symbols at `3` and `5` is the
symbol at `7`, as `3 · 5 ≡ 7` modulo `8`. Together with the orders computed in
`globalArtinMap_zeta8_three`, `globalArtinMap_zeta8_five` and `globalArtinMap_zeta8_seven`, it
shows that these three symbols are distinct elements of order two. -/
theorem globalArtinMap_zeta8_three_mul_five (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {8} ℚ E] [IsGalois ℚ E] (ι : E →ₐ[ℚ] SeparableClosure ℚ)
    {v₃ v₅ v₇ : HeightOneSpectrum (𝓞 ℚ)} (hv₃ : Ideal.absNorm v₃.asIdeal = 3)
    (hv₅ : Ideal.absNorm v₅.asIdeal = 5) (hv₇ : Ideal.absNorm v₇.asIdeal = 7)
    {σ₃ σ₅ σ₇ : E ≃ₐ[ℚ] E}
    (hσ₃ : globalArtinMap ℚ E ι (.ofMul (primeIdeleClass ℚ v₃)) =
      .ofMul (Group.Abelianization.of σ₃))
    (hσ₅ : globalArtinMap ℚ E ι (.ofMul (primeIdeleClass ℚ v₅)) =
      .ofMul (Group.Abelianization.of σ₅))
    (hσ₇ : globalArtinMap ℚ E ι (.ofMul (primeIdeleClass ℚ v₇)) =
      .ofMul (Group.Abelianization.of σ₇)) :
    σ₃ * σ₅ = σ₇ := by
  have hc₃ := galEquivZMod_globalArtinMap_prime ι v₃
    (natCast_notMem_asIdeal_of_absNorm_eq 8 hv₃ (by norm_num)) hσ₃
  have hc₅ := galEquivZMod_globalArtinMap_prime ι v₅
    (natCast_notMem_asIdeal_of_absNorm_eq 8 hv₅ (by norm_num)) hσ₅
  have hc₇ := galEquivZMod_globalArtinMap_prime ι v₇
    (natCast_notMem_asIdeal_of_absNorm_eq 8 hv₇ (by norm_num)) hσ₇
  apply (Rat.galEquivZMod 8 E).injective
  apply Units.ext
  rw [map_mul, Units.val_mul, hc₃, hc₅, hc₇, hv₃, hv₅, hv₇]
  decide

end TauCeti.ClassFieldTheory
