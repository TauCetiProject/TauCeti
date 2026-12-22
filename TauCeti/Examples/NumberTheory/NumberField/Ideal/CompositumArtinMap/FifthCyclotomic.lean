/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Ideal.CompositumArtinMap
public import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.RamificationInertia.Tower

/-!
# Check: change of base field for the Artin map in `ℚ(√5) ⊆ ℚ(ζ₅)` at `2`

Let `E = ℚ(ζ₅)` and let `K ⊆ E` be its quadratic subfield `ℚ(√5)`, presented as any number field
of degree `2` over `ℚ` with an embedding into `E`. This file checks the change of base field
formula `TauCeti.NumberFieldArithmetic.restrictRestrictAlgEquivMapHom_artinHomAway`
in the case `F = ℚ`, `H = E` and `K ⊆ H`, so that the compositum `HK` is `E` itself, at a prime
`𝔓` of `K` above `2`:

```text
(artinHomAway (E/K) 𝔓)|_E = artinHomAway (E/ℚ) (N_{K/ℚ} 𝔓).
```

* `2` is inert in `K`: its residue degree is `2`, since `2` has order `4` modulo `5`, so its residue
  degree in `E` is `4`, and each of the two steps of `ℚ ⊆ K ⊆ E` has degree `2`
  (`inertiaDeg_eq_two`). Hence `N_{K/ℚ} 𝔓 = (4)` (`coe_relNorm_unitOfPrime_eq_spanSingleton_four`).
* The right side sends every fifth root of unity `ζ` to `ζ ^ 4`: the Artin symbol of `(2)` in
  `E / ℚ` is `ζ ↦ ζ ^ 2`, and the norm is its square
  (`artinHomAway_idealsAwayRelNorm_apply_eq_pow_four`).
* So a Frobenius of `E / K` at any prime above `𝔓`, which is the Artin symbol of `𝔓` in `E / K`,
  acts as `ζ ↦ ζ ^ 4` (`apply_eq_pow_four_of_isArithFrobAt`): it is the nontrivial element of
  `Gal(E/K)`, complex conjugation for any embedding of `E` into `ℂ`
  (`ne_one_of_isArithFrobAt`).
* Replacing the norm by the prime `𝔓 ∩ ℤ = (2)` would give `ζ ↦ ζ ^ 2`, which has order `4` and so
  does not come from `Gal(E/K)`, a group of order `2`
  (`artinHomAway_notMem_range_restrictRestrictAlgEquivMapHom`).

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, Proposition 3.3 and Example 3.2.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField
open TauCeti.NumberFieldArithmetic
open scoped NumberField nonZeroDivisors

namespace TauCeti.Examples.CompositumArtinMap.FifthCyclotomic

variable {E K : Type*} [Field E] [NumberField E] [IsCyclotomicExtension {5} ℚ E] [IsGalois ℚ E]
  [Field K] [NumberField K] [Algebra K E]

private instance : IsGalois K E := IsGalois.tower_top_of_isGalois ℚ K E

omit [IsCyclotomicExtension {5} ℚ E] in
/-- For `K ⊆ E`, restriction `Gal(E/K) → Gal(E/ℚ)` forgets that an automorphism fixes `K`. -/
private lemma restrictRestrictAlgEquivMapHom_apply_self (σ : E ≃ₐ[K] E) (x : E) :
    restrictRestrictAlgEquivMapHom ℚ E K E σ x = σ x := by
  rw [restrictRestrictAlgEquivMapHom_eq_restrictNormal]
  simpa using AlgEquiv.restrictNormal_commutes (σ.restrictScalars ℚ) E x

omit [IsCyclotomicExtension {5} ℚ E] in
private lemma injective_restrictRestrictAlgEquivMapHom :
    Function.Injective (restrictRestrictAlgEquivMapHom ℚ E K E) := fun σ τ h ↦
  AlgEquiv.ext fun x ↦ by
    rw [← restrictRestrictAlgEquivMapHom_apply_self, h, restrictRestrictAlgEquivMapHom_apply_self]

omit [IsGalois ℚ E] in
/-- `E` has degree `2` over a quadratic subfield. -/
private lemma finrank_eq_two (hK : Module.finrank ℚ K = 2) : Module.finrank K E = 2 := by
  have h := Module.finrank_mul_finrank ℚ K E
  rw [hK, IsCyclotomicExtension.finrank (n := 5) E
    (Polynomial.cyclotomic.irreducible_rat (by norm_num))] at h
  have : Nat.totient 5 = 4 := by decide
  omega

/-- A prime of `𝓞 ℚ` containing `2` has absolute norm `2`. -/
private lemma absNorm_eq_two {v : HeightOneSpectrum (𝓞 ℚ)} (hv : (2 : 𝓞 ℚ) ∈ v.asIdeal) :
    Ideal.absNorm v.asIdeal = 2 := by
  have h2 : ((2 : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by exact_mod_cast hv
  rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd] at h2
  exact (Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_absNorm_asIdeal _)
    Nat.prime_two).mp h2

/-- The prime of `𝓞 ℚ` below a prime of `𝓞 K` containing `2` contains `2`. -/
private lemma two_mem_under {w : HeightOneSpectrum (𝓞 K)} (hw : (2 : 𝓞 K) ∈ w.asIdeal) :
    (2 : 𝓞 ℚ) ∈ (w.under (𝓞 ℚ)).asIdeal := by
  rwa [under_asIdeal, Ideal.mem_comap, map_ofNat]

omit [IsCyclotomicExtension {5} ℚ E] in
/-- At a prime `v` of `𝓞 ℚ` containing `2`, the Artin symbol in `E / ℚ` squares the fifth roots
of unity. -/
private lemma artinHomAway_apply_eq_sq (hab : ∀ σ τ : E ≃ₐ[ℚ] E, Commute σ τ)
    {S : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (hur : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S →
      ∀ (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 ℚ) Q)
    (J : idealsAway ℚ S) (v : HeightOneSpectrum (𝓞 ℚ))
    (hJ : ((J : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = v.asIdeal)
    (hv : (2 : 𝓞 ℚ) ∈ v.asIdeal) {ζ : E} (hζ : ζ ^ 5 = 1) :
    artinHomAway hab S hur J ζ = ζ ^ 2 := by
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
  obtain ⟨τ, hτ⟩ := NumberField.exists_isArithFrobAt ℚ Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  have h5 : ((5 : ℕ) : 𝓞 ℚ) ∉ v.asIdeal := by
    rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, absNorm_eq_two hv]
    decide
  rw [artinHomAway_apply_prime hab S hur J v hJ Q τ hτ,
    hτ.apply_eq_pow_absNorm_of_pow_eq_one hζ v h5 Q, absNorm_eq_two hv]

omit [IsGalois ℚ E] in
/-- A primitive fifth root of unity is not fixed by `ζ ↦ ζ ^ 4`. -/
private lemma zeta_pow_four_ne : IsCyclotomicExtension.zeta 5 ℚ E ^ 4 ≠
    IsCyclotomicExtension.zeta 5 ℚ E := fun h ↦ by
  have hζ := IsCyclotomicExtension.zeta_spec 5 ℚ E
  have h3 : IsCyclotomicExtension.zeta 5 ℚ E ^ 3 = 1 :=
    mul_left_cancel₀ (hζ.ne_zero (by norm_num)) (by rw [← pow_succ', mul_one]; exact h)
  exact absurd ((hζ.pow_eq_one_iff_dvd 3).mp h3) (by decide)

section Norm

variable (E) (hK : Module.finrank ℚ K = 2) {w : HeightOneSpectrum (𝓞 K)}
  (hw : (2 : 𝓞 K) ∈ w.asIdeal)

include E hK hw

omit [IsGalois ℚ E] in
/-- **`2` is inert in `ℚ(√5)`.** Every prime of a quadratic subfield `K` of `ℚ(ζ₅)` above `2` has
residue degree `2` over `ℚ`: the residue degree of `2` in `ℚ(ζ₅)` is the order `4` of `2` modulo
`5`, and both steps of `ℚ ⊆ K ⊆ ℚ(ζ₅)` have degree `2`. -/
theorem inertiaDeg_eq_two : w.asIdeal.inertiaDeg (𝓞 ℚ) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 E)))
  have : Q.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := by
    rw [TauCeti.NumberField.liesOver_span_natCast_iff (Ideal.IsPrime.ne_top inferInstance)]
    have h := (Ideal.mem_of_liesOver Q w.asIdeal (2 : 𝓞 K)).mp hw
    rw [map_ofNat] at h
    exact_mod_cast h
  -- The residue degree of `2` in `ℚ(ζ₅)` is the order of `2` modulo `5`.
  have h4 : Q.inertiaDeg (𝓞 ℚ) = 4 := by
    rw [Ideal.inertiaDeg_ringOfIntegers_rat_eq_int,
      IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m := 5) 2 E Q (by norm_num),
      orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 ↦ ?_⟩
    interval_cases m <;> decide
  have htower := Ideal.inertiaDeg_tower (R := 𝓞 ℚ) w.asIdeal Q
  have hfw := TauCeti.RamificationInertia.inertiaDeg_le_finrank (𝓞 ℚ) w.asIdeal
  have hfQ := TauCeti.RamificationInertia.inertiaDeg_le_finrank (𝓞 K) Q
  rw [← IsFractionRing.finrank_eq (𝓞 ℚ) ℚ (𝓞 K) K, hK] at hfw
  rw [← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E] at hfQ
  have hEK := finrank_eq_two (E := E) hK
  rw [h4] at htower
  have := w.asIdeal.inertiaDeg_pos (𝓞 ℚ)
  nlinarith

omit [IsGalois ℚ E] in
/-- The norm of a prime above `2` is the square of the prime below it. -/
private lemma relNorm_unitOfPrime_eq_sq :
    FractionalIdeal.relNorm (𝓞 ℚ) ℚ (w.unitOfPrime K) = (w.under (𝓞 ℚ)).unitOfPrime ℚ ^ 2 := by
  rw [FractionalIdeal.relNorm_unitOfPrime_eq_pow, inertiaDeg_eq_two E hK hw]

omit [IsGalois ℚ E] in
/-- **The norm of the prime of `ℚ(√5)` above `2` is `(4)`**, not `(2)`: `2` is inert in `ℚ(√5)`. -/
theorem coe_relNorm_unitOfPrime_eq_spanSingleton_four :
    ((FractionalIdeal.relNorm (𝓞 ℚ) ℚ (w.unitOfPrime K) : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) :
        FractionalIdeal (𝓞 ℚ)⁰ ℚ) = FractionalIdeal.spanSingleton _ (4 : ℚ) := by
  rw [relNorm_unitOfPrime_eq_sq E hK hw, Units.val_pow_eq_pow_val, coe_unitOfPrime,
    Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator, ← Rat.HeightOneSpectrum.absNorm_asIdeal,
    absNorm_eq_two (two_mem_under hw), FractionalIdeal.coeIdeal_span_singleton, Nat.cast_ofNat,
    map_ofNat, ← map_pow]
  norm_num

end Norm

section Artin

variable (hK : Module.finrank ℚ K = 2) {w : HeightOneSpectrum (𝓞 K)}
  (hw : (2 : 𝓞 K) ∈ w.asIdeal)

include hK hw

/-- **The right-hand side of the change of base field.** For a prime `𝔓` of the quadratic
subfield `K` of `E = ℚ(ζ₅)` above `2`, the Artin symbol in `E / ℚ` of `N_{K/ℚ} 𝔓 = (4)` sends every
fifth root of unity `ζ` to `ζ ^ 4`. -/
theorem artinHomAway_idealsAwayRelNorm_apply_eq_pow_four (hab : ∀ σ τ : E ≃ₐ[ℚ] E, Commute σ τ)
    {S : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (hur : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S →
      ∀ (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 ℚ) Q)
    {T : Finset (HeightOneSpectrum (𝓞 K))}
    (hST : ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 ℚ) ∈ S → w ∈ T) (I : idealsAway K T)
    (hI : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = w.asIdeal)
    {ζ : E} (hζ : ζ ^ 5 = 1) :
    artinHomAway hab S hur (idealsAwayRelNorm ℚ hST I) ζ = ζ ^ 4 := by
  have hwT : w ∉ T := notMem_of_coe_eq_asIdeal I.property hI
  let J : idealsAway ℚ S := ⟨(w.under (𝓞 ℚ)).unitOfPrime ℚ,
    (idealsAway_eq_closure_primes S).ge
      (Subgroup.subset_closure ⟨_, fun h ↦ hwT (hST w h), coe_unitOfPrime _ _⟩)⟩
  have hIw : (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = w.unitOfPrime K :=
    Units.ext (hI.trans (coe_unitOfPrime w K).symm)
  have hN : idealsAwayRelNorm ℚ hST I = J ^ 2 := Subtype.ext <| by
    rw [coe_idealsAwayRelNorm, hIw, relNorm_unitOfPrime_eq_sq E hK hw, SubgroupClass.coe_pow]
  have h2 := artinHomAway_apply_eq_sq hab hur J _ (coe_unitOfPrime _ _) (two_mem_under hw) hζ
  rw [hN, map_pow, sq, AlgEquiv.mul_apply, h2, map_pow, h2, ← pow_mul]

omit [IsGalois ℚ E] in
/-- **The Artin symbol of `𝔓` in `ℚ(ζ₅) / K`.** Let `𝔓` be a prime of the quadratic subfield `K`
of `E = ℚ(ζ₅)` above `2`. An arithmetic Frobenius `σ ∈ Gal(E/K)` at a prime above `𝔓`, which is
the value of `artinHomAway` at `𝔓` (`TauCeti.NumberFieldArithmetic.artinHomAway_apply_prime`),
sends every fifth root of unity `ζ` to `ζ ^ 4`.

This is computed through the change of base field: the restriction of `σ` to `Gal(E/ℚ)` is the
Artin symbol of `N_{K/ℚ} 𝔓 = (4)` in `E / ℚ`. -/
theorem apply_eq_pow_four_of_isArithFrobAt (Q : Ideal (𝓞 E)) [Q.LiesOver w.asIdeal]
    {σ : E ≃ₐ[K] E} (hσ : IsArithFrobAt (𝓞 K) σ Q) {ζ : E} (hζ : ζ ^ 5 = 1) : σ ζ = ζ ^ 4 := by
  have : IsGalois ℚ E := IsCyclotomicExtension.isGalois {5} ℚ E
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  -- The primes of `ℚ` and of `K` above `5`.
  let S := TauCeti.NumberField.heightOneSpectrumPrimesOverFinset ℚ 5
  let T := TauCeti.NumberField.heightOneSpectrumPrimesOverFinset K 5
  have hur : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S →
      ∀ (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 ℚ) Q :=
    fun v hv Q _ _ ↦ IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem E 5
      (TauCeti.NumberField.mem_heightOneSpectrumPrimesOverFinset_iff.not.mp hv) Q
  have hST : ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 ℚ) ∈ S → w ∈ T := fun w h ↦ by
    rw [TauCeti.NumberField.mem_heightOneSpectrumPrimesOverFinset_iff, under_asIdeal,
      Ideal.mem_comap, map_natCast] at h
    exact TauCeti.NumberField.mem_heightOneSpectrumPrimesOverFinset_iff.mpr h
  -- `𝔓` does not lie over `5`, since it contains `2`.
  have hwT : w ∉ T := fun h ↦ by
    have h5 := TauCeti.NumberField.mem_heightOneSpectrumPrimesOverFinset_iff.mp h
    have h1 : (1 : 𝓞 K) ∈ w.asIdeal := by
      have h := w.asIdeal.sub_mem h5 (w.asIdeal.mul_mem_left 2 hw)
      norm_num at h
      exact h
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  let I : idealsAway K T := ⟨w.unitOfPrime K, (idealsAway_eq_closure_primes T).ge
    (Subgroup.subset_closure ⟨_, hwT, coe_unitOfPrime _ _⟩)⟩
  have hab : ∀ σ τ : E ≃ₐ[ℚ] E, Commute σ τ :=
    (IsCyclotomicExtension.isMulCommutative {5} ℚ E).is_comm.comm
  have h := restrictRestrictAlgEquivMapHom_artinHomAway injective_restrictRestrictAlgEquivMapHom
    hab hur hST I
  rw [artinHomAway_apply_prime _ T _ I w (coe_unitOfPrime w K) Q σ hσ] at h
  rw [← restrictRestrictAlgEquivMapHom_apply_self, h,
    artinHomAway_idealsAwayRelNorm_apply_eq_pow_four hK hw hab hur hST I (coe_unitOfPrime w K) hζ]

omit [IsGalois ℚ E] in
/-- **The Artin symbol of `𝔓` in `ℚ(ζ₅) / K` is nontrivial**: an arithmetic Frobenius of
`ℚ(ζ₅) / K` at a prime above a prime `𝔓` of the quadratic subfield `K` above `2` is the nontrivial
element of `Gal(ℚ(ζ₅)/K)`. -/
theorem ne_one_of_isArithFrobAt (Q : Ideal (𝓞 E)) [Q.LiesOver w.asIdeal] {σ : E ≃ₐ[K] E}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) : σ ≠ 1 := by
  intro h
  have h4 := apply_eq_pow_four_of_isArithFrobAt hK hw Q hσ
    (IsCyclotomicExtension.zeta_spec 5 ℚ E).pow_eq_one
  rw [h, AlgEquiv.one_apply] at h4
  exact zeta_pow_four_ne h4.symm

omit hw in
/-- **The norm cannot be replaced by the prime below.** At the prime `v = (2)` of `𝓞 ℚ`, which is
`𝔓 ∩ ℤ` for a prime `𝔓` of the quadratic subfield `K` above `2`, the Artin symbol in `ℚ(ζ₅) / ℚ`
is `ζ ↦ ζ ^ 2`, of order `4`, so it is not the restriction of any element of `Gal(ℚ(ζ₅)/K)`, a
group of order `2`. -/
theorem artinHomAway_notMem_range_restrictRestrictAlgEquivMapHom
    (hab : ∀ σ τ : E ≃ₐ[ℚ] E, Commute σ τ) {S : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (hur : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S →
      ∀ (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 ℚ) Q)
    (J : idealsAway ℚ S) (v : HeightOneSpectrum (𝓞 ℚ))
    (hJ : ((J : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = v.asIdeal)
    (hv : (2 : 𝓞 ℚ) ∈ v.asIdeal) :
    artinHomAway hab S hur J ∉ (restrictRestrictAlgEquivMapHom ℚ E K E).range := by
  rintro ⟨φ, hφ⟩
  -- `Gal(E/K)` has order `2`, so `φ ^ 2 = 1`.
  have hφ2 : φ ^ 2 = 1 := by
    rw [← finrank_eq_two (E := E) hK, ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have h2 := artinHomAway_apply_eq_sq hab hur J v hJ hv
    (IsCyclotomicExtension.zeta_spec 5 ℚ E).pow_eq_one
  have h4 : (artinHomAway hab S hur J ^ 2) (IsCyclotomicExtension.zeta 5 ℚ E) =
      IsCyclotomicExtension.zeta 5 ℚ E ^ 4 := by
    rw [sq, AlgEquiv.mul_apply, h2, map_pow, h2, ← pow_mul]
  rw [← hφ, ← map_pow, hφ2, map_one, AlgEquiv.one_apply] at h4
  exact zeta_pow_four_ne h4.symm

end Artin

end TauCeti.Examples.CompositumArtinMap.FifthCyclotomic
