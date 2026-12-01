/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.Crossing.CompositumFrobenius
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Galois
import TauCeti.NumberTheory.Cyclotomic.OddLevel
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Chebotarev.CyclotomicRamification
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification

/-!
# Cyclotomic Frobenius fibres and arithmetic progressions

Away from the cyclotomic level, the fibre of an automorphism is the set of primes whose norm
reduces to its cyclotomic character. This identifies the arithmetic Frobenius convention with
arithmetic progressions: the residue is the character itself, not its inverse.

For a cyclotomic extension of `ℚ` of nonzero level `n` with `n % 4 ≠ 2`, the identification
holds at every prime: primes dividing the level ramify and their residues are not units.
At levels twice an odd number, `2` is unramified and the same exact description holds after
reducing the norm and the tag modulo the odd half-level. In particular,
the four Frobenius fibres of `ℚ(ζ₅)` are precisely the four invertible residue classes modulo five.
At every nonzero level the symmetric difference is finite, which suffices to transfer density
from Frobenius fibres to arithmetic progressions.

The same computation in any Galois extension containing a primitive `m`-th root of unity gives
`natCast_absNorm_eq_of_mem_frobeniusPrimeSet`: away from `m`, the primes of the Frobenius fibre of
`σ` have norm congruent modulo `m` to that of any prime, possibly ramified, at which `σ` is a
Frobenius.

## References

* L. Washington, *Introduction to Cyclotomic Fields*, Chapter 2.
* The Frobenius computation is the existing
  `mem_frobeniusPrimeSet_mk_iff_restrictNormal_autToPow`, specialized to a trivial lower extension.
-/

public section

open NumberField IsDedekindDomain
open IsCyclotomicExtension

namespace NumberField.Chebotarev

section Cyclotomic

variable {K : Type*} [Field K] [NumberField K] {m : ℕ} [NeZero m]
  {F : Type*} [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
  [IsCyclotomicExtension {m} K F]

/-- Away from the level, the cyclotomic Frobenius fibre is characterized by the norm modulo
that level. Unramifiedness follows from the condition on the level. -/
theorem mem_frobeniusPrimeSet_mk_iff_autToPow_eq_absNorm {ζ : F} (hζ : IsPrimitiveRoot ζ m)
    (σ : F ≃ₐ[K] F) {𝔭 : HeightOneSpectrum (𝓞 K)} (hm : (m : 𝓞 K) ∉ 𝔭.asIdeal) :
    𝔭 ∈ frobeniusPrimeSet K F (ConjClasses.mk σ) ↔
      (hζ.autToPow K σ : ZMod m) = Ideal.absNorm 𝔭.asIdeal := by
  have hur (Q : Ideal (𝓞 F)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal] :
      Algebra.IsUnramifiedAt (𝓞 K) Q :=
    IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem F m hm Q
  rw [mem_frobeniusPrimeSet_mk_iff_restrictNormal_autToPow (L := K) hm hur hζ]
  exact and_iff_right (mem_frobeniusPrimeSet_self 𝔭 _)

end Cyclotomic

section Congruence

variable {K N : Type*} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N]
  [IsGalois K N] {m : ℕ} [NeZero m]

/-- **The primes of a Frobenius fibre are congruent modulo the level.** Let `N / K` be Galois,
let `ζ ∈ N` be a primitive `m`-th root of unity, and let `σ` be an arithmetic Frobenius at a prime
`Q₀` of `𝓞 N` above a prime `𝔭₀` of `𝓞 K` not dividing `m`; `𝔭₀` may be ramified in `N`. Every
prime `𝔭` not dividing `m` in the Frobenius fibre of `σ` has norm congruent to that of `𝔭₀`
modulo `m`: `σ` raises `ζ` to both norms. -/
theorem natCast_absNorm_eq_of_mem_frobeniusPrimeSet {ζ : N} (hζ : IsPrimitiveRoot ζ m)
    {𝔭₀ : HeightOneSpectrum (𝓞 K)} (hm₀ : (m : 𝓞 K) ∉ 𝔭₀.asIdeal) (Q₀ : Ideal (𝓞 N))
    [Q₀.LiesOver 𝔭₀.asIdeal] {σ : N ≃ₐ[K] N} (hσ : IsArithFrobAt (𝓞 K) σ Q₀)
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∈ frobeniusPrimeSet K N (ConjClasses.mk σ))
    (hm : (m : 𝓞 K) ∉ 𝔭.asIdeal) :
    (Ideal.absNorm 𝔭.asIdeal : ZMod m) = Ideal.absNorm 𝔭₀.asIdeal := by
  obtain ⟨⟨Q, hQ⟩, hσQ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔭
  have := hQ.2
  rw [← hσQ.autToPow_eq_absNorm hζ 𝔭 hm Q, hσ.autToPow_eq_absNorm hζ 𝔭₀ hm₀ Q₀]

end Congruence

variable (F : Type*) [Field F] [NumberField F] (n : ℕ) [NeZero n]
  [IsCyclotomicExtension {n} ℚ F]

variable [IsGalois ℚ F]

/-- Away from the level, a prime of `𝓞 ℚ` lies in the cyclotomic Frobenius fibre tagged by a
unit `a` modulo `n` exactly when its norm is congruent to `a` modulo `n`. -/
theorem mem_frobeniusPrimeSet_galEquivZMod_symm_iff {𝔭 : HeightOneSpectrum (𝓞 ℚ)}
    (hm : (n : 𝓞 ℚ) ∉ 𝔭.asIdeal) (a : (ZMod n)ˣ) :
    𝔭 ∈ frobeniusPrimeSet ℚ F (ConjClasses.mk ((Rat.galEquivZMod n F).symm a)) ↔
      (Ideal.absNorm 𝔭.asIdeal : ZMod n) = a := by
  rw [mem_frobeniusPrimeSet_mk_iff_autToPow_eq_absNorm (zeta_spec n ℚ F) _ hm,
    (zeta_spec n ℚ F).autToPow_eq_unitsMap_galEquivZMod dvd_rfl,
    ZMod.unitsMap_self, MonoidHom.id_apply, MulEquiv.apply_symm_apply, eq_comm]

/-- At a nonzero level not congruent to two modulo four, a cyclotomic Frobenius fibre over
`ℚ` is exactly an invertible arithmetic progression. Primes dividing the level belong to neither
side. -/
-- Rewrite before simp expands the inverse cyclotomic Galois equivalence.
@[simp↓]
theorem frobeniusPrimeSet_galEquivZMod_symm_eq_setOf_natCast_absNorm_eq (hn : n % 4 ≠ 2)
    (a : (ZMod n)ˣ) :
    frobeniusPrimeSet ℚ F (ConjClasses.mk ((Rat.galEquivZMod n F).symm a)) =
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | (Ideal.absNorm 𝔭.asIdeal : ZMod n) = a} := by
  ext 𝔭
  by_cases hm : (n : 𝓞 ℚ) ∈ 𝔭.asIdeal
  · have hram : 𝔭 ∉ frobeniusPrimeSet ℚ F
        (ConjClasses.mk ((Rat.galEquivZMod n F).symm a)) := fun h ↦
      frobeniusPrimeSet_subset_compl_ramifiedPrimes _ h
        (mem_ramifiedPrimes_of_natCast_mem F n (fun h2 ↦ by
          have := (Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd 𝔭).mp hm
          rw [h2] at this
          omega) hm)
    refine iff_of_false hram fun ha ↦ ?_
    have hcop := (ZMod.isUnit_iff_coprime (Ideal.absNorm 𝔭.asIdeal) n).mp
      (ha.symm ▸ a.isUnit)
    have hdvd := (Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd 𝔭).mp hm
    exact ((Rat.HeightOneSpectrum.prime_absNorm_asIdeal 𝔭).coprime_iff_not_dvd.mp hcop) hdvd
  · rw [mem_frobeniusPrimeSet_galEquivZMod_symm_iff F n hm, Set.mem_ofPred_eq]

/-- At a level congruent to two modulo four, the cyclotomic Frobenius fibre is the arithmetic
progression modulo the odd half-level, with its tag reduced accordingly. This includes the prime
above two: for instance, the fibre tagged by `5` at level `6` contains the prime of norm `2`. -/
theorem frobeniusPrimeSet_galEquivZMod_symm_eq_setOf_natCast_absNorm_div_two
    (hn : n % 4 = 2) (a : (ZMod n)ˣ) :
    frobeniusPrimeSet ℚ F (ConjClasses.mk ((Rat.galEquivZMod n F).symm a)) =
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | (Ideal.absNorm 𝔭.asIdeal : ZMod (n / 2)) =
        (a : ZMod n).cast} := by
  have : NeZero (n / 2) := ⟨by omega⟩
  have := singleton_div_two_of_mod_four_eq_two (A := ℚ) (B := F) hn
  have hdvd : n / 2 ∣ n := ⟨2, by omega⟩
  let σ := (Rat.galEquivZMod n F).symm a
  have htag : Rat.galEquivZMod (n / 2) F σ = ZMod.unitsMap hdvd a := by
    have hζ := zeta_spec (n / 2) ℚ F
    have h := hζ.autToPow_eq_unitsMap_galEquivZMod hdvd σ
    simpa only [hζ.autToPow_eq_unitsMap_galEquivZMod dvd_rfl, ZMod.unitsMap_self,
      MonoidHom.id_apply, σ, MulEquiv.apply_symm_apply] using h
  have h := frobeniusPrimeSet_galEquivZMod_symm_eq_setOf_natCast_absNorm_eq F (n / 2)
    (by omega) (Rat.galEquivZMod (n / 2) F σ)
  rw [MulEquiv.symm_apply_apply] at h
  simpa only [htag, ZMod.unitsMap_val] using h

/-- At every nonzero level, the cyclotomic Frobenius fibre differs from its arithmetic
progression at only finitely many primes. This includes levels congruent to two modulo four,
where the prime above two can lie in the Frobenius fibre without lying in the progression. -/
theorem finite_symmDiff_frobeniusPrimeSet_galEquivZMod_symm (a : (ZMod n)ˣ) :
    (symmDiff
      (frobeniusPrimeSet ℚ F (ConjClasses.mk ((Rat.galEquivZMod n F).symm a)))
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | (Ideal.absNorm 𝔭.asIdeal : ZMod n) = a}).Finite := by
  have hn : Ideal.span {(n : 𝓞 ℚ)} ≠ ⊥ := by
    simpa using (NeZero.ne (n : 𝓞 ℚ))
  refine (Ideal.finite_factors hn).subset fun 𝔭 h𝔭 ↦ ?_
  rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
  by_contra hm
  have hiff := mem_frobeniusPrimeSet_galEquivZMod_symm_iff F n hm a
  rcases h𝔭 with ⟨hmem, hnot⟩ | ⟨hmem, hnot⟩
  · exact hnot (hiff.mp hmem)
  · exact hnot (hiff.mpr hmem)

end NumberField.Chebotarev
