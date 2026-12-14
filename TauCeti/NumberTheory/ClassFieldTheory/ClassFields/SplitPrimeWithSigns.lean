/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.Chebotarev.Density.NormCongruence
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Splitting
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.ResidueField
import TauCeti.NumberTheory.NumberField.CMField.Unramified
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.NumberField.SignApproximation
import TauCeti.NumberTheory.NumberField.SplitsCompletely.CMField
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Split primes with prescribed signs

Let `K` be a CM field with maximal real subfield `K⁺`, containing a primitive `m`-th root of unity
`ζ` with `m > 2`, and suppose that `K / K⁺` is ramified at some finite prime. This file shows that
every narrow ideal class of `K⁺` contains infinitely many primes `𝔮` of absolute norm
`≡ 1 (mod m)`
(`TauCeti.NumberField.IsCMField.infinite_setOf_narrowClassGroup_mk0_eq_and_natCast_absNorm_eq_one`),
and that such a prime splits in `K` into two distinct conjugate primes. Since a narrow class
records the signs of a generator, every choice of signs at the real places of `K⁺` is realized by
a generator `t` of a prime of `K⁺` that splits in `K` as `(t) = P · conj P` with `P ≠ conj P`
(`TauCeti.NumberField.IsCMField.exists_split_prime_with_signs_of_isPrimitiveRoot`). The
cyclotomic fields of odd prime-power level are ramified over `K⁺` above `p`, which gives the
statement for them (`TauCeti.NumberField.IsCMField.exists_split_prime_with_signs`).

These primes are the input from which perfect skew-Hermitian lines of every CM type are built over
`ℚ(ζ_q)`: tensoring with the Hermitian line `(P, t)` changes the signs of a skew line by those of
`t`.

## The proof

Let `L` be the narrow Hilbert class field of `K⁺`, `M = L(μ_m)`, and embed `K = K⁺(ζ)` in `M` by
some `ι`, so that `η = ι ζ` is a primitive `m`-th root of unity with `η + η⁻¹ ∈ K⁺`. Since `L / K⁺`
is unramified at every finite prime and `K / K⁺` is not, `η ∉ L`. Every automorphism of `M / K⁺`
sends `η` to `η` or `η⁻¹`, and some automorphism of `M / L` inverts `η`, so each `σ ∈ Gal(L / K⁺)`
lifts to an automorphism of `M` fixing `η`. Chebotarev's theorem in `M`
(`NumberField.Chebotarev.infinite_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_one`) gives
infinitely many primes `𝔮` with Artin symbol `σ` in `L` and norm `≡ 1 (mod m)`, and the splitting
law of the narrow Hilbert class field
(`TauCeti.ClassFieldTheory.mem_frobeniusPrimeSet_narrowHilbertClassField_iff`) says that their
narrow class is the one corresponding to `σ`.

If complex conjugation fixed a prime `P` of `𝓞 K` above such a `𝔮`, it would be the
`𝔑𝔮`-power Frobenius at `P` and so would fix `ζ`, as `𝔑𝔮 ≡ 1 (mod m)`; but it inverts `ζ`. So
`P ≠ conj P`, and `𝔮 𝓞 K = P · conj P`. Finally, a prime in the narrow class of `(x)` has a
generator `t` with `t * x` totally positive (`NumberField.NarrowClassGroup.mk0_eq_mkPrincipal_iff`),
so choosing `x` with the prescribed signs by weak approximation gives the signs of `t`.

## Main results

* `TauCeti.NumberField.IsCMField.infinite_setOf_narrowClassGroup_mk0_eq_and_natCast_absNorm_eq_one`:
  every narrow class of `K⁺` contains infinitely many primes of norm `≡ 1 (mod m)`.
* `TauCeti.NumberField.IsCMField.exists_split_prime_with_signs_of_isPrimitiveRoot`: every sign
  pattern on the real embeddings of `K⁺` is that of a generator of a prime of `K⁺` not dividing
  `m` and splitting in `K` into two distinct conjugate primes.
* `TauCeti.NumberField.IsCMField.exists_split_prime_with_signs`: the same for `ℚ(ζ_{p^n})`, `p`
  odd, with the prime away from `p`.

## Implementation notes

The class fields of Tau Ceti are constructed for fields in `Type`, so the general CM results here
are stated for fields in `Type`. The cyclotomic statement holds in every universe: it is proved for
`CyclotomicField (p ^ n) ℚ` and transported along an isomorphism with `K`, which commutes with
complex conjugation (`NumberField.IsCMField.map_complexConj`).

## References

* T. Feng, S. Galatius and A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  234 (2023), Lemma 4.8 and its proof.
-/

public section

open NumberField IntermediateField
open scoped NumberField nonZeroDivisors
open IsDedekindDomain (HeightOneSpectrum)

namespace TauCeti.NumberField.IsCMField

open _root_.NumberField.IsCMField _root_.TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] [IsCMField K]

local notation3 "K⁺" => maximalRealSubfield K

/-- If `K / K⁺` ramifies at a finite prime, then no `K⁺`-embedding of `K` into an extension of the
narrow Hilbert class field `L` of `K⁺` sends a primitive `m`-th root of unity, `m > 2`, into `L`:
otherwise `K` would embed in `L` over `K⁺`, and so would be unramified over `K⁺` at every finite
prime. -/
private theorem algHom_apply_notMem_range_algebraMap_narrowHilbertClassField {m : ℕ} (hm : 2 < m)
    {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    (hram : ∃ w : HeightOneSpectrum (𝓞 K), ¬ Algebra.IsUnramifiedAt (𝓞 K⁺) w.asIdeal)
    {M : Type*} [Field M] [Algebra K⁺ M] [Algebra (narrowHilbertClassField K⁺) M]
    [IsScalarTower K⁺ (narrowHilbertClassField K⁺) M] (ι : K →ₐ[K⁺] M) :
    ι ζ ∉ Set.range (algebraMap (narrowHilbertClassField K⁺) M) := by
  rintro ⟨y, hy⟩
  obtain ⟨w, hw⟩ := hram
  apply hw
  have hint : IsIntegral K⁺ ζ := Algebra.IsIntegral.isIntegral ζ
  -- `y` is a root of the minimal polynomial of `ζ`, so `ζ ↦ y` defines `K →ₐ[K⁺] L`.
  have hroot : y ∈ (minpoly K⁺ ζ).aroots (narrowHilbertClassField K⁺) := by
    refine Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hint, ?_⟩
    apply (algebraMap (narrowHilbertClassField K⁺) M).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply, hy, Polynomial.aeval_algHom_apply,
      minpoly.aeval, map_zero]
  let j : K →ₐ[K⁺] narrowHilbertClassField K⁺ :=
    ((algHomAdjoinIntegralEquiv K⁺ hint).symm ⟨y, hroot⟩).comp
      ((equivOfEq (hζ.adjoin_eq_top_maximalRealSubfield hm)).trans topEquiv).symm.toAlgHom
  exact (fieldRange_le_narrowHilbertClassField_iff ((narrowHilbertClassField K⁺).val.comp j)).mp
    (fun _ ⟨x, hx⟩ ↦ hx ▸ (j x).property) w

/-- **Primes of norm one modulo `m` in every narrow class.** Let `K` be a CM field containing a
primitive `m`-th root of unity, `m > 2`, and ramified over `K⁺` at some finite prime. Then every
narrow ideal class of `K⁺` contains infinitely many primes of absolute norm `≡ 1 (mod m)`. -/
theorem infinite_setOf_narrowClassGroup_mk0_eq_and_natCast_absNorm_eq_one {m : ℕ} (hm : 2 < m)
    {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    (hram : ∃ w : HeightOneSpectrum (𝓞 K), ¬ Algebra.IsUnramifiedAt (𝓞 K⁺) w.asIdeal)
    (c : NarrowClassGroup K⁺) :
    {𝔮 : HeightOneSpectrum (𝓞 K⁺) |
      NarrowClassGroup.mk0 ⟨𝔮.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔮.ne_bot⟩ = c ∧
        (Ideal.absNorm 𝔮.asIdeal : ZMod m) = 1}.Infinite := by
  have : NeZero m := ⟨by omega⟩
  have : IsScalarTower K⁺ (narrowHilbertClassField K⁺)
      (CyclotomicField m (narrowHilbertClassField K⁺)) :=
    CyclotomicField.instIsScalarTower m _ _
  -- Embed `K = K⁺(ζ)` over `K⁺` in `M = L(μ_m)`, `L` the narrow Hilbert class field of `K⁺`:
  -- the minimal polynomial of `ζ` divides `X ^ m - 1`, which splits in `M`.
  obtain ⟨ι⟩ : Nonempty (K →ₐ[K⁺] CyclotomicField m (narrowHilbertClassField K⁺)) := by
    refine nonempty_algHom_of_adjoin_splits (S := {ζ}) (fun s hs ↦ ?_)
      (hζ.adjoin_eq_top_maximalRealSubfield hm)
    rw [Set.mem_singleton_iff.mp hs]
    refine ⟨Algebra.IsIntegral.isIntegral ζ, ?_⟩
    refine (IsCyclotomicExtension.splits_X_pow_sub_one (S := {m})
      (K := narrowHilbertClassField K⁺) (L := CyclotomicField m (narrowHilbertClassField K⁺))
      (Set.mem_singleton m)).of_dvd
      (Polynomial.map_ne_zero (Polynomial.X_pow_sub_C_ne_zero (NeZero.pos m) 1)) ?_
    have h := Polynomial.map_dvd (algebraMap K⁺ (CyclotomicField m (narrowHilbertClassField K⁺)))
      (minpoly.dvd K⁺ ζ (p := Polynomial.X ^ m - 1) (by simp [hζ.pow_eq_one]))
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] at h ⊢
    exact h
  refine (Chebotarev.infinite_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_one
    (hζ.map_of_injective ι.injective)
    (a := ⟨ζ + ζ⁻¹, add_inv_mem_maximalRealSubfield_of_pow_eq_one (NeZero.ne m) hζ.pow_eq_one⟩)
    ?_ (algHom_apply_notMem_range_algebraMap_narrowHilbertClassField hm hζ hram ι)
    (narrowHilbertClassArtinEquiv K⁺ c)).mono ?_
  · rw [← ι.commutes, Algebra.algebraMap_ofSubsemiring_apply]
    simp
  · rintro 𝔮 ⟨h𝔮, hN⟩
    exact ⟨(narrowHilbertClassArtinEquiv K⁺).injective
      (mem_frobeniusPrimeSet_narrowHilbertClassField_iff.mp h𝔮), hN⟩

/-- **Split primes with prescribed signs in a CM field.** Let `K` be a CM field containing a
primitive `m`-th root of unity, `m > 2`, and ramified over `K⁺` at some finite prime. For every
choice of signs `ε τ` at the real embeddings `τ` of `K⁺` there is a nonzero `t ∈ 𝓞 K⁺` with
`ε τ * τ t > 0` for all `τ`, generating a prime of `𝓞 K⁺` not containing `m`, such that
`t 𝓞 K = P · conj P` for a prime `P ≠ conj P` of `𝓞 K`. -/
theorem exists_split_prime_with_signs_of_isPrimitiveRoot {m : ℕ} (hm : 2 < m) {ζ : K}
    (hζ : IsPrimitiveRoot ζ m)
    (hram : ∃ w : HeightOneSpectrum (𝓞 K), ¬ Algebra.IsUnramifiedAt (𝓞 K⁺) w.asIdeal)
    (ε : (K⁺ →+* ℝ) → ℤˣ) :
    ∃ t : 𝓞 K⁺, t ≠ 0 ∧ (∀ τ : K⁺ →+* ℝ, 0 < ((ε τ : ℤ) : ℝ) * τ t) ∧
      (Ideal.span {t}).IsPrime ∧ (m : 𝓞 K⁺) ∉ Ideal.span {t} ∧
      ∃ P : Ideal (𝓞 K), P ≠ ⊥ ∧ P.IsPrime ∧ P ≠ P.map (ringOfIntegersComplexConj K) ∧
        (Ideal.span {t}).map (algebraMap (𝓞 K⁺) (𝓞 K)) =
          P * P.map (ringOfIntegersComplexConj K) := by
  have : NeZero m := ⟨by omega⟩
  -- An element `x` of `K⁺` with the prescribed signs, by weak approximation at the real places.
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_forall_isReal_pos (K := K⁺)
    (fun w ↦ ((ε (InfinitePlace.embedding_of_isReal w.property) : ℤ) : ℝ)) (fun w ↦ by simp)
  -- A prime `𝔮` of norm `≡ 1 (mod m)` in the narrow class of `(x)`, not containing `m`.
  obtain ⟨𝔮, ⟨h𝔮c, h𝔮N⟩, h𝔮m⟩ :=
    ((infinite_setOf_narrowClassGroup_mk0_eq_and_natCast_absNorm_eq_one hm hζ hram
      (NarrowClassGroup.mkPrincipal (Units.mk0 x hx0))).sdiff
      (TauCeti.finite_setOf_mem_asIdeal (Nat.cast_ne_zero.mpr (NeZero.ne m)))).nonempty
  obtain ⟨t, ht, hpos⟩ := NarrowClassGroup.mk0_eq_mkPrincipal_iff.mp h𝔮c
  -- The ideal underlying `⟨𝔮.asIdeal, _⟩ : (Ideal (𝓞 K⁺))⁰` is `𝔮.asIdeal` by definition.
  replace ht : 𝔮.asIdeal = Ideal.span {t} := ht
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact 𝔮.ne_bot (by simpa using ht)
  refine ⟨t, ht0, fun τ ↦ ?_, ht ▸ 𝔮.isPrime, ht ▸ h𝔮m, ?_⟩
  · -- `t` has the signs of `x`, since `t * x` is totally positive.
    obtain ⟨w, hw, rfl⟩ := InfinitePlace.exists_embedding_of_isReal_eq τ
    have h1 := hx ⟨w, hw⟩
    have h2 := isTotallyPositive_iff.mp hpos w hw
    rw [map_mul] at h2
    simp only [Units.val_mk0] at h1 h2
    nlinarith [sq_nonneg (InfinitePlace.embedding_of_isReal hw x), mul_pos h1 h2]
  · -- A prime `P` above `𝔮` is not fixed by conjugation, so `𝔮 𝓞 K = P · conj P`.
    obtain ⟨P, hPmax, hPover⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) 𝔮.asIdeal
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔮.ne_bot P
    have hunder : P.under (𝓞 K⁺) = 𝔮.asIdeal := Ideal.LiesOver.over.symm
    have hmP : (m : 𝓞 K) ∉ P := fun h ↦ h𝔮m <| by
      rw [Set.mem_ofPred_eq, ← hunder, Ideal.mem_comap, map_natCast]
      exact h
    have hne := map_ringOfIntegersComplexConj_ne_of_natCast_absNorm_eq_one hm hζ P hmP
      (by rw [hunder]; exact h𝔮N)
    refine ⟨P, hP0, inferInstance, Ne.symm hne, ?_⟩
    rw [← ht, ← hunder]
    exact Ideal.map_under_eq_mul_map_ringOfIntegersComplexConj P hP0 hne

/-- The conclusion of `exists_split_prime_with_signs` transports along a ring isomorphism
`e : F ≃+* K` of CM fields: `e` restricts to the maximal real subfields, where it carries signs and
principal primes, and it commutes with complex conjugation. -/
private theorem exists_split_prime_with_signs_of_ringEquiv {F K : Type*} [Field F] [NumberField F]
    [IsCMField F] [Field K] [NumberField K] [IsCMField K] (q : ℕ) (e : F ≃+* K)
    (hF : ∀ ε : (maximalRealSubfield F →+* ℝ) → ℤˣ, ∃ t : 𝓞 (maximalRealSubfield F),
      t ≠ 0 ∧ (∀ τ : maximalRealSubfield F →+* ℝ,
        0 < ((ε τ : ℤ) : ℝ) * τ (t : maximalRealSubfield F)) ∧
      (Ideal.span ({t} : Set (𝓞 (maximalRealSubfield F)))).IsPrime ∧
      (q : 𝓞 (maximalRealSubfield F)) ∉ Ideal.span {t} ∧
      ∃ P : Ideal (𝓞 F), P ≠ ⊥ ∧ P.IsPrime ∧
        P ≠ P.map (IsCMField.ringOfIntegersComplexConj F).toRingHom ∧
        (Ideal.span ({t} : Set (𝓞 (maximalRealSubfield F)))).map
            (algebraMap (𝓞 (maximalRealSubfield F)) (𝓞 F)) =
          P * P.map (IsCMField.ringOfIntegersComplexConj F).toRingHom)
    (ε : (maximalRealSubfield K →+* ℝ) → ℤˣ) :
    ∃ t : 𝓞 (maximalRealSubfield K),
      t ≠ 0 ∧ (∀ τ : maximalRealSubfield K →+* ℝ,
        0 < ((ε τ : ℤ) : ℝ) * τ (t : maximalRealSubfield K)) ∧
      (Ideal.span ({t} : Set (𝓞 (maximalRealSubfield K)))).IsPrime ∧
      (q : 𝓞 (maximalRealSubfield K)) ∉ Ideal.span {t} ∧
      ∃ P : Ideal (𝓞 K), P ≠ ⊥ ∧ P.IsPrime ∧
        P ≠ P.map (IsCMField.ringOfIntegersComplexConj K).toRingHom ∧
        (Ideal.span ({t} : Set (𝓞 (maximalRealSubfield K)))).map
            (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) =
          P * P.map (IsCMField.ringOfIntegersComplexConj K).toRingHom := by
  let e₀ : maximalRealSubfield F ≃+* maximalRealSubfield K :=
    e.restrict _ _ fun x ↦ by
      rw [← map_maximalRealSubfield e, Subfield.mem_map]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy⟩
  let eO := RingOfIntegers.mapRingEquiv e
  let eO₀ := RingOfIntegers.subfieldMapRingEquiv e (map_maximalRealSubfield e)
  obtain ⟨t, ht0, hsign, hprime, hq, P, hP0, hP, hne, hsplit⟩ :=
    hF fun τ ↦ ε (τ.comp e₀.symm.toRingHom)
  have hconj : (ringOfIntegersComplexConj K).toRingHom.comp (eO : 𝓞 F →+* 𝓞 K) =
      (eO : 𝓞 F →+* 𝓞 K).comp (ringOfIntegersComplexConj F).toRingHom :=
    RingHom.ext fun x ↦ RingOfIntegers.ext <| by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        AlgEquiv.coe_toRingEquiv, coe_ringOfIntegersComplexConj, eO,
        RingOfIntegers.mapRingEquiv_apply]
      exact (map_complexConj (e : F →+* K) (x : F)).symm
  have halg : (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)).comp (eO₀ : _ →+* _) =
      (eO : 𝓞 F →+* 𝓞 K).comp (algebraMap (𝓞 (maximalRealSubfield F)) (𝓞 F)) :=
    RingHom.ext (RingOfIntegers.algebraMap_subfieldMapRingEquiv e _)
  have hspan : Ideal.span {eO₀ t} = (Ideal.span {t}).map (eO₀ : _ →+* _) := by
    rw [Ideal.map_span, Set.image_singleton, RingHom.coe_coe]
  have hmapconj : (P.map (eO : 𝓞 F →+* 𝓞 K)).map (ringOfIntegersComplexConj K).toRingHom =
      (P.map (ringOfIntegersComplexConj F).toRingHom).map (eO : 𝓞 F →+* 𝓞 K) := by
    rw [Ideal.map_map, Ideal.map_map, hconj]
  refine ⟨eO₀ t, eO₀.map_ne_zero_iff.mpr ht0, fun τ ↦ ?_, hspan ▸ Ideal.map_isPrime_of_equiv _,
    fun h ↦ hq ?_, P.map (eO : 𝓞 F →+* 𝓞 K),
    (Ideal.map_eq_bot_iff_of_injective eO.injective).not.mpr hP0, Ideal.map_isPrime_of_equiv _,
    ?_, ?_⟩
  · have h := hsign (τ.comp e₀.toRingHom)
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.comp_assoc, RingEquiv.comp_symm,
      RingHomCompTriple.comp_eq, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply] at h
    have ht : (eO₀ t : maximalRealSubfield K) = e₀ t := Subtype.ext <|
      (RingOfIntegers.subfieldMapRingEquiv_apply e _ t).trans (e.restrict_apply_coe _ _ _ _).symm
    rwa [ht]
  · rwa [hspan, Ideal.map_comap_of_equiv, Ideal.mem_comap, map_natCast] at h
  · rw [hmapconj]
    refine fun h ↦ hne ?_
    have h' := congrArg (Ideal.map (eO.symm : 𝓞 K →+* 𝓞 F)) h
    rwa [Ideal.map_of_equiv, Ideal.map_of_equiv] at h'
  · rw [hspan, Ideal.map_map, halg, ← Ideal.map_map, hsplit, Ideal.map_mul, hmapconj]

/-- **Split primes with prescribed signs in an odd prime-power cyclotomic field.** Let `K` be the
`p ^ n`-th cyclotomic field, `p` an odd prime and `n ≥ 1`. Every choice of signs `ε τ` at the real
embeddings `τ` of its maximal real subfield `K⁺` is realized by a nonzero `t ∈ 𝓞 K⁺`,
`ε τ * τ t > 0`, generating a prime of `𝓞 K⁺` away from `p` that splits in `K` into two distinct
conjugate primes: `t 𝓞 K = P · conj P` with `P ≠ conj P`. -/
theorem exists_split_prime_with_signs (p n : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hn : 0 < n)
    (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension ({p ^ n} : Set ℕ) ℚ K] [IsCMField K]
    (ε : (maximalRealSubfield K →+* ℝ) → ℤˣ) :
    ∃ t : 𝓞 (maximalRealSubfield K),
      t ≠ 0 ∧
      (∀ τ : maximalRealSubfield K →+* ℝ,
        0 < ((ε τ : ℤ) : ℝ) * τ (t : maximalRealSubfield K)) ∧
      (Ideal.span ({t} : Set (𝓞 (maximalRealSubfield K)))).IsPrime ∧
      (p : 𝓞 (maximalRealSubfield K)) ∉ Ideal.span {t} ∧
      ∃ P : Ideal (𝓞 K), P ≠ ⊥ ∧ P.IsPrime ∧
        P ≠ P.map (IsCMField.ringOfIntegersComplexConj K).toRingHom ∧
        (Ideal.span ({t} : Set (𝓞 (maximalRealSubfield K)))).map
            (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) =
          P * P.map (IsCMField.ringOfIntegersComplexConj K).toRingHom := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hm : 2 < p ^ (k + 1) :=
    lt_of_lt_of_le (lt_of_le_of_ne hp.two_le (Ne.symm hodd)) (Nat.le_self_pow (by omega) p)
  -- The class fields need a field in `Type`, so work in `F = ℚ(ζ_{p ^ (k + 1)})`, which is one,
  -- and transport the result along an isomorphism `F ≃+* K`.
  let F := CyclotomicField (p ^ (k + 1)) ℚ
  have : NeZero (p ^ (k + 1)) := ⟨by omega⟩
  have : IsCyclotomicExtension {p ^ (k + 1)} ℚ F := CyclotomicField.isCyclotomicExtension _ _
  have : IsCMField F := IsCyclotomicExtension.Rat.isCMField F ⟨_, Set.mem_singleton _, hm⟩
  refine exists_split_prime_with_signs_of_ringEquiv p
    (IsCyclotomicExtension.algEquiv {p ^ (k + 1)} ℚ F K).toRingEquiv (fun ε ↦ ?_) ε
  have hζ := IsCyclotomicExtension.zeta_spec (p ^ (k + 1)) ℚ F
  simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, Ideal.map_coe]
  -- `F` is ramified over its maximal real subfield at the prime `(ζ - 1)` above `p`.
  obtain ⟨t, ht0, hsign, hprime, hm', hP⟩ := exists_split_prime_with_signs_of_isPrimitiveRoot hm hζ
    ⟨⟨_, IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one p k hζ,
      IsCyclotomicExtension.Rat.span_zeta_sub_one_ne_bot p k hζ⟩,
      not_isUnramifiedAt_span_zeta_sub_one hζ⟩ ε
  refine ⟨t, ht0, hsign, hprime, fun h ↦ hm' ?_, hP⟩
  simpa only [Nat.cast_pow] using Ideal.pow_mem_of_mem _ h _ (Nat.succ_pos k)

end TauCeti.NumberField.IsCMField
