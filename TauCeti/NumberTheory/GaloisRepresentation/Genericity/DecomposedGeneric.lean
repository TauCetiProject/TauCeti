/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Genericity.StrongGenericPrimes
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.PrimesCongruent
import TauCeti.NumberTheory.Chebotarev.SplitsCompletely
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.NumberTheory.NumberField.SplittingField

/-!
# Decomposed generic primes

Let `F` be a number field, `k` a field and `r : Gal(L/F) → GL_n(k)` a representation of the
Galois group of a finite Galois extension `L / F`; every continuous representation of the
absolute Galois group of `F` on a finite-dimensional vector space over a finite field factors
through such a finite quotient. Following Allen, Calegari, Caraiani, Gee, Helm, Le Hung, Newton,
Scholze, Taylor and Thorne, a rational prime `p` is *decomposed generic* for `r` if `p` is a unit
in `k`, `p` splits completely in `F`, and at every prime `Q` of `L` above `p` the inertia group
acts trivially and the eigenvalues `α₁, …, αₙ` of a Frobenius element at `Q`, listed with
multiplicity, satisfy `αᵢ / αⱼ ≠ p` for `i ≠ j` (`MonoidHom.IsGenericAt`). Since `p` splits
completely, the residue fields of `F` above `p` have `p` elements, so `p` is the residue
cardinality in the local genericity condition at every such prime. The representation is
*decomposed generic* if some prime is.

This is the hypothesis on residual representations under which those authors control the
torsion in the cohomology of locally symmetric spaces for `GL_n` over CM fields. The main result
of this file is that one witness produces infinitely many: if `k` has positive characteristic
`ℓ`, the set of decomposed generic primes for `r` is either empty or infinite.

The proof is the Chebotarev argument of ACC+ Lemma 4.3.2. Embed `L` in a finite Galois extension
`N / ℚ` containing the `ℓ`-th roots of unity, and let `σ ∈ Gal(N/ℚ)` be a Frobenius element at a
prime of `N` above a witness `p`. Every rational prime `p' ≠ ℓ` unramified in `N` whose
Frobenius class is that of `σ` is again a witness:

* the decomposition groups above `p` fix `F` because `p` splits completely in `F`, so the
  conjugates of `σ`, which generate the decomposition groups above `p'`, fix `F` too, and `p'`
  splits completely in `F`;
* the Frobenius elements of `L / F` above `p'` are restrictions of conjugates of `σ`, hence
  Frobenius elements above `p`, at which the eigenvalue condition holds;
* `σ` raises the `ℓ`-th roots of unity both to the `p`-th and to the `p'`-th power, so
  `p ≡ p' (mod ℓ)` and the two primes are the same element of `k`.

The Chebotarev density theorem provides infinitely many such `p'`. The ramified prime `p` itself
need not lie in this Frobenius fibre: only the residue action of `σ` at one prime above `p` is
used.

Caraiani and Scholze use the stronger local condition (`MonoidHom.IsStronglyGenericPrime`), which
also asks the Frobenius eigenvalues to be pairwise distinct. A rational prime is *completely split
and strongly generic* for `r` if it splits completely in `F` and `r` is strongly generic at every
prime of `F` above it. The same argument shows that one such prime gives infinitely many; this is
how they choose an auxiliary prime outside any finite set.

## Main definitions

* `MonoidHom.IsDecomposedGenericPrime r p`: the rational prime `p` is decomposed generic for
  `r : Gal(L/F) →* GL n k`.
* `MonoidHom.IsDecomposedGeneric r`: some rational prime is decomposed generic for `r`.
* `MonoidHom.IsCompletelySplitStronglyGenericPrime r p`: the rational prime `p` splits completely
  in `F` and `r` is strongly generic at every prime of `F` above `p`.

## Main results

* `MonoidHom.IsDecomposedGenericPrime.absNorm_eq`: the primes of `F` above a decomposed generic
  prime `p` have norm `p`.
* `MonoidHom.isDecomposedGenericPrime_map_iff`: the condition is invariant under extension of
  the coefficient field.
* `MonoidHom.IsDecomposedGenericPrime.absNorm_of_mem_frobeniusPrimeSet`: the primes in the
  Frobenius fibre of a Frobenius element above a decomposed generic prime, in a Galois extension
  of `ℚ` containing `L` and the `ℓ`-th roots of unity, are decomposed generic, except `ℓ`.
* `MonoidHom.IsDecomposedGeneric.infinite_setOf_isDecomposedGenericPrime`: in positive
  characteristic, a decomposed generic representation has infinitely many decomposed generic
  primes.
* `MonoidHom.IsDecomposedGeneric.exists_isDecomposedGenericPrime_notMem`: so witnesses can avoid
  any finite set of primes.
* `MonoidHom.isCompletelySplitStronglyGenericPrime_iff_forall_isStronglyGenericAt`: the strong
  condition read at the primes of `L` above `p`.
* `MonoidHom.IsCompletelySplitStronglyGenericPrime.isDecomposedGenericPrime`: the strong condition
  implies the weak one.
* `IsCompletelySplitStronglyGenericPrime.infinite_setOf_isCompletelySplitStronglyGenericPrime`
  (in `MonoidHom`): one completely split strongly generic prime gives infinitely many.
* `IsCompletelySplitStronglyGenericPrime.exists_isCompletelySplitStronglyGenericPrime_notMem`
  (in `MonoidHom`): so they can avoid any finite set of primes.

## References

* P. B. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. V. Le Hung, J. Newton, P. Scholze,
  R. Taylor, J. A. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023),
  Definition 4.3.1 and Lemma 4.3.2.
* A. Caraiani and P. Scholze, *On the generic part of the cohomology of compact unitary Shimura
  varieties*, Ann. of Math. 186 (2017), Definition 1.9, Theorem 1.1 and Remark 6.3.2.
-/

public section

open Ideal IsDedekindDomain Module NumberField

namespace MonoidHom

variable {F L k n : Type*} [Field F] [NumberField F] [Field L] [Algebra F L] [Field k] [Fintype n]
  [DecidableEq n]

/-- A rational prime `p` is **decomposed generic** for a representation `r : Gal(L/F) →* GL n k`
if `p` is a unit in `k`, `p` splits completely in `F` (there are `[F : ℚ]` primes of `𝓞 F` above
`p`), and at every prime `Q` of `𝓞 L` above `p` the representation is generic at `p` with respect
to the inertia group of `Q`, at every arithmetic Frobenius element of `Gal(L/F)` at `Q`
(`MonoidHom.IsGenericAt`): the inertia group acts trivially, and no ratio of two eigenvalues of
the Frobenius matrix, listed with multiplicity, is `p`.

Complete splitting makes `p` the residue cardinality at every prime of `F` above `p`. Testing
arithmetic rather than geometric Frobenius elements gives the same condition
(`MonoidHom.isGenericAt_inv_iff`). -/
def IsDecomposedGenericPrime (r : Gal(L/F) →* GL n k) (p : ℕ) : Prop :=
  p.Prime ∧ (p : k) ≠ 0 ∧ ((span {(p : ℤ)}).primesOver (𝓞 F)).ncard = finrank ℚ F ∧
    ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})] (σ : Gal(L/F)),
      IsArithFrobAt (𝓞 F) σ Q → r.IsGenericAt (Q.inertia Gal(L/F)) σ p

/-- A representation `r : Gal(L/F) →* GL n k` is **decomposed generic** if some rational prime is
decomposed generic for it (`MonoidHom.IsDecomposedGenericPrime`). -/
def IsDecomposedGeneric (r : Gal(L/F) →* GL n k) : Prop :=
  ∃ p, r.IsDecomposedGenericPrime p

variable {r : Gal(L/F) →* GL n k} {p : ℕ}

/-- The defining condition of `MonoidHom.IsDecomposedGeneric`. -/
theorem isDecomposedGeneric_iff : r.IsDecomposedGeneric ↔ ∃ p, r.IsDecomposedGenericPrime p :=
  Iff.rfl

/-- A decomposed generic prime is prime. -/
theorem IsDecomposedGenericPrime.prime (h : r.IsDecomposedGenericPrime p) : p.Prime :=
  h.1

/-- A decomposed generic prime is a unit in the coefficient field: it differs from its
characteristic. -/
theorem IsDecomposedGenericPrime.natCast_ne_zero (h : r.IsDecomposedGenericPrime p) :
    (p : k) ≠ 0 :=
  h.2.1

/-- A decomposed generic prime splits completely in `F`. -/
theorem IsDecomposedGenericPrime.ncard_primesOver_eq_finrank (h : r.IsDecomposedGenericPrime p) :
    ((span {(p : ℤ)}).primesOver (𝓞 F)).ncard = finrank ℚ F :=
  h.2.2.1

/-- The primes of `F` above a decomposed generic prime `p` have absolute norm `p`: `p` is the
residue cardinality in the local genericity conditions. -/
theorem IsDecomposedGenericPrime.absNorm_eq (h : r.IsDecomposedGenericPrime p)
    (𝔮 : Ideal (𝓞 F)) [𝔮.IsPrime] [𝔮.LiesOver (span {(p : ℤ)})] : absNorm 𝔮 = p :=
  absNorm_eq_of_ncard_primesOver_eq_finrank 𝔮 h.ncard_primesOver_eq_finrank

/-- The defining conditions of `MonoidHom.IsDecomposedGenericPrime`. -/
theorem isDecomposedGenericPrime_iff :
    r.IsDecomposedGenericPrime p ↔
      p.Prime ∧ (p : k) ≠ 0 ∧ ((span {(p : ℤ)}).primesOver (𝓞 F)).ncard = finrank ℚ F ∧
        ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})] (σ : Gal(L/F)),
          IsArithFrobAt (𝓞 F) σ Q → r.IsGenericAt (Q.inertia Gal(L/F)) σ p :=
  Iff.rfl

/-- At every prime `Q` of `L` above a decomposed generic prime `p`, the representation is generic
at `p` with respect to the inertia group of `Q`, at every arithmetic Frobenius element at `Q`. -/
theorem IsDecomposedGenericPrime.isGenericAt (h : r.IsDecomposedGenericPrime p)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})] {σ : Gal(L/F)}
    (hσ : IsArithFrobAt (𝓞 F) σ Q) : r.IsGenericAt (Q.inertia Gal(L/F)) σ p :=
  h.2.2.2 Q σ hσ

/-- **Decomposed genericity is invariant under extension of scalars.** A rational prime is
decomposed generic for `r` exactly when it is decomposed generic for `r` with coefficients
extended to a field extension `K` of `k`. -/
@[simp]
theorem isDecomposedGenericPrime_map_iff {K : Type*} [Field K] [Algebra k K] :
    ((Matrix.GeneralLinearGroup.map (algebraMap k K)).comp r).IsDecomposedGenericPrime p ↔
      r.IsDecomposedGenericPrime p := by
  have hcast : (p : K) = algebraMap k K p := (map_natCast (algebraMap k K) p).symm
  simp only [isDecomposedGenericPrime_iff, hcast, isGenericAt_map_iff, ne_eq,
    FaithfulSMul.algebraMap_eq_zero_iff]

/-- **Decomposed genericity of a representation is invariant under extension of scalars.** -/
@[simp]
theorem isDecomposedGeneric_map_iff {K : Type*} [Field K] [Algebra k K] :
    ((Matrix.GeneralLinearGroup.map (algebraMap k K)).comp r).IsDecomposedGeneric ↔
      r.IsDecomposedGeneric := by
  simp only [isDecomposedGeneric_iff, isDecomposedGenericPrime_map_iff]

variable [NumberField L] [IsGalois F L]

/-! ### Completely split strongly generic primes -/

/-- A rational prime `p` is **completely split and strongly generic** for a representation
`r : Gal(L/F) →* GL n k` if `p` is prime, `p` splits completely in `F` (there are `[F : ℚ]` primes
of `𝓞 F` above `p`), and `r` is strongly generic (`MonoidHom.IsStronglyGenericPrime`) at every
prime of `𝓞 F` above `p`: the coefficient characteristic lies outside that prime, inertia acts
trivially, and the eigenvalues of Frobenius are pairwise distinct with no ratio equal to `p`.

This is the condition of Caraiani and Scholze on an auxiliary prime: the residual representation
is decomposed generic at every place above a prime that splits completely in `F`. It forces
positive coefficient characteristic
(`MonoidHom.IsCompletelySplitStronglyGenericPrime.ringChar_ne_zero`) and implies the weaker
`MonoidHom.IsDecomposedGenericPrime`. -/
def IsCompletelySplitStronglyGenericPrime (r : Gal(L/F) →* GL n k) (p : ℕ) : Prop :=
  p.Prime ∧ ((span {(p : ℤ)}).primesOver (𝓞 F)).ncard = finrank ℚ F ∧
    ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → r.IsStronglyGenericPrime v

/-- The defining conditions of `MonoidHom.IsCompletelySplitStronglyGenericPrime`. -/
theorem isCompletelySplitStronglyGenericPrime_iff :
    r.IsCompletelySplitStronglyGenericPrime p ↔
      p.Prime ∧ ((span {(p : ℤ)}).primesOver (𝓞 F)).ncard = finrank ℚ F ∧
        ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → r.IsStronglyGenericPrime v :=
  Iff.rfl

/-- A completely split strongly generic prime is prime. -/
theorem IsCompletelySplitStronglyGenericPrime.prime
    (h : r.IsCompletelySplitStronglyGenericPrime p) : p.Prime :=
  h.1

/-- A completely split strongly generic prime splits completely in `F`. -/
theorem IsCompletelySplitStronglyGenericPrime.ncard_primesOver_eq_finrank
    (h : r.IsCompletelySplitStronglyGenericPrime p) :
    ((span {(p : ℤ)}).primesOver (𝓞 F)).ncard = finrank ℚ F :=
  h.2.1

/-- The representation is strongly generic at every prime of `F` above a completely split
strongly generic prime. -/
theorem IsCompletelySplitStronglyGenericPrime.isStronglyGenericPrime
    (h : r.IsCompletelySplitStronglyGenericPrime p) {v : HeightOneSpectrum (𝓞 F)}
    (hv : (p : 𝓞 F) ∈ v.asIdeal) : r.IsStronglyGenericPrime v :=
  h.2.2 v hv

open TauCeti.NumberField in
/-- **Completely split strong genericity, prime by prime of `L`.** A rational prime `p` is
completely split and strongly generic for `r` exactly when `p` is a prime not dividing the
coefficient characteristic, `p` splits completely in `F`, and at every prime `Q` of `𝓞 L` above
`p` the representation is strongly generic at `p` at every arithmetic Frobenius element at `Q`.
The condition `¬ p ∣ ringChar k` excludes characteristic zero. -/
theorem isCompletelySplitStronglyGenericPrime_iff_forall_isStronglyGenericAt :
    r.IsCompletelySplitStronglyGenericPrime p ↔
      p.Prime ∧ ¬ p ∣ ringChar k ∧ ((span {(p : ℤ)}).primesOver (𝓞 F)).ncard = finrank ℚ F ∧
        ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})] (σ : Gal(L/F)),
          IsArithFrobAt (𝓞 F) σ Q → r.IsStronglyGenericAt (Q.inertia Gal(L/F)) σ p := by
  refine and_congr_right fun hp ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  -- For a prime `𝔮` of `F` above `p`, the characteristic lies in `𝔮` exactly when `p` divides it.
  have hchar (𝔮 : Ideal (𝓞 F)) [𝔮.LiesOver (span {(p : ℤ)})] :
      (ringChar k : 𝓞 F) ∈ 𝔮 ↔ p ∣ ringChar k := by
    rw [← map_natCast (algebraMap ℤ (𝓞 F)), ← mem_comap, ← under_def,
      ← 𝔮.over_def (span {(p : ℤ)}), mem_span_singleton, Int.natCast_dvd_natCast]
  constructor
  · rintro ⟨hsplit, hgen⟩
    -- Strong genericity at a prime of `F` above `p`, read as a height-one prime.
    have hgen' (𝔮 : Ideal (𝓞 F)) [𝔮.IsPrime] [𝔮.LiesOver (span {(p : ℤ)})] :
        r.IsStronglyGenericPrime (heightOneSpectrumOfLiesOver p 𝔮) :=
      hgen _ (by simpa using (liesOver_span_natCast_iff IsPrime.ne_top').mp inferInstance)
    obtain ⟨𝔮, h𝔮⟩ : ((span {(p : ℤ)}).primesOver (𝓞 F)).Nonempty :=
      Set.nonempty_coe_sort.mp inferInstance
    have := h𝔮.1
    have := h𝔮.2
    refine ⟨fun h ↦ (hgen' 𝔮).ringChar_notMem (by simpa [hchar] using h), hsplit,
      fun Q _ _ σ hσ ↦ ?_⟩
    have : Q.LiesOver (heightOneSpectrumOfLiesOver p (Q.under (𝓞 F))).asIdeal := by
      rw [heightOneSpectrumOfLiesOver_asIdeal]
      infer_instance
    simpa [absNorm_eq_of_ncard_primesOver_eq_finrank (Q.under (𝓞 F)) hsplit] using
      (isStronglyGenericPrime_iff.mp (hgen' (Q.under (𝓞 F)))).2 Q σ hσ
  · rintro ⟨hdvd, hsplit, hgen⟩
    refine ⟨hsplit, fun v hv ↦ ?_⟩
    have := (liesOver_span_natCast_iff v.isPrime.ne_top).mpr hv
    refine isStronglyGenericPrime_iff.mpr ⟨by rwa [hchar], fun Q _ _ σ hσ ↦ ?_⟩
    have : Q.LiesOver (span {(p : ℤ)}) := LiesOver.trans Q v.asIdeal _
    rw [absNorm_eq_of_ncard_primesOver_eq_finrank v.asIdeal hsplit]
    exact hgen Q σ hσ

/-- At every prime `Q` of `L` above a completely split strongly generic prime `p`, the
representation is strongly generic at `p` with respect to the inertia group of `Q`, at every
arithmetic Frobenius element at `Q`. -/
theorem IsCompletelySplitStronglyGenericPrime.isStronglyGenericAt
    (h : r.IsCompletelySplitStronglyGenericPrime p) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver (span {(p : ℤ)})] {σ : Gal(L/F)} (hσ : IsArithFrobAt (𝓞 F) σ Q) :
    r.IsStronglyGenericAt (Q.inertia Gal(L/F)) σ p :=
  (isCompletelySplitStronglyGenericPrime_iff_forall_isStronglyGenericAt.mp h).2.2.2 Q σ hσ

/-- A completely split strongly generic prime does not divide the coefficient characteristic. -/
theorem IsCompletelySplitStronglyGenericPrime.not_dvd_ringChar
    (h : r.IsCompletelySplitStronglyGenericPrime p) : ¬ p ∣ ringChar k :=
  (isCompletelySplitStronglyGenericPrime_iff_forall_isStronglyGenericAt.mp h).2.1

/-- A completely split strongly generic prime forces positive coefficient characteristic. -/
theorem IsCompletelySplitStronglyGenericPrime.ringChar_ne_zero
    (h : r.IsCompletelySplitStronglyGenericPrime p) : ringChar k ≠ 0 :=
  fun hk ↦ h.not_dvd_ringChar (hk ▸ dvd_zero p)

/-- A completely split strongly generic prime is decomposed generic. -/
theorem IsCompletelySplitStronglyGenericPrime.isDecomposedGenericPrime
    (h : r.IsCompletelySplitStronglyGenericPrime p) : r.IsDecomposedGenericPrime p := by
  refine ⟨h.prime, fun hp ↦ h.not_dvd_ringChar ?_, h.ncard_primesOver_eq_finrank,
    fun Q _ _ σ hσ ↦ (h.isStronglyGenericAt Q hσ).isGenericAt⟩
  have hℓ := (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right h.ringChar_ne_zero
  rw [ringChar.spec, Nat.prime_dvd_prime_iff_eq hℓ h.prime] at hp
  exact hp ▸ dvd_rfl

/-- **Completely split strong genericity is invariant under extension of scalars.** -/
@[simp]
theorem isCompletelySplitStronglyGenericPrime_map_iff {K : Type*} [Field K] [Algebra k K] :
    ((Matrix.GeneralLinearGroup.map (algebraMap k K)).comp r).IsCompletelySplitStronglyGenericPrime
      p ↔ r.IsCompletelySplitStronglyGenericPrime p := by
  simp only [isCompletelySplitStronglyGenericPrime_iff, isStronglyGenericPrime_map_iff]

/-! ### The Chebotarev argument

Throughout, `N` is a finite Galois extension of `ℚ` containing `L`. -/

section Chebotarev

variable {N : Type*} [Field N] [NumberField N] [IsGalois ℚ N]

variable [Algebra F N] [Algebra L N] [IsScalarTower F L N]

omit [NumberField L] [IsGalois F L] [Algebra F N] [Algebra L N] [IsScalarTower F L N] in
/-- **The primes of a Frobenius fibre are congruent modulo the characteristic.** If `ζ ∈ N` is a
primitive `ℓ`-th root of unity, where `ℓ > 0` is the characteristic of `k`, and `σ` is a Frobenius
element at a prime of `N` above a prime `p ≠ ℓ`, then every prime of the Frobenius fibre of `σ`
other than `ℓ` has norm equal to `p` in `k`. -/
private theorem natCast_absNorm_eq_of_mem_frobeniusPrimeSet {p : ℕ} [Fact p.Prime]
    (hk : ringChar k ≠ 0) (hpk : p ≠ ringChar k) {ζ : N} (hζ : IsPrimitiveRoot ζ (ringChar k))
    (Q₀ : Ideal (𝓞 N)) [Q₀.LiesOver (span {(p : ℤ)})] {σ : Gal(N/ℚ)}
    (hσ : IsArithFrobAt ℤ σ Q₀) {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∈ Chebotarev.frobeniusPrimeSet ℚ N (ConjClasses.mk σ))
    (hvk : absNorm v.asIdeal ≠ ringChar k) : ((absNorm v.asIdeal : ℕ) : k) = p := by
  have : NeZero (ringChar k) := ⟨hk⟩
  have hℓ : (ringChar k).Prime := (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right hk
  obtain ⟨v₀, hv₀⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq (Fact.out : p.Prime)
  subst hv₀
  have := Rat.HeightOneSpectrum.liesOver_of_liesOver_span_absNorm v₀ Q₀
  -- `ℓ` lies outside a prime of `𝓞 ℚ` exactly when that prime's norm differs from `ℓ`.
  have hm (w : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (hw : absNorm w.asIdeal ≠ ringChar k) :
      ((ringChar k : ℕ) : 𝓞 ℚ) ∉ w.asIdeal := by
    rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd]
    exact fun h ↦ hw ((Nat.prime_dvd_prime_iff_eq
      (Rat.HeightOneSpectrum.prime_absNorm_asIdeal w) hℓ).mp h)
  -- `σ` raises the `ℓ`-th roots of unity to the norms of both primes, which are then equal in `k`.
  have h := Chebotarev.natCast_absNorm_eq_of_mem_frobeniusPrimeSet hζ (hm v₀ hpk) Q₀
    ((isArithFrobAt_ringOfIntegers_rat_iff σ Q₀).mpr hσ) hv (hm v hvk)
  rw [ZMod.natCast_eq_natCast_iff] at h
  exact (CharP.natCast_eq_natCast k (ringChar k)).mpr h

omit [NumberField L] in
/-- **Decomposed generic primes propagate along a Frobenius fibre.** Let `N / ℚ` be a finite
Galois extension containing `L` and a primitive `ℓ`-th root of unity, where `ℓ > 0` is the
characteristic of `k`, and let `σ ∈ Gal(N/ℚ)` be an arithmetic Frobenius element at a prime of
`N` above a decomposed generic prime `p`. Then the norm of every prime of `ℚ` in the Frobenius
fibre of `σ`, unless that norm is `ℓ`, is again decomposed generic for `r`. -/
theorem IsDecomposedGenericPrime.absNorm_of_mem_frobeniusPrimeSet {r : Gal(L/F) →* GL n k}
    {p : ℕ} (hp : r.IsDecomposedGenericPrime p) (hk : ringChar k ≠ 0) {ζ : N}
    (hζ : IsPrimitiveRoot ζ (ringChar k)) (Q₀ : Ideal (𝓞 N)) [Q₀.IsPrime]
    [Q₀.LiesOver (span {(p : ℤ)})] {σ : Gal(N/ℚ)} (hσ : IsArithFrobAt ℤ σ Q₀)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∈ Chebotarev.frobeniusPrimeSet ℚ N (ConjClasses.mk σ))
    (hvk : absNorm v.asIdeal ≠ ringChar k) :
    r.IsDecomposedGenericPrime (absNorm v.asIdeal) := by
  have : Fact p.Prime := ⟨hp.prime⟩
  have hcast := natCast_absNorm_eq_of_mem_frobeniusPrimeSet (p := p) hk
    (fun h ↦ hp.natCast_ne_zero (by rw [h, ringChar.Nat.cast_ringChar])) hζ Q₀ hσ hv hvk
  refine ⟨Rat.HeightOneSpectrum.prime_absNorm_asIdeal v, hcast ▸ hp.natCast_ne_zero,
    Chebotarev.ncard_primesOver_eq_finrank_of_mem_frobeniusPrimeSet _
      hp.ncard_primesOver_eq_finrank Q₀ hσ hv, fun Q _ _ τ hτ ↦ ?_⟩
  obtain ⟨hbot, γ, hγ⟩ :=
    Chebotarev.inertia_eq_bot_and_exists_isArithFrobAt_of_mem_frobeniusPrimeSet p
      hp.ncard_primesOver_eq_finrank Q₀ hσ hv Q hτ
  exact isGenericAt_iff.mpr ⟨hbot ▸ bot_le, hcast ▸ (isGenericAt_iff.mp (hp.isGenericAt _ hγ)).2⟩

/-- **Completely split strongly generic primes propagate along a Frobenius fibre.** Let `N / ℚ`
be a finite Galois extension containing `L` and a primitive `ℓ`-th root of unity, where `ℓ` is the
characteristic of `k`, and let `σ ∈ Gal(N/ℚ)` be an arithmetic Frobenius element at a prime of `N`
above a completely split strongly generic prime `p`. Then the norm of every prime of `ℚ` in the
Frobenius fibre of `σ`, unless that norm is `ℓ`, is again completely split and strongly generic
for `r`. -/
theorem IsCompletelySplitStronglyGenericPrime.absNorm_of_mem_frobeniusPrimeSet
    (hp : r.IsCompletelySplitStronglyGenericPrime p) {ζ : N}
    (hζ : IsPrimitiveRoot ζ (ringChar k)) (Q₀ : Ideal (𝓞 N)) [Q₀.IsPrime]
    [Q₀.LiesOver (span {(p : ℤ)})] {σ : Gal(N/ℚ)} (hσ : IsArithFrobAt ℤ σ Q₀)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∈ Chebotarev.frobeniusPrimeSet ℚ N (ConjClasses.mk σ))
    (hvk : absNorm v.asIdeal ≠ ringChar k) :
    r.IsCompletelySplitStronglyGenericPrime (absNorm v.asIdeal) := by
  have : Fact p.Prime := ⟨hp.prime⟩
  have hk := hp.ringChar_ne_zero
  have hℓ : (ringChar k).Prime := (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right hk
  have hv' := Rat.HeightOneSpectrum.prime_absNorm_asIdeal v
  have hcast := natCast_absNorm_eq_of_mem_frobeniusPrimeSet (p := p) hk
    (fun h ↦ hp.not_dvd_ringChar (h ▸ dvd_rfl)) hζ Q₀ hσ hv hvk
  refine isCompletelySplitStronglyGenericPrime_iff_forall_isStronglyGenericAt.mpr
    ⟨hv', fun h ↦ hvk ((Nat.prime_dvd_prime_iff_eq hv' hℓ).mp h),
      Chebotarev.ncard_primesOver_eq_finrank_of_mem_frobeniusPrimeSet _
        hp.ncard_primesOver_eq_finrank Q₀ hσ hv, fun Q _ _ τ hτ ↦ ?_⟩
  obtain ⟨hbot, γ, hγ⟩ :=
    Chebotarev.inertia_eq_bot_and_exists_isArithFrobAt_of_mem_frobeniusPrimeSet p
      hp.ncard_primesOver_eq_finrank Q₀ hσ hv Q hτ
  exact isStronglyGenericAt_iff.mpr
    ⟨hbot ▸ bot_le, hcast ▸ (isStronglyGenericAt_iff.mp (hp.isStronglyGenericAt _ hγ)).2⟩

end Chebotarev

omit [NumberField F] [IsGalois F L] in
open Polynomial in
/-- **The Chebotarev step.** Let `ℓ > 0` and let `p` be a prime. Suppose that, for every finite
Galois extension `N / ℚ` containing `L` and a primitive `ℓ`-th root of unity and every Frobenius
element `σ` at a prime of `N` above `p`, the norms other than `ℓ` of the primes in the Frobenius
fibre of `σ` satisfy `P`. Then infinitely many natural numbers satisfy `P`. -/
private theorem infinite_setOf_of_forall_mem_frobeniusPrimeSet {P : ℕ → Prop} {p : ℕ}
    (hp : p.Prime) (ℓ : ℕ) [NeZero ℓ]
    (h : ∀ (N : Type) [Field N] [NumberField N] [IsGalois ℚ N] [Algebra F N] [Algebra L N]
      [IsScalarTower F L N] {ζ : N}, IsPrimitiveRoot ζ ℓ → ∀ (Q₀ : Ideal (𝓞 N)) [Q₀.IsPrime]
      [Q₀.LiesOver (span {(p : ℤ)})] {σ : Gal(N/ℚ)}, IsArithFrobAt ℤ σ Q₀ →
      ∀ v ∈ Chebotarev.frobeniusPrimeSet ℚ N (ConjClasses.mk σ), absNorm v.asIdeal ≠ ℓ →
        P (absNorm v.asIdeal)) :
    {p | P p}.Infinite := by
  -- Embed `L` in the splitting field `N` over `ℚ` of `g = m_θ · Φ_ℓ`, with `θ` a primitive
  -- element of `L / ℚ`; `N` is Galois over `ℚ` and contains a primitive `ℓ`-th root of unity.
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ L
  set g : ℚ[X] := minpoly ℚ θ * cyclotomic ℓ ℚ
  have hg : g ≠ 0 :=
    mul_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral θ)) (cyclotomic_ne_zero _ _)
  have hsplits (f : ℚ[X]) (hf : f ∣ g) : (f.map (algebraMap ℚ g.SplittingField)).Splits :=
    (SplittingField.splits g).of_dvd (Polynomial.map_ne_zero hg) (Polynomial.map_dvd _ hf)
  obtain ⟨i⟩ : Nonempty (L →ₐ[ℚ] g.SplittingField) :=
    IntermediateField.nonempty_algHom_of_adjoin_splits (fun s hs ↦ by
      rw [Set.mem_singleton_iff.mp hs]
      exact ⟨Algebra.IsIntegral.isIntegral θ, hsplits _ (dvd_mul_right _ _)⟩) hθ
  let _ : Algebra L g.SplittingField := i.toRingHom.toAlgebra
  let _ : Algebra F g.SplittingField :=
    ((algebraMap L g.SplittingField).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L g.SplittingField := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsGalois ℚ g.SplittingField := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨ζ, hζ⟩ := (hsplits _ (dvd_mul_left _ _)).exists_eval_eq_zero (by
    rw [degree_map]
    exact (degree_cyclotomic_pos _ ℚ (NeZero.pos _)).ne')
  rw [map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff] at hζ
  -- The norms of the primes of the Frobenius fibre of a Frobenius element above `p`, other than
  -- `ℓ`, all satisfy `P`.
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q₀, hQ₀⟩ : ((span {(p : ℤ)}).primesOver (𝓞 g.SplittingField)).Nonempty :=
    Set.nonempty_coe_sort.mp inferInstance
  have := hQ₀.1
  have := hQ₀.2
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt_int_of_liesOver (K := g.SplittingField) (p := p) Q₀
  refine (((Chebotarev.infinite_frobeniusPrimeSet ℚ g.SplittingField (ConjClasses.mk σ)).image
    Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn).sdiff
      (Set.finite_singleton ℓ)).mono ?_
  rintro _ ⟨⟨v, hv, rfl⟩, hvk⟩
  exact h g.SplittingField hζ Q₀ hσ v hv hvk

/-- **Infinitely many decomposed generic primes** (ACC+ Lemma 4.3.2). If the coefficient field
`k` has positive characteristic and `r : Gal(L/F) →* GL n k` is decomposed generic, then there are
infinitely many rational primes that are decomposed generic for `r`. Positive characteristic
covers residual representations, with coefficients in a finite field or its algebraic closure. -/
theorem IsDecomposedGeneric.infinite_setOf_isDecomposedGenericPrime (h : r.IsDecomposedGeneric)
    (hk : ringChar k ≠ 0) : {p | r.IsDecomposedGenericPrime p}.Infinite := by
  obtain ⟨p, hp⟩ := h
  have : NeZero (ringChar k) := ⟨hk⟩
  refine infinite_setOf_of_forall_mem_frobeniusPrimeSet (F := F) (L := L) hp.prime (ringChar k) ?_
  intro N _ _ _ _ _ _ ζ hζ Q₀ _ _ σ hσ v hv hvk
  exact hp.absNorm_of_mem_frobeniusPrimeSet hk hζ Q₀ hσ hv hvk

/-- **Decomposed generic primes avoid any finite set.** If `k` has positive characteristic and
`r` is decomposed generic, then for every finite set `s` of natural numbers some prime outside `s`
is decomposed generic for `r`. -/
theorem IsDecomposedGeneric.exists_isDecomposedGenericPrime_notMem (h : r.IsDecomposedGeneric)
    (hk : ringChar k ≠ 0) {s : Set ℕ} (hs : s.Finite) :
    ∃ p ∉ s, r.IsDecomposedGenericPrime p := by
  obtain ⟨p, hp, hps⟩ := ((h.infinite_setOf_isDecomposedGenericPrime hk).sdiff hs).nonempty
  exact ⟨p, hps, hp⟩

/-- In positive characteristic, a representation is decomposed generic exactly when it has
infinitely many decomposed generic primes. -/
theorem isDecomposedGeneric_iff_infinite (hk : ringChar k ≠ 0) :
    r.IsDecomposedGeneric ↔ {p | r.IsDecomposedGenericPrime p}.Infinite :=
  ⟨fun h ↦ h.infinite_setOf_isDecomposedGenericPrime hk, fun h ↦ h.nonempty⟩

/-- **Infinitely many completely split strongly generic primes** (Caraiani–Scholze, Remark 6.3.2).
If one rational prime is completely split and strongly generic for `r : Gal(L/F) →* GL n k`, then
infinitely many are. -/
theorem IsCompletelySplitStronglyGenericPrime.infinite_setOf_isCompletelySplitStronglyGenericPrime
    (h : r.IsCompletelySplitStronglyGenericPrime p) :
    {p | r.IsCompletelySplitStronglyGenericPrime p}.Infinite := by
  have hk := h.ringChar_ne_zero
  have : NeZero (ringChar k) := ⟨hk⟩
  refine infinite_setOf_of_forall_mem_frobeniusPrimeSet (F := F) (L := L) h.prime (ringChar k) ?_
  intro N _ _ _ _ _ _ ζ hζ Q₀ _ _ σ hσ v hv hvk
  exact h.absNorm_of_mem_frobeniusPrimeSet hζ Q₀ hσ hv hvk

/-- **Completely split strongly generic primes avoid any finite set.** If one rational prime is
completely split and strongly generic for `r`, then for every finite set `s` of natural numbers
some prime outside `s` is completely split and strongly generic for `r`. -/
theorem IsCompletelySplitStronglyGenericPrime.exists_isCompletelySplitStronglyGenericPrime_notMem
    (h : r.IsCompletelySplitStronglyGenericPrime p) {s : Set ℕ} (hs : s.Finite) :
    ∃ p' ∉ s, r.IsCompletelySplitStronglyGenericPrime p' := by
  obtain ⟨p', hp', hps⟩ :=
    (h.infinite_setOf_isCompletelySplitStronglyGenericPrime.sdiff hs).nonempty
  exact ⟨p', hps, hp'⟩

end MonoidHom

end
