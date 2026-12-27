/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.DirichletDensity
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
import TauCeti.NumberTheory.Chebotarev.Density.Abelian
import TauCeti.Algebra.Group.ConjFinite
import TauCeti.NumberTheory.Chebotarev.Density.FixedField
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.SplittingField
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# The Chebotarev density theorem

Let `L / K` be a finite Galois extension of number fields with group `G`, and let `C` be a
conjugacy class of `G`. The primes of `𝓞 K` whose Frobenius in `L` lies in `C` have Dirichlet
density `#C / #G`.

## Main results

* `NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet`: the Chebotarev density theorem,
  for Dirichlet density.
* `NumberField.Chebotarev.hasDirichletDensity_splitCompletely`: the primes that split completely in
  `L` have Dirichlet density `1 / #Gal(L/K)`.
* `NumberField.Chebotarev.infinite_frobeniusPrimeSet`: every conjugacy class of `Gal(L/K)` is the
  Frobenius class of infinitely many primes of `𝓞 K`.
* `NumberField.Chebotarev.infinite_setOf_isArithFrobAt`: every element of `Gal(L/K)` occurs as
  arithmetic Frobenius at infinitely many primes of `𝓞 L`.
* `NumberField.Chebotarev.infinite_image_absNorm_frobeniusPrimeSet_sdiff`: over `ℚ`, the norms of
  the primes in a Frobenius fibre are infinitely many rational primes, also outside a finite set.
* `NumberField.Chebotarev.infinite_setOf_of_forall_mem_frobeniusPrimeSet`: infinitely many natural
  numbers satisfy `P` if, for every finite Galois extension `N / ℚ` containing a given number field
  and a primitive `ℓ`-th root of unity and every Frobenius element `σ` of `N` above a fixed prime
  `p`, the norms other than `ℓ` of the primes in the Frobenius fibre of `σ` satisfy `P`.
* `NumberField.Chebotarev.hasDirichletDensity_biUnion_frobeniusPrimeSet_mk`: for a subset `X` of
  `Gal(L/K)` closed under conjugation, the primes whose Frobenius lies in `X` have Dirichlet density
  `#X / #G`.
* `NumberField.Chebotarev.hasDirichletDensity_iff_of_finite_symmDiff_frobeniusPrimeSet`: a set of
  primes differing from a Frobenius fibre in finitely many primes has Dirichlet density `δ` exactly
  when `δ = #C / #G`.
* `NumberField.Chebotarev.mem_range_algebraMap_int_of_forall_pow_sub_self_mem`: an algebraic integer
  `x` with `x ^ p ≡ x` modulo all but finitely many primes, `p` the residue characteristic, is a
  rational integer.

## References

* R. Sharifi, *Algebraic Number Theory*, Theorem 7.2.2.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §13.
-/

public section

open scoped NumberField symmDiff

namespace NumberField.Chebotarev

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- **The Chebotarev density theorem.** For a finite Galois extension `L / K` of number fields
and a conjugacy class `C` of `Gal(L/K)`, the primes of `𝓞 K` whose Frobenius in `L` lies in `C`
have Dirichlet density `#C / #Gal(L/K)`. -/
theorem hasDirichletDensity_frobeniusPrimeSet (C : ConjClasses (L ≃ₐ[K] L)) :
    NumberField.Set.HasDirichletDensity (frobeniusPrimeSet K L C)
      ((Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) := by
  obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
  refine hasDirichletDensity_frobeniusPrimeSet_of_fixedField _ σ ConjClasses.mem_carrier_mk ?_
  exact AlgEquiv.card_algEquiv_fixedField_zpowers σ ▸ hasDirichletDensity_abelianFrobenius _ L
    σ.fixedField_zpowers_mul_comm σ.toFixedFieldAlgEquiv

/-- **The completely split primes have density `1 / #Gal(L/K)`.** The primes of `𝓞 K` that split
completely in `L`, whose Frobenius class is trivial, have Dirichlet density `1 / #Gal(L/K)`. This
is `hasDirichletDensity_frobeniusPrimeSet` for the class of the identity. The same density, in the
form `1 / [L : K]`, is `hasDirichletDensity_frobeniusPrimeSet_one`, which is proved directly by
counting primes and is used before this theorem is available. -/
theorem hasDirichletDensity_splitCompletely :
    NumberField.Set.HasDirichletDensity (frobeniusPrimeSet K L 1)
      (1 / (Nat.card (L ≃ₐ[K] L) : ℝ)) := by
  simpa [ConjClasses.one_eq_mk_one] using hasDirichletDensity_frobeniusPrimeSet K L 1

/-- **Every Frobenius class occurs infinitely often.** For every conjugacy class `C` of
`Gal(L/K)`, infinitely many primes of `𝓞 K` are unramified in `L` with Frobenius class `C`. -/
theorem infinite_frobeniusPrimeSet (C : ConjClasses (L ≃ₐ[K] L)) :
    (frobeniusPrimeSet K L C).Infinite :=
  (hasDirichletDensity_frobeniusPrimeSet K L C).infinite
    (C.card_carrier_div_card_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))

open IsDedekindDomain in
variable {K L} in
omit [NumberField K] in
/-- Each element of a finite Galois group occurs as arithmetic Frobenius at infinitely
many primes of the extension field. -/
theorem infinite_setOf_isArithFrobAt (σ : Gal(L/K)) :
    {Q : HeightOneSpectrum (𝓞 L) | IsArithFrobAt (𝓞 K) σ Q.asIdeal}.Infinite := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := NumberField.of_tower ℚ L K
  apply Set.Infinite.of_image (f := HeightOneSpectrum.under (𝓞 K))
  refine (infinite_frobeniusPrimeSet K L (ConjClasses.mk σ)).mono ?_
  intro v hv
  obtain ⟨⟨Q, hQ, hQv⟩, hσ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv
  exact ⟨⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, hσ,
    HeightOneSpectrum.under_eq_iff_liesOver.mpr hQv⟩

/-- **Every Frobenius class over `ℚ` occurs at infinitely many rational primes.** For a finite
Galois extension `N / ℚ` and a conjugacy class `C` of `Gal(N/ℚ)`, infinitely many natural numbers
outside a given finite set are norms of primes with Frobenius class `C`. -/
theorem infinite_image_absNorm_frobeniusPrimeSet_sdiff {N : Type*} [Field N] [NumberField N]
    [IsGalois ℚ N] (C : ConjClasses (N ≃ₐ[ℚ] N)) {s : Set ℕ} (hs : s.Finite) :
    ((fun v ↦ Ideal.absNorm v.asIdeal) '' frobeniusPrimeSet ℚ N C \ s).Infinite :=
  ((infinite_frobeniusPrimeSet ℚ N C).image
    Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn).sdiff hs

/-- **Transfer along Frobenius fibres.** Let `L` be a number field, `ℓ > 0` and `p` a prime.
Suppose that, for every finite Galois extension `N / ℚ` containing `L` and a primitive `ℓ`-th root
of unity and every Frobenius element `σ` at a prime of `N` above `p`, the norms other than `ℓ` of
the primes in the Frobenius fibre of `σ` satisfy `P`. Then infinitely many natural numbers satisfy
`P`. -/
theorem infinite_setOf_of_forall_mem_frobeniusPrimeSet (L : Type*) [Field L] [NumberField L]
    {P : ℕ → Prop} {p : ℕ} (hp : p.Prime) (ℓ : ℕ) [NeZero ℓ]
    (h : ∀ (N : Type) [Field N] [NumberField N] [IsGalois ℚ N] [Algebra L N] {ζ : N},
      IsPrimitiveRoot ζ ℓ → ∀ (Q₀ : Ideal (𝓞 N)) [Q₀.IsPrime] [Q₀.LiesOver (Ideal.span {(p : ℤ)})]
      {σ : N ≃ₐ[ℚ] N}, IsArithFrobAt ℤ σ Q₀ →
      ∀ v ∈ frobeniusPrimeSet ℚ N (ConjClasses.mk σ), Ideal.absNorm v.asIdeal ≠ ℓ →
        P (Ideal.absNorm v.asIdeal)) :
    {q | P q}.Infinite := by
  -- Embed `L` in a finite Galois extension `N / ℚ` containing a primitive `ℓ`-th root of unity.
  obtain ⟨N, _, _, _, i, ζ, hζ⟩ := exists_isGalois_algHom_isPrimitiveRoot L ℓ
  let _ : Algebra L N := i.toRingHom.toAlgebra
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q₀, hQ₀⟩ : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 N)).Nonempty :=
    Set.nonempty_coe_sort.mp inferInstance
  have := hQ₀.1
  have := hQ₀.2
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt_int_of_liesOver (K := N) (p := p) Q₀
  refine (infinite_image_absNorm_frobeniusPrimeSet_sdiff (ConjClasses.mk σ)
    (Set.finite_singleton ℓ)).mono ?_
  rintro _ ⟨⟨v, hv, rfl⟩, hvℓ⟩
  exact h N hζ Q₀ hσ v hv hvℓ

variable {K L} in
open scoped Classical in
/-- **The Chebotarev density theorem for a union of classes.** For a subset `X` of `Gal(L/K)`
closed under conjugation, the primes of `𝓞 K` whose Frobenius in `L` lies in `X` have Dirichlet
density `#X / #Gal(L/K)`. -/
theorem hasDirichletDensity_biUnion_frobeniusPrimeSet_mk {X : Set (L ≃ₐ[K] L)}
    (hX : ∀ σ ∈ X, ∀ τ, IsConj σ τ → τ ∈ X) :
    NumberField.Set.HasDirichletDensity (⋃ σ ∈ X, frobeniusPrimeSet K L (ConjClasses.mk σ))
      ((Nat.card X : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) := by
  have h := NumberField.Set.hasDirichletDensity_biUnion_finset
    (s := Finset.univ.filter (fun C : ConjClasses (L ≃ₐ[K] L) ↦ C.carrier ⊆ X))
    (fun C _ ↦ hasDirichletDensity_frobeniusPrimeSet K L C)
    ((pairwise_disjoint_frobeniusPrimeSet K L).set_pairwise _)
  rw [← Finset.sum_div, ← Nat.cast_sum, ConjClasses.sum_card_carrier_eq_card hX] at h
  convert h using 1
  -- The classes meeting `X` are those contained in it.
  ext 𝔭
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  refine ⟨fun ⟨σ, hσ, h𝔭⟩ ↦ ⟨_, fun τ hτ ↦ hX σ hσ τ ?_, h𝔭⟩, fun ⟨C, hC, h𝔭⟩ ↦ ?_⟩
  · exact (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hτ)).symm
  · obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
    exact ⟨σ, hC ConjClasses.mem_carrier_mk, h𝔭⟩

variable {K L} in
/-- **Chebotarev density up to finitely many primes.** A set `S` of primes of `𝓞 K` that differs
from the Frobenius fibre of a conjugacy class `C` of `Gal(L/K)` in only finitely many primes has
Dirichlet density `δ` if and only if `δ = #C / #Gal(L/K)`. -/
theorem hasDirichletDensity_iff_of_finite_symmDiff_frobeniusPrimeSet
    {S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))} {C : ConjClasses (L ≃ₐ[K] L)} {δ : ℝ}
    (hS : (S ∆ frobeniusPrimeSet K L C).Finite) :
    NumberField.Set.HasDirichletDensity S δ ↔
      δ = (Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) := by
  have hC := hasDirichletDensity_frobeniusPrimeSet K L C
  rw [NumberField.Set.hasDirichletDensity_iff_of_finite_symmDiff hS]
  exact ⟨fun h ↦ h.unique hC, fun h ↦ h ▸ hC⟩

open Filter IsDedekindDomain in
variable {K L} in
/-- A property determined by a Frobenius class holds outside finitely many primes exactly when
it holds on every class. -/
theorem eventually_cofinite_iff_forall_frobeniusClass
    {P : HeightOneSpectrum (𝓞 K) → Prop} {S : ConjClasses (L ≃ₐ[K] L) → Prop}
    (h : ∀ {v C}, v ∈ frobeniusPrimeSet K L C → (P v ↔ S C)) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ C, S C := by
  constructor
  · intro hp C
    obtain ⟨v, hv, hP⟩ :=
      ((infinite_frobeniusPrimeSet K L C).frequently_cofinite.and_eventually hp).exists
    exact (h hv).mp hP
  · intro hC
    filter_upwards [(ramifiedPrimes K L).eventually_cofinite_notMem] with v hv
    obtain ⟨C, hvC, -⟩ := existsUnique_mem_frobeniusPrimeSet hv
    exact (h hvC).mpr (hC C)

open IsDedekindDomain _root_.Ideal in
/-- **An algebraic integer fixed by almost all Frobenius maps is a rational integer.** Let `Δ` be a
nonzero integer, and let `x` be an integer of a number field `K` with `x ^ p ≡ x` modulo every prime
of `K` that contains the rational prime `p` but not `Δ`. Then `x ∈ ℤ`. Indeed, in a finite Galois
extension of `ℚ` containing `K` every automorphism is a Frobenius at infinitely many primes, so it
fixes `x`. -/
theorem mem_range_algebraMap_int_of_forall_pow_sub_self_mem {K : Type*} [Field K] [NumberField K]
    {Δ : ℤ} (hΔ : Δ ≠ 0) {x : 𝓞 K}
    (hx : ∀ (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 K)) [Q.IsPrime], (p : 𝓞 K) ∈ Q → (Δ : 𝓞 K) ∉ Q →
      x ^ p - x ∈ Q) : x ∈ (algebraMap ℤ (𝓞 K)).range := by
  obtain ⟨L, _, _, _, i, -⟩ := exists_isGalois_algHom_isPrimitiveRoot K 1
  let _ : Algebra K L := i.toRingHom.toAlgebra
  let y : 𝓞 L := algebraMap (𝓞 K) (𝓞 L) x
  have hσ (σ : L ≃ₐ[ℚ] L) : σ • y = y := by
    by_contra hne
    -- Otherwise only finitely many primes contain `Δ * (σ • y - y)`.
    have h0 : (Δ : 𝓞 L) * (σ • y - y) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hΔ) (sub_ne_zero.mpr hne)
    refine infinite_setOf_isArithFrobAt σ ((Ideal.finite_factors
      (I := span {(Δ : 𝓞 L) * (σ • y - y)}) (by simpa using h0)).subset fun Q hQ ↦ ?_)
    rw [Set.mem_ofPred_eq, dvd_span_singleton]
    by_cases hΔQ : (Δ : 𝓞 L) ∈ Q.asIdeal
    · exact Q.asIdeal.mul_mem_right _ hΔQ
    refine Q.asIdeal.mul_mem_left _ ?_
    have hσQ := (isArithFrobAt_ringOfIntegers_rat_iff _ _).mp hQ
    have := Q.isMaximal
    let p := absNorm (Q.asIdeal.under ℤ)
    have hp : Fact p.Prime := ⟨Ideal.prime_of_isMaximal_of_liesOver Q.asIdeal⟩
    have hpQ : (p : 𝓞 L) ∈ Q.asIdeal := by
      have : (p : ℤ) ∈ Q.asIdeal.under ℤ :=
        Q.asIdeal.over_def (span {(p : ℤ)}) ▸ mem_span_singleton_self _
      simpa [Ideal.under, mem_comap] using this
    have h1 : y ^ p - y ∈ Q.asIdeal := by
      have := hx p (Q.asIdeal.under (𝓞 K)) (by simpa [Ideal.under, mem_comap] using hpQ)
        (by simpa [Ideal.under, mem_comap] using hΔQ)
      simpa [Ideal.under, mem_comap] using this
    have h2 : σ • y - y ^ Nat.card (ℤ ⧸ Q.asIdeal.under ℤ) ∈ Q.asIdeal := hσQ y
    rw [← Q.asIdeal.over_def (span {(p : ℤ)}),
      Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod] at h2
    simpa using add_mem h2 h1
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (y : L)).mpr fun σ ↦
    congr(($(hσ σ) : L))
  have hqx : algebraMap ℚ K q = x := i.injective <| (i.commutes q).trans hq
  have hqi : IsIntegral ℤ (algebraMap ℚ K q) := by
    rw [hqx]
    exact x.isIntegral_coe
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hqi)
  exact ⟨n, RingOfIntegers.ext (by simpa using hqx)⟩

end NumberField.Chebotarev
