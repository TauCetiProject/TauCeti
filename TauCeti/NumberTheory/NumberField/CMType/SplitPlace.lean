/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PadicEmbedding
public import TauCeti.NumberTheory.NumberField.CMType.Signature

import TauCeti.NumberTheory.NumberField.PrimeIdeal

/-!
# The CM type of a place split in an imaginary quadratic subfield

Let `E` be a CM field, `p` a prime and `ι : ℂ →+* F` an embedding of `ℂ` into a normed division
ring over `ℚ_[p]`, such as the inverse of an isomorphism from an algebraic closure of `ℚ_p` to
`ℂ`. Every complex embedding `τ` of `E` then induces the prime `v_{ι ∘ τ}` of `E` above `p`, and
conjugating `τ` conjugates this prime (`RingHom.padicPrime_comp_star`). So for a set `A` of
primes of `E` containing exactly one of `v` and `conj v` for every prime `v` above `p`, the complex
embeddings `τ` with `v_{ι ∘ τ} ∈ A` form a CM type of `E` (`TauCeti.CMType.ofPadicPrimes`).

The main instance comes from an imaginary quadratic subfield `K ⊆ E` and a place `u` of `K` above
`p` with `u ≠ conj u`, so that `p = u · conj u` splits in `K`. For the primes `𝔭₁, …, 𝔭ₘ` of `E`
over `u`, put `Sᵢ = {τ | ι ∘ τ induces 𝔭ᵢ}`. These sets are pairwise disjoint, being fibres of
`τ ↦ v_{ι ∘ τ}`, and their union consists of the embeddings whose restriction to `K` induces `u`
(`TauCeti.CMType.coe_ofSplitPlace`). This union contains exactly one of `τ` and `conj ∘ τ` for
every `τ`, that is, it is a CM type (`TauCeti.CMType.ofSplitPlace`), and passing from `u` to
`conj u` replaces it by the complementary CM type (`TauCeti.CMType.star_ofSplitPlace`). The
primes `𝔭ᵢ` are indexed by the primes of the maximal real subfield over `p`
(`IsDedekindDomain.HeightOneSpectrum.underMaximalRealSubfieldEquiv`).

In particular the dimension `∑_{τ ∈ Φ} p_τ q_τ` of a unitary signature, which does not depend on
the CM type `Φ` (`TauCeti.CMType.signatureDim_eq`), may be computed over `⋃ᵢ Sᵢ`. This is how the
Hodge cocharacter of a unitary similitude group is decomposed at a prime split in `K`.

## Main definitions

* `TauCeti.CMType.ofPadicPrimes ι p A hA`: the CM type of the complex embeddings `τ` with
  `v_{ι ∘ τ} ∈ A`.
* `TauCeti.CMType.ofSplitPlace ι p hK u hp hu`: the CM type `⋃ᵢ Sᵢ` of the complex embeddings
  `τ` whose restriction to the imaginary quadratic subfield `K` induces the split place `u`.

## Main results

* `TauCeti.CMType.star_ofPadicPrimes`: the complementary CM type is the one of the complementary
  set of places.
* `TauCeti.CMType.mem_ofSplitPlace`, `TauCeti.CMType.mem_ofSplitPlace_iff_comp_algebraMap`:
  `τ ∈ ⋃ᵢ Sᵢ` exactly when the prime of `ι ∘ τ` lies over `u`, or when `ι ∘ τ|_K` induces `u`.
* `TauCeti.CMType.coe_ofSplitPlace`: `⋃ᵢ Sᵢ` is the union over the primes `𝔭ᵢ` of `E` over `u`
  of the sets `Sᵢ`.
* `TauCeti.CMType.star_ofSplitPlace`: the complementary CM type is the one of `conj u`.
* `TauCeti.CMType.signatureDim_ofSplitPlace`: the signature dimension is the sum over the primes
  `𝔭ᵢ` of the partial sums over the sets `Sᵢ`.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of compact unitary Shimura
  varieties*, Ann. of Math. 186 (2017), §5.4, p. 740, and Theorem 5.5.7, p. 747.
-/

public section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {F : Type*} [NormedDivisionRing F]
  (ι : ℂ →+* F) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

/-- **The CM type of a set of `p`-adic places.** Let `ι` be an embedding of `ℂ` into a normed
division ring over `ℚ_[p]`, and `A` a set of finite places of the CM field `E` containing exactly
one of `v` and `conj v` for each place `v` above `p`. The complex embeddings `τ` of `E` such that
`ι ∘ τ` induces a place of `A` form a CM type. -/
def ofPadicPrimes (A : Set (HeightOneSpectrum (𝓞 E)))
    (hA : ∀ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ v.asIdeal → (v.conjPlace ∈ A ↔ v ∉ A)) :
    CMType E where
  carrier := {τ | (ι.comp τ).padicPrime p ∈ A}
  star_mem_iff' τ := by
    simpa only [Set.mem_ofPred_eq, RingHom.padicPrime_comp_star] using
      hA _ ((ι.comp τ).natCast_p_mem_padicPrime p)

/-- A complex embedding `τ` lies in `ofPadicPrimes ι p A hA` exactly when `ι ∘ τ` induces a place
of `A`. -/
@[simp]
theorem mem_ofPadicPrimes {A : Set (HeightOneSpectrum (𝓞 E))}
    {hA : ∀ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ v.asIdeal → (v.conjPlace ∈ A ↔ v ∉ A)}
    {τ : E →+* ℂ} : τ ∈ ofPadicPrimes ι p A hA ↔ (ι.comp τ).padicPrime p ∈ A :=
  Iff.rfl

/-- **The CM type of the complementary set of places.** The complement of the CM type of `A` is
the CM type of the complement of `A`. -/
@[simp]
theorem star_ofPadicPrimes {A : Set (HeightOneSpectrum (𝓞 E))}
    {hA : ∀ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ v.asIdeal → (v.conjPlace ∈ A ↔ v ∉ A)} :
    star (ofPadicPrimes ι p A hA) = ofPadicPrimes ι p Aᶜ fun v hv ↦ not_congr (hA v hv) := by
  ext τ
  simp only [mem_star, mem_ofPadicPrimes, Set.mem_compl_iff]

variable {K : Type*} [Field K] [NumberField K] [IsCMField K] [Algebra K E]

variable {p} in
/-- In an imaginary quadratic field, the places above `p` are a split place `u` and its conjugate,
so such a place has conjugate `u` exactly when it is not `u`. -/
private theorem conjPlace_mem_singleton_iff_of_natCast_mem (hK : Module.finrank ℚ K = 2)
    {u v : HeightOneSpectrum (𝓞 K)} (hp : (p : 𝓞 K) ∈ u.asIdeal) (hu : u.conjPlace ≠ u)
    (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    v.conjPlace ∈ ({u} : Set (HeightOneSpectrum (𝓞 K))) ↔
      v ∉ ({u} : Set (HeightOneSpectrum (𝓞 K))) := by
  rw [Set.mem_singleton_iff, Set.mem_singleton_iff]
  have := TauCeti.NumberField.liesOver_under_int_of_natCast_mem v.isPrime.ne_top
    u.isPrime.ne_top hv hp
  rcases (eq_or_eq_conjPlace_of_finrank_eq_two hK u (Q := v.asIdeal)).imp
    HeightOneSpectrum.ext HeightOneSpectrum.ext with rfl | rfl
  · exact iff_of_false hu (not_not.mpr rfl)
  · exact iff_of_true (conjPlace_conjPlace u) hu

omit [NumberField E] [IsCMField E] in
/-- **The CM type of a split place.** Let `K ⊆ E` be CM fields with `K` imaginary quadratic and
`u` a finite place of `K` above `p` with `conj u ≠ u`. The complex embeddings `τ` of `E` such that
`ι ∘ τ|_K` induces `u` form a CM type, induced from the CM type of `K` cut out by `u`. It is the
union of the sets `Sᵢ = {τ | ι ∘ τ induces 𝔭ᵢ}` over the places `𝔭ᵢ` of `E` over `u`
(`coe_ofSplitPlace`). -/
def ofSplitPlace (hK : Module.finrank ℚ K = 2) (u : HeightOneSpectrum (𝓞 K))
    (hp : (p : 𝓞 K) ∈ u.asIdeal) (hu : u.conjPlace ≠ u) : CMType E :=
  (ofPadicPrimes ι p {u} fun _ hv ↦
    conjPlace_mem_singleton_iff_of_natCast_mem hK hp hu hv).induced (algebraMap K E)

variable {p} {hK : Module.finrank ℚ K = 2} {u : HeightOneSpectrum (𝓞 K)}
  {hp : (p : 𝓞 K) ∈ u.asIdeal} {hu : u.conjPlace ≠ u}

omit [NumberField E] [IsCMField E] in
/-- A complex embedding `τ` of `E` lies in `ofSplitPlace ι p hK u hp hu` exactly when the
restriction `ι ∘ τ|_K` induces `u`. -/
theorem mem_ofSplitPlace_iff_comp_algebraMap {τ : E →+* ℂ} :
    τ ∈ ofSplitPlace ι p hK u hp hu ↔ (ι.comp (τ.comp (algebraMap K E))).padicPrime p = u := by
  rw [ofSplitPlace, mem_induced, mem_ofPadicPrimes, Set.mem_singleton_iff]

omit [IsCMField E] in
/-- **Membership in the CM type of a split place.** A complex embedding `τ` of `E` lies in
`ofSplitPlace ι p hK u hp hu` exactly when the place of `ι ∘ τ` lies over `u`. -/
@[simp]
theorem mem_ofSplitPlace {τ : E →+* ℂ} :
    τ ∈ ofSplitPlace ι p hK u hp hu ↔ ((ι.comp τ).padicPrime p).under (𝓞 K) = u := by
  rw [mem_ofSplitPlace_iff_comp_algebraMap, ← RingHom.comp_assoc,
    RingHom.padicPrime_comp_algebraMap]

omit [IsCMField E] in
/-- **The CM type of a split place is `⋃ᵢ Sᵢ`.** It is the union, over the finite places `𝔭ᵢ` of
`E` over `u`, of the sets `Sᵢ` of complex embeddings `τ` such that `ι ∘ τ` induces `𝔭ᵢ`. -/
theorem coe_ofSplitPlace :
    (ofSplitPlace (E := E) ι p hK u hp hu : Set (E →+* ℂ)) =
      ⋃ v : {v : HeightOneSpectrum (𝓞 E) // v.under (𝓞 K) = u},
        {τ : E →+* ℂ | (ι.comp τ).padicPrime p = v} := by
  ext τ
  simp only [SetLike.mem_coe, mem_ofSplitPlace, Set.mem_iUnion, Set.mem_ofPred_eq,
    Subtype.exists, exists_prop, exists_eq_right']

omit [NumberField E] [IsCMField E] in
/-- **The CM type of the conjugate place.** Passing from the split place `u` to `conj u` replaces
the CM type of `u` by the complementary CM type. -/
@[simp]
theorem star_ofSplitPlace :
    star (ofSplitPlace (E := E) ι p hK u hp hu) =
      ofSplitPlace (E := E) ι p hK u.conjPlace ((natCast_mem_asIdeal_conjPlace_iff u p).mpr hp)
        (conjPlace_conjPlace_ne hu) := by
  rw [ofSplitPlace, ofSplitPlace, star_induced, star_ofPadicPrimes]
  congr 1
  ext σ
  -- among the places of `K` above `p`, those different from `u` are those equal to `conj u`
  rw [mem_ofPadicPrimes, mem_ofPadicPrimes, Set.mem_compl_iff,
    Set.mem_singleton_iff (b := u.conjPlace), ← Function.Involutive.eq_iff conjPlace_conjPlace]
  exact (conjPlace_mem_singleton_iff_of_natCast_mem hK hp hu
    ((ι.comp σ).natCast_p_mem_padicPrime p)).symm

omit [IsCMField E] in
/-- **The signature dimension over the sets `Sᵢ`.** For a function `q` on the complex embeddings,
the dimension `∑_{τ ∈ Φ} q(τ) q(conj τ)` computed over the CM type `Φ` of a split place `u` is the
sum over the places `𝔭ᵢ` of `E` over `u` of the partial sums over the sets
`Sᵢ = {τ | ι ∘ τ induces 𝔭ᵢ}`. -/
theorem signatureDim_ofSplitPlace (q : (E →+* ℂ) → ℕ) :
    (ofSplitPlace (E := E) ι p hK u hp hu).signatureDim q =
      ∑ᶠ v : {v : HeightOneSpectrum (𝓞 E) // v.under (𝓞 K) = u},
        ∑ᶠ τ ∈ {τ : E →+* ℂ | (ι.comp τ).padicPrime p = v}, q τ * q (star τ) := by
  have : Finite {v : HeightOneSpectrum (𝓞 E) // v.under (𝓞 K) = u} := by
    simpa only [under_eq_iff_liesOver] using finite_liesOver (𝓞 E) u
  have hdisj : Pairwise (Disjoint on fun v : {v : HeightOneSpectrum (𝓞 E) // v.under (𝓞 K) = u} ↦
      {τ : E →+* ℂ | (ι.comp τ).padicPrime p = v}) :=
    (pairwise_disjoint_fiber fun τ : E →+* ℂ ↦ (ι.comp τ).padicPrime p).comp_of_injective
      Subtype.val_injective
  rw [signatureDim_eq_finsum, coe_ofSplitPlace, finsum_mem_iUnion hdisj fun _ ↦ Set.toFinite _]

end TauCeti.CMType
