/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Analysis.Normed.Module.Finite.Dual
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Norm
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree

/-!
# Embeddings of number fields into `ℚ_[p]`

A ring embedding `φ : K →+* ℚ_[p]` of a number field carries the ring of integers `𝓞 K` into
`ℤ_[p]`, because `ℤ_[p]` is integrally closed in `ℚ_[p]`. Reducing modulo `p` then gives a
surjection `𝓞 K → 𝔽_p`, whose kernel is the prime `φ.padicPrime p` of `φ`, the integers `x` with
`‖φ x‖ < 1` (`RingHom.mem_padicPrime_iff`). So this prime of `𝓞 K` above `p` has residue field
`𝔽_p`, that is residue degree one. This is how an embedding into `ℚ_[p]` is seen by the Frobenius
at `p`: at a prime unramified in a Galois closure, a residue-degree-one prime is the same as a
Frobenius element fixing the corresponding coset.

Such a prime is also unramified. Its local degree, the product of ramification index and residue
degree, is therefore one, so the finite place of the prime is `x ↦ ‖φ x‖`, the valuation of `x ≠ 0`
at the prime is the `p`-adic valuation of `φ x`, and the extension of `φ` to the completion of `K`
at the prime is an isometric isomorphism onto `ℚ_[p]`. Conversely, a prime above `p` of
ramification index and residue degree one is the prime of an embedding, because its completion has
degree one over `ℚ_[p]`. So the embeddings correspond to these primes
(`NumberField.ringHomPadicEquivPrimesOver`). Residue degree one alone does not suffice: `2` is
totally ramified in `ℚ(∛2)`, so the prime above it has residue degree one, but `ℚ(∛2)` does not
embed in `ℚ_[2]`.

The ring of integers is dense in the product of the unit balls: the `ℤ_[p]`-span of the vectors
`(φ a)_φ` with `a ∈ 𝓞 K` consists of all vectors with entries in `ℤ_[p]`. This is the Chinese
remainder theorem, as different embeddings have different primes.

## Main definitions

* `NumberField.ringHomPadicEquivPrimesOver`: the bijection between the embeddings `K → ℚ_[p]` and
  the primes of `𝓞 K` above `p` with ramification index and residue degree one.

## Main results

* `RingHom.absNorm_padicPrime`, `RingHom.inertiaDeg_padicPrime`,
  `RingHom.ramificationIdx_padicPrime`, `RingHom.localDegree_padicPrime`: the prime of an embedding
  of a number field into `ℚ_[p]` has absolute norm `p`, and residue degree, ramification index and
  local degree one over the prime of `𝓞 ℚ` above `p`.
* `RingHom.mk_padicPrime_apply`: the finite place of the prime of `φ` is `x ↦ ‖φ x‖`.
* `RingHom.norm_apply_ringOfIntegers_le_one`: an embedding into `ℚ_[p]` maps `𝓞 K` to `ℤ_[p]`.
* `RingHom.norm_apply_le_one_of_mem_inv_differentIdeal`: it also maps the inverse different of `K`
  to `ℤ_[p]`, because its prime is unramified.
* `RingHom.exists_norm_apply_eq_one_and_forall_coe_eq_mul`: finitely many elements of `K` which an
  embedding maps to `ℤ_[p]` have a common denominator which it maps to a unit.
* `RingHom.padicPrime_injective`: an embedding into `ℚ_[p]` is determined by its prime.
* `RingHom.valuation_padicPrime`: the valuation of `x ≠ 0` at the prime of `φ` is
  `WithZero.exp (-(φ x).valuation)`.
* `RingHom.valuation_padicPrime_eq_comap_mulValuation`: the valuation at the prime of `φ` is
  `v_p ∘ φ`, that is `Padic.mulValuation` pulled back along `φ`.
* `RingHom.norm_adicCompletionExtension`, `RingHom.adicCompletionExtension_bijective`: the
  extension of `φ` to the completion of `K` at the prime of `φ` preserves the norm and is bijective.
* `IsDedekindDomain.HeightOneSpectrum.exists_padicPrime_eq_iff`: a prime above `p` is the prime of
  an embedding into `ℚ_[p]` exactly when its ramification index and residue degree are one.
* `NumberField.mem_span_range_algHom_padic_iff`: the span of the vectors `(φ a)_φ` for `a ∈ 𝓞 K`.
-/

public section

open NumberField IsDedekindDomain

namespace RingHom

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime] (φ : K →+* ℚ_[p])

/-- The prime of an embedding of a number field into `ℚ_[p]` has absolute norm `p`: its residue
field is `𝔽_p`. -/
@[simp]
theorem absNorm_padicPrime : Ideal.absNorm (φ.padicPrime p).asIdeal = p := by
  -- `φ` maps `𝓞 K` into `ℤ_[p]`; reducing modulo `p` gives a surjection `ψ : 𝓞 K → 𝔽_p`.
  let ι : 𝓞 K →+* ℤ_[p] :=
    (φ.comp (algebraMap (𝓞 K) K)).codRestrict (PadicInt.subring p) fun x ↦
      IsUltrametricDist.norm_le_one_of_isIntegral (fun _ _ _ ↦ norm_pow _ _)
        (x.isIntegral_coe.map φ.toIntAlgHom)
  let ψ : 𝓞 K →+* ZMod p := PadicInt.toZMod.comp ι
  have hψ : Function.Surjective ψ := ZMod.ringHom_surjective ψ
  -- The kernel of `ψ` is the prime of `φ`: `ι x` lies in the maximal ideal of `ℤ_[p]` exactly
  -- when `‖φ x‖ < 1`.
  have hker : RingHom.ker ψ = (φ.padicPrime p).asIdeal := Ideal.ext fun x ↦ by
    rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, PadicInt.ker_toZMod,
      IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_def,
      RingHom.mem_padicPrime_iff, RingOfIntegers.coe_eq_algebraMap]
    -- `ι x`, read in `ℚ_[p]`, is `φ x` by definition: `ι` is `φ` with its codomain restricted
    -- to `PadicInt.subring p`, whose elements are those of `ℤ_[p]`
    rfl
  rw [← hker, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective hψ).toEquiv, Nat.card_zmod]

/-- **The prime of an embedding into `ℚ_[p]` has local degree one**: the product of its
ramification index and its residue degree over `ℚ` is one. -/
@[simp]
theorem localDegree_padicPrime : (FinitePlace.mk (φ.padicPrime p)).localDegree ℚ = 1 := by
  -- Instance search does not find `Nontrivial ℚ_[p]` within its budget.
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  -- Some `x ≠ 0` has absolute value `p ^ (-1)` at the prime of `φ`. This is the local-degree power
  -- of `‖φ x‖`, which is an integral power of `p`.
  obtain ⟨x, hx0, hx⟩ := (FinitePlace.mk (φ.padicPrime p)).exists_ne_zero_apply_eq_absNorm_zpow (-1)
  have h := φ.norm_pow_localDegree p x
  rw [hx, FinitePlace.maximalIdeal_mk, φ.absNorm_padicPrime,
    Padic.norm_eq_zpow_neg_valuation ((map_ne_zero φ).mpr hx0), ← zpow_natCast, ← zpow_mul] at h
  have h' := zpow_right_injective₀ (Nat.cast_pos.mpr hp.out.pos)
    (Nat.cast_ne_one.mpr hp.out.ne_one) h
  have hdvd : ((FinitePlace.mk (φ.padicPrime p)).localDegree ℚ : ℤ) ∣ 1 :=
    ⟨(φ x).valuation, by linarith⟩
  exact Nat.dvd_one.mp (mod_cast hdvd)

/-- **An embedding into `ℚ_[p]` gives a prime of residue degree one.** If a number field `K` embeds
into `ℚ_[p]` by `φ`, then the prime `φ.padicPrime p` of `𝓞 K`, which lies over the prime of `𝓞 ℚ`
above `p` (`RingHom.liesOver_padicPrime`), has residue degree one over it. -/
theorem inertiaDeg_padicPrime : (φ.padicPrime p).asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
  have h := φ.localDegree_padicPrime
  rw [FinitePlace.localDegree_def, FinitePlace.maximalIdeal_mk] at h
  exact Nat.eq_one_of_mul_eq_one_left h

/-- **An embedding into `ℚ_[p]` gives an unramified prime**: the prime of `φ : K →+* ℚ_[p]` has
ramification index one over the prime of `𝓞 ℚ` above `p`. -/
theorem ramificationIdx_padicPrime : (φ.padicPrime p).asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
  have h := φ.localDegree_padicPrime
  rwa [FinitePlace.localDegree_def, FinitePlace.maximalIdeal_mk, φ.inertiaDeg_padicPrime,
    mul_one] at h

/-- The absolute value `x ↦ ‖φ x‖` of an embedding `φ : K →+* ℚ_[p]` is the finite place of its
prime. For an embedding into an extension of `ℚ_[p]` this holds up to the local-degree power
(`RingHom.norm_pow_localDegree`). -/
theorem mk_padicPrime_apply (x : K) : FinitePlace.mk (φ.padicPrime p) x = ‖φ x‖ := by
  rw [← φ.norm_pow_localDegree p, φ.localDegree_padicPrime, pow_one]

omit [NumberField K] in
/-- An embedding of a field into `ℚ_[p]` maps its ring of integers to the closed unit ball. -/
theorem norm_apply_ringOfIntegers_le_one (a : 𝓞 K) : ‖φ a‖ ≤ 1 :=
  IsUltrametricDist.norm_le_one_of_isIntegral (fun _ _ _ ↦ norm_pow _ _)
    (a.isIntegral_coe.map φ.toIntAlgHom)

/-- **An embedding into `ℚ_[p]` maps the inverse different to `ℤ_[p]`.** The prime of the embedding
is unramified, so it does not divide the different, and some `d` in the different has `‖φ d‖ = 1`;
for `x` in the inverse different, `x d` is an integer. -/
theorem norm_apply_le_one_of_mem_inv_differentIdeal {x : K}
    (hx : x ∈ (differentIdeal ℤ (𝓞 K) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)⁻¹) :
    ‖φ x‖ ≤ 1 := by
  have := (φ.padicPrime p).isPrime
  have hunr : ¬ (φ.padicPrime p).asIdeal ∣ differentIdeal ℤ (𝓞 K) := by
    rw [not_dvd_differentIdeal_iff, ← Ideal.ramificationIdx_eq_one_iff,
      ← Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]
    exact φ.ramificationIdx_padicPrime
  obtain ⟨d, hd, hdP⟩ := Set.not_subset.mp (mt Ideal.dvd_iff_le.mpr hunr)
  have hd1 : ‖φ d‖ = 1 := (φ.norm_apply_ringOfIntegers_le_one d).antisymm <|
    not_lt.mp fun h ↦ hdP ((mem_padicPrime_iff _ _).mpr h)
  have hne : (differentIdeal ℤ (𝓞 K) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr differentIdeal_ne_bot
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff _).mp <|
    (FractionalIdeal.mem_inv_iff hne).mp hx d (FractionalIdeal.mem_coeIdeal_of_mem _ hd)
  have h := φ.norm_apply_ringOfIntegers_le_one a
  rwa [RingOfIntegers.coe_eq_algebraMap, ha, map_mul, norm_mul, hd1, mul_one] at h

/-- **Common denominators at an embedding.** If `φ` maps the finitely many elements `x i` of `K` to
`ℤ_[p]`, there is an integer `a` of `K` such that `φ a` is a unit of `ℤ_[p]` and every `a * x i` is
an integer of `K`. -/
theorem exists_norm_apply_eq_one_and_forall_coe_eq_mul {ι : Type*} [_root_.Finite ι] {x : ι → K}
    (hx : ∀ i, ‖φ (x i)‖ ≤ 1) :
    ∃ a : 𝓞 K, ‖φ a‖ = 1 ∧ ∀ i, ∃ b : 𝓞 K, (b : K) = a * x i := by
  classical
  have := Fintype.ofFinite ι
  have hd (i) : ∃ b d : 𝓞 K, ‖φ d‖ = 1 ∧ (b : K) = d * x i := by
    obtain ⟨b, d, h⟩ := (φ.padicPrime p).exists_primeCompl_mul_eq_of_integer (x i) <| by
      simpa using (φ.norm_apply_le_norm_apply_iff p (x i) 1).mp (by simpa using hx i)
    refine ⟨b, d, (φ.norm_apply_ringOfIntegers_le_one d).antisymm <| not_lt.mp fun hlt ↦
      d.property ((mem_padicPrime_iff _ _).mpr hlt), ?_⟩
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, ← h, mul_comm]
  choose b d hd hb using hd
  refine ⟨∏ i, d i, by simp [hd], fun i ↦ ⟨(∏ j ∈ Finset.univ.erase i, d j) * b i, ?_⟩⟩
  simp only [RingOfIntegers.coe_eq_algebraMap] at hb ⊢
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, map_mul, hb, mul_assoc]

/-- **An embedding into `ℚ_[p]` is determined by its prime.** This is special to `ℚ_[p]`, which has
no nontrivial continuous automorphisms: conjugate embeddings into an extension of `ℚ_[p]` have the
same prime. -/
theorem padicPrime_injective :
    Function.Injective fun φ : K →+* ℚ_[p] ↦ φ.padicPrime p := by
  intro φ ψ h
  have hnorm (x : K) : ‖φ x‖ = ‖ψ x‖ := by
    rw [← mk_padicPrime_apply, ← mk_padicPrime_apply]
    exact congrArg (fun v ↦ FinitePlace.mk v x) h
  ext x
  by_contra hne
  -- a rational number `r` close to `φ x` is equally close to `ψ x`
  obtain ⟨r, hr⟩ := Padic.rat_dense p (φ x) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hr' : ‖ψ x - r‖ = ‖φ x - r‖ := by simpa using (hnorm (x - r)).symm
  have hle := (Padic.nonarchimedean (φ x - (r : ℚ_[p])) ((r : ℚ_[p]) - ψ x)).trans
    (max_le le_rfl ((norm_sub_rev _ _).trans hr').le)
  rw [sub_add_sub_cancel] at hle
  exact (hle.trans_lt hr).false

/-- **The valuation at the prime of an embedding into `ℚ_[p]`.** For `x ≠ 0` in `K`, the valuation
of `x` at the prime of `φ : K →+* ℚ_[p]` is the `p`-adic valuation of `φ x`, in the multiplicative
normalisation, where a uniformizer has valuation `WithZero.exp (-1)`. -/
theorem valuation_padicPrime {x : K} (hx : x ≠ 0) :
    (φ.padicPrime p).valuation K x = WithZero.exp (-(φ x).valuation) := by
  -- Instance search does not find `Nontrivial ℚ_[p]` within its budget.
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have h := φ.mk_padicPrime_apply x
  rw [FinitePlace.apply_eq_absNorm_zpow _ hx, FinitePlace.maximalIdeal_mk, φ.absNorm_padicPrime,
    Padic.norm_eq_zpow_neg_valuation ((map_ne_zero φ).mpr hx)] at h
  rw [← zpow_right_injective₀ (Nat.cast_pos.mpr hp.out.pos)
    (Nat.cast_ne_one.mpr hp.out.ne_one) h, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)]

/-- **The valuation of an embedding into `ℚ_[p]` is that of its prime.** If a number field `K`
embeds into `ℚ_[p]` by `φ`, then the adic valuation of the prime `φ.padicPrime p` is the `p`-adic
valuation `v_p ∘ φ`, read multiplicatively: it is `Padic.mulValuation` pulled back along `φ`. -/
theorem valuation_padicPrime_eq_comap_mulValuation :
    (φ.padicPrime p).valuation K = Padic.mulValuation.comap φ := by
  -- Instance search does not find `Nontrivial ℚ_[p]` within its budget.
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simp [φ.valuation_padicPrime hx, (map_ne_zero φ).mpr hx]

/-- The extension of an embedding `φ : K →+* ℚ_[p]` to the completion of `K` at the prime of `φ`
preserves the norm. -/
theorem norm_adicCompletionExtension (x : (φ.padicPrime p).adicCompletion K) :
    ‖φ.adicCompletionExtension p x‖ = ‖x‖ := by
  rw [← φ.norm_adicCompletionExtension_pow_localDegree p, φ.localDegree_padicPrime, pow_one]

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver in
/-- **The completion at the prime of an embedding into `ℚ_[p]` is `ℚ_[p]`.** The extension of
`φ : K →+* ℚ_[p]` to the completion of `K` at the prime of `φ` is bijective. It also preserves the
norm (`RingHom.norm_adicCompletionExtension`). For a place assumed to have local degree one, an
isomorphism is `HeightOneSpectrum.adicCompletionEquivPadic`. -/
theorem adicCompletionExtension_bijective : Function.Bijective (φ.adicCompletionExtension p) := by
  -- Instance search does not find `Nontrivial ℚ_[p]` within its budget.
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  refine ⟨(φ.adicCompletionExtension p).injective, ?_⟩
  -- the extension is a homomorphism of `ℚ_[p]`-algebras with values in `ℚ_[p]`
  rw [← φ.coe_adicCompletionAlgHom p]
  exact (φ.adicCompletionAlgHom p).augmentation_surjective

end RingHom

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver in
/-- **The primes of embeddings into `ℚ_[p]`.** A prime `v` of `𝓞 K` above `p` is the prime of an
embedding `K →+* ℚ_[p]` exactly when its ramification index and its residue degree over `ℚ` are
both one. -/
theorem IsDedekindDomain.HeightOneSpectrum.exists_padicPrime_eq_iff {K : Type*} [Field K]
    [NumberField K] {p : ℕ} [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [hv : v.asIdeal.LiesOver
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.out⟩).asIdeal] :
    (∃ φ : K →+* ℚ_[p], φ.padicPrime p = v) ↔
      v.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ v.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.ramificationIdx_padicPrime, φ.inertiaDeg_padicPrime⟩
  · rintro ⟨he, hf⟩
    -- The completion at `v` has degree `e f = 1` over `ℚ_[p]`, so it is `ℚ_[p]`.
    have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    have h : Module.finrank ℚ_[p] (v.adicCompletion K) = 1 := by
      rw [v.finrank_padic_eq_finrank_adicCompletion p, finrank_adicCompletion, he, hf, mul_one]
    -- Instance search does not find these two within its budget.
    have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
    have : Module.Free ℚ_[p] (v.adicCompletion K) := Module.Free.of_divisionRing ..
    obtain ⟨e⟩ := Module.nonempty_algEquiv_iff_finrank_eq_one.mpr h
    exact ⟨_, TauCeti.NumberField.padicPrime_comp_algebraMap_adicCompletion K p ℚ_[p] ⟨v, hv⟩
      e.symm.toAlgHom⟩

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

/-- The prime of an embedding into `ℚ_[p]` determines the embedding, and the primes obtained are
those above `p` with ramification index and residue degree one. -/
private theorem padicPrime_bijective : Function.Bijective
    (fun φ ↦ ⟨(φ.padicPrime p).asIdeal, ⟨(φ.padicPrime p).isPrime, φ.liesOver_span_padicPrime p⟩,
      (Ideal.ramificationIdx_ringOfIntegers_rat_eq_int _).symm.trans φ.ramificationIdx_padicPrime,
      (Ideal.inertiaDeg_ringOfIntegers_rat_eq_int _).symm.trans φ.inertiaDeg_padicPrime⟩ :
      (K →+* ℚ_[p]) → {P : Ideal (𝓞 K) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ∧
        P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = 1}) := by
  refine ⟨fun φ ψ hφψ ↦ ?_, fun P ↦ ?_⟩
  · exact RingHom.padicPrime_injective (HeightOneSpectrum.ext (congrArg Subtype.val hφψ))
  · obtain ⟨P, ⟨hP, hPp⟩, he, hf⟩ := P
    have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
      simpa using (Fact.out : p.Prime).ne_zero
    let v : HeightOneSpectrum (𝓞 K) := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P⟩
    have hv : v.asIdeal.LiesOver
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal := by
      have hgen := Rat.HeightOneSpectrum.natGenerator_primesEquiv_symm (R := 𝓞 ℚ) ⟨p, Fact.out⟩
      rw [Rat.HeightOneSpectrum.liesOver_asIdeal_iff Ideal.IsPrime.ne_top', hgen]
      exact (TauCeti.NumberField.liesOver_span_natCast_iff Ideal.IsPrime.ne_top').mp hPp
    obtain ⟨φ, hφ⟩ := (HeightOneSpectrum.exists_padicPrime_eq_iff (p := p) v).mpr
      ⟨(Ideal.ramificationIdx_ringOfIntegers_rat_eq_int P).trans he,
        (Ideal.inertiaDeg_ringOfIntegers_rat_eq_int P).trans hf⟩
    exact ⟨φ, Subtype.ext (congrArg HeightOneSpectrum.asIdeal hφ)⟩

variable (K p) in
/-- **The embeddings of a number field into `ℚ_[p]` are its primes of degree one**: sending an
embedding to its prime `RingHom.padicPrime` is a bijection from the embeddings `K → ℚ_[p]` to the
primes of `𝓞 K` above `p` with ramification index and residue degree one. -/
noncomputable def ringHomPadicEquivPrimesOver :
    (K →+* ℚ_[p]) ≃ {P : Ideal (𝓞 K) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ∧
      P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = 1} :=
  .ofBijective _ padicPrime_bijective

/-- The prime corresponding to an embedding into `ℚ_[p]` is `RingHom.padicPrime`. -/
@[simp]
theorem coe_ringHomPadicEquivPrimesOver_apply (φ : K →+* ℚ_[p]) :
    (ringHomPadicEquivPrimesOver K p φ : Ideal (𝓞 K)) = (φ.padicPrime p).asIdeal :=
  (rfl)

/-- The standard lattice is contained in the span of the vectors `(φ a)_φ` for `a ∈ 𝓞 K`, by
Nakayama's lemma and the Chinese remainder theorem. -/
private theorem span_range_basisFun_le_span_range_algHom_padic :
    Submodule.span ℤ_[p] (Set.range (Pi.basisFun ℚ_[p] (K →ₐ[ℚ] ℚ_[p]))) ≤ Submodule.span ℤ_[p]
      (Set.range fun (a : 𝓞 K) (φ : K →ₐ[ℚ] ℚ_[p]) ↦ φ (a : K)) := by
  classical
  have := Fintype.ofFinite (K →ₐ[ℚ] ℚ_[p])
  -- it suffices to generate the standard lattice modulo `p`
  refine Submodule.le_of_le_smul_of_le_jacobson (I := IsLocalRing.maximalIdeal ℤ_[p])
    (Submodule.fg_span (Set.finite_range _))
    (IsLocalRing.ringJacobson_eq_maximalIdeal (R := ℤ_[p])).ge (Submodule.span_le.mpr ?_)
  rintro _ ⟨φ, rfl⟩
  rw [Pi.basisFun_apply]
  have hcop : Pairwise (Function.onFun IsCoprime fun ψ : K →ₐ[ℚ] ℚ_[p] ↦
      ((ψ : K →+* ℚ_[p]).padicPrime p).asIdeal) := fun ψ ψ' hne ↦ by
    have := ((ψ : K →+* ℚ_[p]).padicPrime p).isMaximal
    have := ((ψ' : K →+* ℚ_[p]).padicPrime p).isMaximal
    exact Ideal.isCoprime_of_isMaximal fun h ↦ hne <| AlgHom.toRingHom_injective <|
      RingHom.padicPrime_injective (HeightOneSpectrum.ext h)
  obtain ⟨a, ha⟩ := Ideal.exists_forall_sub_mem_ideal hcop (Pi.single φ (1 : 𝓞 K))
  set e : (K →ₐ[ℚ] ℚ_[p]) → ℚ_[p] := Pi.single φ 1 with he
  let v : (K →ₐ[ℚ] ℚ_[p]) → ℚ_[p] := fun ψ ↦ ψ (a : K)
  have hlt (ψ : K →ₐ[ℚ] ℚ_[p]) : ‖(e - v) ψ‖ < 1 := by
    have h := (RingHom.mem_padicPrime_iff _ _).mp (ha ψ)
    rw [Pi.sub_apply, norm_sub_rev, he]
    rcases eq_or_ne ψ φ with rfl | hne
    · simpa using h
    · simpa [Pi.single_eq_of_ne hne] using h
  refine Submodule.mem_sup.mpr ⟨_, Submodule.subset_span ⟨a, rfl⟩, e - v, ?_,
    add_sub_cancel _ _⟩
  -- the entries of `e - v` are divisible by `p`, and the quotient is in the standard lattice
  have hp0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  have hw : (p : ℚ_[p])⁻¹ • (e - v) ∈
      Submodule.span ℤ_[p] (Set.range (Pi.basisFun ℚ_[p] (K →ₐ[ℚ] ℚ_[p]))) := by
    refine ((Pi.basisFun ℚ_[p] _).mem_span_padicInt_iff_norm_repr_le_one _).mpr fun ψ ↦ ?_
    have h : ‖(e - v) ψ‖ ≤ ‖(p : ℚ_[p])‖ := by
      have := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one ((e - v) ψ) 0).mp (by simpa using hlt ψ)
      simpa using this
    rw [Pi.basisFun_repr, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ h (norm_nonneg _)
  have hmem := Submodule.smul_mem_smul
    ((IsLocalRing.mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p))) hw
  rwa [← algebraMap_smul ℚ_[p] (p : ℤ_[p]), map_natCast, smul_inv_smul₀ hp0] at hmem

/-- **The ring of integers spans the product of the unit balls.** For a number field `K` and any
prime `p`, the `ℤ_[p]`-span of the vectors `(φ a)_φ` for `a ∈ 𝓞 K`, indexed by the embeddings
`φ : K →ₐ[ℚ] ℚ_[p]`, consists of the vectors with all entries in `ℤ_[p]`. -/
theorem mem_span_range_algHom_padic_iff {x : (K →ₐ[ℚ] ℚ_[p]) → ℚ_[p]} :
    x ∈ Submodule.span ℤ_[p]
        (Set.range fun (a : 𝓞 K) (φ : K →ₐ[ℚ] ℚ_[p]) ↦ φ (a : K)) ↔ ∀ φ, ‖x φ‖ ≤ 1 := by
  constructor
  · intro hx φ
    refine (LinearMap.proj φ : ((K →ₐ[ℚ] ℚ_[p]) → ℚ_[p]) →ₗ[ℤ_[p]] ℚ_[p]).norm_apply_le_of_mem_span
      PadicInt.norm_algebraMap_le_one zero_le_one ?_ hx
    rintro _ ⟨a, rfl⟩
    exact (φ : K →+* ℚ_[p]).norm_apply_ringOfIntegers_le_one a
  · intro hx
    exact span_range_basisFun_le_span_range_algHom_padic <|
      ((Pi.basisFun ℚ_[p] _).mem_span_padicInt_iff_norm_repr_le_one x).mpr (by simpa using hx)

end NumberField
