/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Marked.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Marked.ScalingExponent
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LetterEmbedding
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.DivisorConstant

import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ExceptionalPrimes.ResidueField
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.APlaceOrbit
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.ConjugateFixed
import TauCeti.NumberTheory.NumberField.CMField.PadicEmbedding
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# The Frobenius cycle of a marked prime

Fix admissible data `D`, its cyclotomic host field `E = P.hostField (22 * D.e)` at level
`s = 22 * D.e`, an exceptional prime `p`, and an embedding `ι : ℂ →+* F` into an ultrametric
normed field over `ℚ_[p]` with induced integral scalars `𝒪 = ι.integralScalarSubring`, the
subring `{z : ℂ | ‖ι z‖ ≤ 1}` of complex numbers carried into the valuation ring of `F`. For any
prime `l` of
`𝓞 E` and any orbit `t` of length `N = orderOf (u(-p)) / o₀(p)` under multiplication by
`u(-p ^ o₀(p))` inside the labels inducing `l` or `l.conjPlace`, exceptionality automatically
forces `l` to be split (`l.conjPlace ≠ l`), and the localized letter embeddings
`Parameters.letterEmbedding` along `t` assemble into a `TauCeti.FrobeniusCycle` over
`Localization.AtPrime l.asIdeal` and `𝒪` with prime `p`, exponent `o₀(p)`, and alternating
parities given by whether `t i` induces `l`
(`AdmissibleData.IsExceptional.exists_frobeniusCycle`).

The general large-degree criterion `AdmissibleData.isLargeDegree_of_frobeniusCycle` and its
exceptional-prime specialization `AdmissibleData.IsExceptional.isLargeDegree_of_frobeniusCycle`
both live in `Marked/CycleScales.lean`. When a cycle with `T.p = p`
additionally satisfies the counting identity
`D.heckeScalingExponent p ι l = x * D.b * #{i | T.isEven i = true}` (as supplied by an a-place
orbit), three times its divisor constant is bounded by
`12 * D.heckeScalingExponent p ι l / (2 ^ D.e * p)`
(`AdmissibleData.three_mul_divisorConstant_le_of_heckeScalingExponent`).

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.IsExceptional.exists_frobeniusCycle`: construction of the
  `FrobeniusCycle` over `Localization.AtPrime l.asIdeal` and `ι.integralScalarSubring`.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.frobeniusCycle_p_eq`: any Frobenius cycle over
  `Localization.AtPrime l.asIdeal` for a marked prime `l ∈ Λ` at `p` has prime `p`.
* `TauCeti.OneSidedBound.Parameters.isEven_iff_hostPadicPrime_eq`: for a matching Frobenius cycle
  at a split prime `l`, a letter is even if and only if its infinite place induces `l`.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.exists_frobeniusCycle`: at a marked prime `l` there
  is a Frobenius cycle whose letters are the a-places inducing `l` or `l.conjPlace`, with letter
  maps the embeddings of the CM type or their conjugates, with exponent `o₀(p)` and
  `orderOf (u(-p)) / o₀(p)` letters.
* `TauCeti.OneSidedBound.AdmissibleData.heckeScalingExponent_eq_mul_card_isEven`: at an inert `p`
  with odd base order, for any Frobenius cycle whose letters index the a-places inducing `l` or its
  conjugate, `D.heckeScalingExponent p ι l` equals `x * D.b` times the number of even letters.
* `TauCeti.OneSidedBound.AdmissibleData.three_mul_divisorConstant_le_of_heckeScalingExponent`: the
  divisor-constant bound in terms of `D.heckeScalingExponent`.

## Provenance

Adapted from `New/UpperBound/Divisibility/MarkOperator.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at commit `72fead102f663d5c7a407964a13dc0cf9d977207`, declarations
`New.Data.IsMarked.exists_frobeniusCycle` and `New.Data.three_mul_divisorConstant_le`.
-/

public noncomputable section

open Finset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Real
open scoped NumberField NNReal

namespace TauCeti.OneSidedBound

namespace Parameters

/-- For a Frobenius cycle `T` over `Localization.AtPrime l.asIdeal` and `ι.integralScalarSubring` at
a split prime `l` of the host, if the letter map `T.ι i` agrees with `Φ.embedding τ` when `i` is
even and its complex conjugate when `i` is odd (where `Φ = P.hostCMType s`), then `i` is even if and
only if the infinite place `τ` induces `l`. -/
theorem isEven_iff_hostPadicPrime_eq (P : Parameters) (s : ℕ) {F : Type*} [NormedDivisionRing F]
    [IsUltrametricDist F] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {l : HeightOneSpectrum (𝓞 (P.hostField s))} (hl : l.conjPlace ≠ l) {N : ℕ}
    (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) ι.integralScalarSubring N) (i : ZMod N)
    (τ : InfinitePlace (P.hostField s))
    (hι : ∀ y : Localization.AtPrime l.asIdeal,
      (T.ι i y : ℂ) = (if T.isEven i then (P.hostCMType s).embedding τ
        else ComplexEmbedding.conjugate ((P.hostCMType s).embedding τ))
          (algebraMap (Localization.AtPrime l.asIdeal) (P.hostField s) y)) :
    T.isEven i = true ↔ P.hostPadicPrime s p ι (P.hostPlaceEquiv s τ) = l := by
  have hprime := RingHom.padicPrime_comp_eq_of_localization p (T.ι i) fun z ↦ by
    rw [hι, ← IsScalarTower.algebraMap_apply]
  have hτ : P.hostPadicPrime s p ι (P.hostPlaceEquiv s τ) =
      (ι.comp ((P.hostCMType s).embedding τ)).padicPrime p := by
    rw [P.hostPadicPrime_def, P.embedding_hostCMType, AlgHom.toRingHom_eq_coe]
  rw [hτ]
  cases hi : T.isEven i
  · simp only [hi, Bool.false_eq_true, ↓reduceIte, RingHom.padicPrime_comp_star] at hprime
    simp only [Bool.false_eq_true, false_iff]
    exact fun heq ↦ hl (heq ▸ hprime)
  · simpa only [hi, ↓reduceIte, true_iff] using hprime

end Parameters

namespace AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- **The Frobenius cycle of an exceptional prime.** Let `p` be exceptional, `l` a prime of the
host `E`, `orderOf (u(-p)) = o₀(p) * N`, and `t : ZMod N → (ZMod (P.q₁ (22 * D.e)))ˣ` a cycle
advancing by `u(-p ^ o₀(p))` whose members all induce `l` or `l.conjPlace`. Then the letter
embeddings `P.letterEmbedding (22 * D.e) p ι l (t i)` form a `FrobeniusCycle` over
`Localization.AtPrime l.asIdeal` and `ι.integralScalarSubring` with prime `p`, exponent `o₀(p)`,
and parity `isEven i = true ↔ w_{t i} = l`. -/
theorem IsExceptional.exists_frobeniusCycle {D : AdmissibleData P vacuumBound x} {F : Type*}
    [NormedField F] [IsUltrametricDist F] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (h : D.IsExceptional p) (ι : ℂ →+* F)
    {l : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e)))}
    {N : ℕ} (h_order : orderOf (P.placeOfInt (22 * D.e) (-(p : ℤ))) = P.o₀ p * N)
    {t : ZMod N → (ZMod (P.q₁ (22 * D.e)))ˣ}
    (ht_succ : ∀ i : ZMod N, t (i + 1) = P.placeOfInt (22 * D.e) (-((p : ℤ) ^ P.o₀ p)) * t i)
    (ht_ind : ∀ i : ZMod N,
      P.hostPadicPrime (22 * D.e) p ι (t i) = l ∨
        P.hostPadicPrime (22 * D.e) p ι (t i) = l.conjPlace) :
    ∃ T : FrobeniusCycle (Localization.AtPrime l.asIdeal) ι.integralScalarSubring N,
      T.p = p ∧ T.e = P.o₀ p ∧
      (∀ i : ZMod N, T.isEven i = true ↔ P.hostPadicPrime (22 * D.e) p ι (t i) = l) ∧
      ∀ i : ZMod N, T.ι i = P.letterEmbedding (22 * D.e) p ι l (t i) (ht_ind i) := by
  classical
  have h11 : 11 ≤ p := P.eleven_le_of_legendreSym_ne_one (Fact.out : p.Prime).ne_zero
    h.legendreSym_ne_one
  have hw_sq : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (Nat.cast_nonneg p)
  have hw_mem : ((Real.sqrt p : ℝ) : ℂ) ∈ ι.integralScalarSubring :=
    ι.mem_integralScalarSubring_of_isIntegral (fun _ _ _ ↦ norm_pow _ _)
      (IsIntegral.of_pow (by decide : 0 < 2) (by rw [hw_sq]; exact isIntegral_natCast p))
  have : l.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [← P.padicPrime_comp_embeddingToward (22 * D.e) ι (ht_ind 0)]
    infer_instance
  have hpl : (p : 𝓞 (P.hostField (22 * D.e))) ∈ l.asIdeal :=
    (l.asIdeal.natCast_mem_iff_dvd_of_liesOver (p := p)).mpr (dvd_refl p)
  have hl : l.conjPlace ≠ l := P.conjPlace_ne_of_even_orderOf_placeOfInt hpl
    (even_iff_two_dvd.mpr ((dvd_pow_self 2 D.e_pos.ne').trans
      (h.two_pow_dvd_orderOf_placeOfInt Fact.out)))
  refine ⟨{
    p := p
    prime := Fact.out
    e := P.o₀ p
    five_le_pow := (by omega : 5 ≤ p).trans (Nat.le_self_pow h.odd_o₀.pos.ne' p)
    ι := fun i ↦ P.letterEmbedding (22 * D.e) p ι l (t i) (ht_ind i)
    isEven := fun i ↦ decide (P.hostPadicPrime (22 * D.e) p ι (t i) = l)
    isEven_add_one := fun i ↦ ?_
    w := ⟨((Real.sqrt p : ℝ) : ℂ), hw_mem⟩
    w_sq := Subtype.ext (by push_cast; exact hw_sq)
    card_residueField := ?_
    dvd_ι_add_one_sub_pow := fun i y ↦
      P.natCast_dvd_letterEmbedding_sub_pow (22 * D.e) ι h.legendreSym_eq_neg_one hl
        h.odd_o₀ (ht_succ i) (ht_ind i) (ht_ind (i + 1)) y },
    rfl, rfl, fun i ↦ decide_eq_true_iff, fun _ ↦ rfl⟩
  · rw [ht_succ, P.hostPadicPrime_placeOfInt_neg_pow_mul_eq_conjPlace (22 * D.e) ι (t i)
      h.legendreSym_eq_neg_one h.odd_o₀]
    rcases ht_ind i with hi | hi <;> simp [hi, hl]
  · rw [h.natCard_residueField l.asIdeal, h_order, pow_mul]

/-- Any Frobenius cycle over `Localization.AtPrime l.asIdeal` for a marked prime `l ∈ Λ` at `p`
has prime `p`. -/
theorem IsMarked.frobeniusCycle_p_eq {D : AdmissibleData P vacuumBound x} {F : Type*}
    [NormedDivisionRing F] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}
    (h : D.IsMarked p ι Λ) {l : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e)))} (hl : l ∈ Λ)
    {R : Type*} [CommRing R] {N : ℕ}
    (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) R N) : T.p = p :=
  T.p_eq_of_natCast_mem_maximalIdeal Fact.out <| by
    rw [← map_natCast (algebraMap (𝓞 (P.hostField (22 * D.e)))
      (Localization.AtPrime l.asIdeal)),
      ← IsLocalization.AtPrime.map_eq_maximalIdeal l.asIdeal]
    exact Ideal.mem_map_of_mem _ (h.natCast_mem_asIdeal hl)

/-- **The Frobenius cycle of a marked prime.** At a marked prime `l ∈ Λ` there is a Frobenius cycle
over `Localization.AtPrime l.asIdeal` and `ι.integralScalarSubring` whose letters are the a-places
inducing `l` or `l.conjPlace`, with letter maps the embeddings of `P.hostCMType (22 * D.e)` at even
letters and their complex conjugates at odd letters. Its exponent is `o₀(p)`, and its number `N` of
letters satisfies `orderOf (u(-p)) = o₀(p) * N`, as `IsExceptional.isLargeDegree_of_frobeniusCycle`
asks; its prime is `p` by `IsMarked.frobeniusCycle_p_eq`. -/
theorem IsMarked.exists_frobeniusCycle {D : AdmissibleData P vacuumBound x} {F : Type*}
    [NormedField F] [IsUltrametricDist F] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    {ι : ℂ →+* F} {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}
    (h : D.IsMarked p ι Λ) {l : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e)))} (hl : l ∈ Λ) :
    ∃ (N : ℕ) (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) ι.integralScalarSubring N)
      (t : ZMod N ≃ {τ : InfinitePlace (P.hostField (22 * D.e)) //
        P.hostPlaceEquiv (22 * D.e) τ ∈ D.aPlaces ∧
          (P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l ∨
            P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l.conjPlace)}),
      T.e = P.o₀ p ∧ orderOf (P.placeOfInt (22 * D.e) (-(p : ℤ))) = P.o₀ p * N ∧
      ∀ (s : ZMod N) (y : Localization.AtPrime l.asIdeal),
        (T.ι s y : ℂ) = (if T.isEven s then (P.hostCMType (22 * D.e)).embedding (t s).val
          else ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding (t s).val))
            (algebraMap (Localization.AtPrime l.asIdeal) (P.hostField (22 * D.e)) y) := by
  obtain ⟨τ, hτ, rfl⟩ := h.exists_mem_aPlaces l hl
  obtain ⟨t, -, ht_inj, ht_succ, ht_range⟩ := D.exists_aPlaces_orbit ι
    h.isExceptional.legendreSym_eq_neg_one h.isExceptional.odd_o₀ hτ
  have h_order : orderOf (P.placeOfInt (22 * D.e) (-(p : ℤ))) =
      P.o₀ p * orderOf (P.placeOfInt (22 * D.e) (-(p : ℤ)) ^ P.o₀ p) := by
    rw [orderOf_pow_of_dvd h.isExceptional.odd_o₀.pos.ne' (P.o₀_dvd_orderOf_placeOfInt _ p),
      Nat.mul_div_cancel' (P.o₀_dvd_orderOf_placeOfInt _ p)]
  obtain ⟨T, -, hT_e, hT_even, hT_ι⟩ := h.isExceptional.exists_frobeniusCycle ι h_order
    ht_succ fun i ↦ ((ht_range (t i)).mp ⟨i, rfl⟩).2
  -- Read the orbit of labels as an orbit of infinite places.
  let t' := (Equiv.ofInjective t ht_inj).trans
    ((P.hostPlaceEquiv (22 * D.e)).subtypeEquiv (q := (· ∈ Set.range t))
      fun σ ↦ (ht_range _).symm).symm
  have ht' (s) : P.hostPlaceEquiv (22 * D.e) (t' s).val = t s := by simp [t']
  refine ⟨_, T, t', hT_e, h_order, fun s y ↦ ?_⟩
  rw [P.embedding_hostCMType, ht', hT_ι, P.coe_letterEmbedding]
  by_cases hs : P.hostPadicPrime (22 * D.e) p ι (t s) = P.hostPadicPrime (22 * D.e) p ι τ
  · rw [P.embeddingToward_of_eq _ hs, ite_eq_left ((hT_even s).mpr hs), AlgHom.toRingHom_eq_coe]
  · rw [P.embeddingToward_of_ne _ hs, ite_eq_right (mt (hT_even s).mp hs),
      AlgHom.toRingHom_eq_coe]

/-- Let `p` be inert in the quadratic base with `o₀(p)` odd. For any Frobenius cycle `T` with as
many letters as there are a-places inducing a prime `l` or `l.conjPlace`, the Hecke scaling exponent
`D.heckeScalingExponent p ι l` equals `x * D.b` times the number of even letters. No condition on
`l` is needed: the number of letters is even, so `l` cannot be its own conjugate. -/
theorem heckeScalingExponent_eq_mul_card_isEven (D : AdmissibleData P vacuumBound x)
    {F : Type*} [NormedDivisionRing F] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (hp : legendreSym P.d p = -1) (ho₀ : Odd (P.o₀ p))
    {l : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e)))}
    {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N : ℕ} (T : FrobeniusCycle W R N)
    {Q : InfinitePlace (P.hostField (22 * D.e)) → Prop}
    (hQ : ∀ τ : InfinitePlace (P.hostField (22 * D.e)),
      Q τ ↔ P.hostPlaceEquiv (22 * D.e) τ ∈ D.aPlaces ∧
        (P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l ∨
          P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l.conjPlace))
    (t : ZMod N ≃ Subtype Q) :
    letI := T.neZero
    D.heckeScalingExponent p ι l =
      x * D.b * (Finset.univ.filter fun s : ZMod N ↦ T.isEven s = true).card := by
  have := T.neZero
  classical
  have hN : N = #{σ ∈ D.aPlaces | P.hostPadicPrime (22 * D.e) p ι σ = l ∨
      P.hostPadicPrime (22 * D.e) p ι σ = l.conjPlace} := by
    rw [← ZMod.card N, Fintype.card_congr (t.trans
      ((P.hostPlaceEquiv (22 * D.e)).subtypeEquiv (q := fun σ ↦ σ ∈ D.aPlaces ∧
        (P.hostPadicPrime (22 * D.e) p ι σ = l ∨ P.hostPadicPrime (22 * D.e) p ι σ = l.conjPlace))
        hQ)), Fintype.card_subtype]
    exact congrArg Finset.card (by ext; simp)
  have hT := T.two_mul_card_filter_isEven
  -- If `l` were its own conjugate, `N` would be the length of an orbit, which would be odd.
  have hl : l.conjPlace ≠ l := fun hl ↦ by
    obtain ⟨hτ, hτl⟩ := (hQ _).mp (t 0).property
    rw [hl, or_self] at hτl
    obtain ⟨t', -, ht_inj, -, ht_range⟩ := D.exists_aPlaces_orbit ι hp ho₀ hτ
    have hcard : N = orderOf (P.placeOfInt (22 * D.e) (-(p : ℤ)) ^ P.o₀ p) := by
      rw [hN, ← Nat.card_zmod (orderOf _), ← Set.ncard_range_of_injective ht_inj,
        ← Set.ncard_coe_finset]
      exact congrArg Set.ncard (Set.ext fun σ ↦ by simp [ht_range, hτl])
    exact P.conjPlace_ne_of_even_orderOf_placeOfInt (hτl ▸ P.natCast_mem_hostPadicPrime _ ι _)
      (((hcard.symm.trans hT.symm) ▸ even_two_mul _).trans_dvd (orderOf_pow_dvd _)) hl
  rw [Finset.filter_or, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr
    fun _ _ h₁ h₂ ↦ hl (h₂.symm.trans h₁)),
    D.card_filter_hostPadicPrime_conjPlace ι hp ho₀ l] at hN
  rw [D.heckeScalingExponent_def]
  congr 1
  omega

/-- **Divisor-constant bound from the a-place count.** For any Frobenius cycle `T` with `T.p = p`
whose even letters count the a-places inducing `l`, three times the divisor constant at the source
rank and degree `x * D.b` is at most `12 * D.heckeScalingExponent p ι l / (2 ^ D.e * p)`. -/
theorem three_mul_divisorConstant_le_of_heckeScalingExponent (D : AdmissibleData P vacuumBound x)
    {W R F : Type*} [CommRing W] [IsLocalRing W] [CommRing R] [NormedDivisionRing F] {p N : ℕ}
    [NeZero N] [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    {l : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e)))}
    (T : FrobeniusCycle W R N) (hTp : T.p = p)
    (h_exp : D.heckeScalingExponent p ι l =
      x * D.b * (Finset.univ.filter fun i : ZMod N ↦ T.isEven i = true).card) :
    3 * T.divisorConstant (3 ^ D.e' + 1 - 2 ^ D.e) (x * D.b) (D.ceilLogLifts p) ≤
      12 * (D.heckeScalingExponent p ι l : ℝ) / ((2 ^ D.e : ℝ) * p) := by
  have hx2 : 2 ≤ x := (by decide : 2 ≤ 3 ^ 8).trans D.three_pow_eight_le_cutoff
  have hm : 1 < 2 ^ D.e := Nat.one_lt_two_pow D.e_pos.ne'
  have hbound := T.three_mul_divisorConstant_le_of_rank_bounds (x * D.b) hx2 hm
    D.chainLength_sq_mem.2 D.rank_mem.1
  rw [hTp, ← D.ceilLogLifts_def] at hbound
  refine hbound.trans_eq ?_
  have hN : (N : ℝ) = 2 * ((Finset.univ.filter fun i : ZMod N ↦ T.isEven i = true).card : ℝ) := by
    exact_mod_cast T.two_mul_card_filter_isEven.symm
  rw [hN, h_exp]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

end AdmissibleData

end TauCeti.OneSidedBound
