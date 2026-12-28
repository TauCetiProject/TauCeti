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
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.LargeDegree

import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ExceptionalPrimes.ResidueField
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Marked.CycleScales
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.ConjugateFixed
import TauCeti.NumberTheory.Padics.Basic

/-!
# The Frobenius cycle of a marked prime

Fix admissible data `D`, its cyclotomic host field `E = P.hostField (22 * D.e)` at level
`s = 22 * D.e`, an exceptional prime `p`, and an embedding `ι : ℂ →+* F` into an ultrametric
normed field over `ℚ_[p]` with valuation ring `𝒪 = ι.integralScalarSubring`. For any prime `l` of
`𝓞 E` and any orbit `t` of length `N = orderOf (u(-p)) / o₀(p)` under multiplication by
`u(-p ^ o₀(p))` inside the labels inducing `l` or `l.conjPlace`, exceptionality automatically
forces `l` to be split (`l.conjPlace ≠ l`), and the localized letter embeddings
`Parameters.letterEmbedding` along `t` assemble into a `TauCeti.FrobeniusCycle` over
`Localization.AtPrime l.asIdeal` and `𝒪` with prime `p`, exponent `o₀(p)`, and alternating
parities given by whether `t i` induces `l`
(`AdmissibleData.IsExceptional.exists_frobeniusCycle`).

Any Frobenius cycle satisfying the admissible-data numerical bounds (`3 ≤ T.p ≤ D.x₁`,
`T.e ≤ D.ceilLogLifts T.p`, `2 ^ D.e ≤ T.e * N`, and `N ≤ Fintype.card (InfinitePlace E)`)
satisfies the large-degree condition (`AdmissibleData.isLargeDegree_of_frobeniusCycle`), which
specializes to the cycle of an exceptional prime `p ≤ D.x₁`
(`AdmissibleData.IsExceptional.isLargeDegree_of_frobeniusCycle`). When a cycle with `T.p = p`
additionally satisfies the counting identity
`D.heckeScalingExponent p ι l = x * D.b * #{i | T.isEven i = true}` (as supplied by an a-place
orbit), three times its divisor constant is bounded by
`12 * D.heckeScalingExponent p ι l / (2 ^ D.e * p)`
(`AdmissibleData.three_mul_divisorConstant_le_of_heckeScalingExponent`).

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.IsExceptional.exists_frobeniusCycle`: construction of the
  `FrobeniusCycle` over `Localization.AtPrime l.asIdeal` and `ι.integralScalarSubring`.
* `TauCeti.OneSidedBound.AdmissibleData.isLargeDegree_of_frobeniusCycle`: the large-degree
  condition for a Frobenius cycle satisfying the admissible-data numerical bounds.
* `TauCeti.OneSidedBound.AdmissibleData.IsExceptional.isLargeDegree_of_frobeniusCycle`: the
  large-degree condition for the Frobenius cycle of an exceptional prime `p ≤ D.x₁`.
* `TauCeti.OneSidedBound.AdmissibleData.three_mul_divisorConstant_le_of_heckeScalingExponent`: the
  divisor-constant bound in terms of `D.heckeScalingExponent`.

## Provenance

Adapted from `New/UpperBound/Divisibility/MarkOperator.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at commit `72fead102f663d5c7a407964a13dc0cf9d977207`, declarations
`New.Data.IsMarked.exists_frobeniusCycle`, `New.Data.isLargeDegree_of_le_card`, and
`New.Data.three_mul_divisorConstant_le`.
-/

public noncomputable section

open Finset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Real
open scoped NumberField NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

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
  have hw_mem : ((Real.sqrt p : ℝ) : ℂ) ∈ ι.integralScalarSubring := by
    rw [RingHom.mem_integralScalarSubring]
    have hsq : ‖ι ((Real.sqrt p : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
      rw [← norm_pow, ← map_pow, hw_sq, map_natCast]
      exact TauCeti.norm_natCast_p_lt_one.le
    nlinarith [norm_nonneg (ι ((Real.sqrt p : ℝ) : ℂ))]
  have : l.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [← P.padicPrime_comp_embeddingToward (22 * D.e) ι (ht_ind 0)]
    infer_instance
  have hpl : (p : 𝓞 (P.hostField (22 * D.e))) ∈ l.asIdeal := by
    rw [← P.padicPrime_comp_embeddingToward (22 * D.e) ι (ht_ind 0)]
    exact (ι.comp (P.embeddingToward (22 * D.e) p ι l (t 0))).natCast_p_mem_padicPrime p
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
    w_sq := Subtype.ext hw_sq
    card_residueField := ?_
    dvd_ι_add_one_sub_pow := fun i y ↦
      P.natCast_dvd_letterEmbedding_sub_pow (22 * D.e) ι h.legendreSym_eq_neg_one hl
        h.odd_o₀ (ht_succ i) (ht_ind i) (ht_ind (i + 1)) y },
    rfl, rfl, fun i ↦ decide_eq_true_iff, fun _ ↦ rfl⟩
  · rw [ht_succ, P.hostPadicPrime_placeOfInt_neg_pow_mul_eq_conjPlace (22 * D.e) ι (t i)
      h.legendreSym_eq_neg_one h.odd_o₀]
    rcases ht_ind i with hi | hi <;> simp [hi, hl]
  · rw [h.natCard_residueField l.asIdeal, h_order, pow_mul]

/-- **Large-degree condition on admissible data.** Any Frobenius cycle `T` satisfying the
admissible-data numerical bounds (`3 ≤ T.p ≤ D.x₁`, `T.e ≤ D.ceilLogLifts T.p`,
`2 ^ D.e ≤ T.e * N`, and `N ≤ Fintype.card (InfinitePlace E)`) satisfies `IsLargeDegree` for the
source rank `3 ^ D.e' + 1 - 2 ^ D.e`, degree `x * D.b`, block size `D.ceilLogLifts T.p`, and
proportion `1 / ((2 ^ D.e) ^ 2 * f)`. -/
theorem isLargeDegree_of_frobeniusCycle (D : AdmissibleData P vacuumBound x) {W R : Type*}
    [CommRing W] [IsLocalRing W] [CommRing R] {N : ℕ} (T : FrobeniusCycle W R N)
    (hp3 : 3 ≤ T.p) (hp₁ : T.p ≤ D.x₁) (he : T.e ≤ D.ceilLogLifts T.p)
    (hlen : 2 ^ D.e ≤ T.e * N) (hN : N ≤ Fintype.card (InfinitePlace (P.hostField (22 * D.e)))) :
    T.IsLargeDegree (3 ^ D.e' + 1 - 2 ^ D.e) (x * D.b) (D.ceilLogLifts T.p)
      (1 / ((2 ^ D.e : ℝ) ^ 2 * Fintype.card (InfinitePlace (P.hostField (22 * D.e))))) := by
  have he' : T.e ≤ Nat.clog T.p (2 ^ D.e) := by rwa [← D.ceilLogLifts_def]
  obtain ⟨hr, hrk, hθ, hq, hbound⟩ := D.frobenius_cycle_degree_bounds hp3 hp₁ he' hlen hN
  have hqT : (T.q : ℝ) = (T.p : ℝ) ^ (T.e * N) := by
    rw [T.q_def, T.P_def, ← pow_mul, Nat.cast_pow]
  have hPT : (T.P : ℝ) = (T.p : ℝ) ^ T.e := by
    rw [T.P_def, Nat.cast_pow]
  rw [D.ceilLogLifts_def]
  refine ⟨hr, hrk, by simpa using hθ.1, by simpa using hθ.2, ?_, ?_⟩
  · exact_mod_cast (by simpa only [Nat.cast_mul, ← hqT] using hq :
      ((x * D.b : ℕ) : ℝ) ^ 4 ≤ (T.q : ℝ))
  · simpa only [hqT, hPT, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hbound

/-- **Large-degree condition at an exceptional prime.** If `p ≤ D.x₁` is exceptional and `T` is a
Frobenius cycle with `T.p = p`, `T.e = o₀(p)`, and `orderOf (u(-p)) = o₀(p) * N`, then `T`
satisfies `IsLargeDegree` for the source rank `3 ^ D.e' + 1 - 2 ^ D.e`, degree `x * D.b`, block
size `D.ceilLogLifts p`, and proportion `1 / ((2 ^ D.e) ^ 2 * f)`. -/
theorem IsExceptional.isLargeDegree_of_frobeniusCycle {D : AdmissibleData P vacuumBound x}
    {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {p N : ℕ} (h : D.IsExceptional p)
    (hp₁ : p ≤ D.x₁) (T : FrobeniusCycle W R N) (hTp : T.p = p) (hTe : T.e = P.o₀ p)
    (h_order : orderOf (P.placeOfInt (22 * D.e) (-(p : ℤ))) = P.o₀ p * N) :
    T.IsLargeDegree (3 ^ D.e' + 1 - 2 ^ D.e) (x * D.b) (D.ceilLogLifts p)
      (1 / ((2 ^ D.e : ℝ) ^ 2 * Fintype.card (InfinitePlace (P.hostField (22 * D.e))))) := by
  have hp : p.Prime := hTp ▸ T.prime
  have hp3 : 3 ≤ T.p := hTp.symm ▸ (by decide : 3 ≤ 11).trans
    (P.eleven_le_of_legendreSym_ne_one hp.ne_zero h.legendreSym_ne_one)
  have hlen : 2 ^ D.e ≤ T.e * N := by
    rw [hTe, ← h_order]
    exact Nat.le_of_dvd (orderOf_pos _) (h.two_pow_dvd_orderOf_placeOfInt hp)
  have hN_le : N ≤ Fintype.card (InfinitePlace (P.hostField (22 * D.e))) := by
    have hle : N ≤ orderOf (P.placeOfInt (22 * D.e) (-(p : ℤ))) := by
      rw [h_order]
      exact Nat.le_mul_of_pos_left N h.odd_o₀.pos
    have hcard : Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ =
        Fintype.card (InfinitePlace (P.hostField (22 * D.e))) :=
      (Fintype.card_congr (P.hostPlaceEquiv (22 * D.e))).symm
    exact hle.trans (orderOf_le_card_univ.trans_eq hcard)
  rw [← hTp]
  exact D.isLargeDegree_of_frobeniusCycle T hp3 (hTp.symm ▸ hp₁)
    (by rw [hTp, hTe]; exact h.o₀_le_ceilLogLifts) hlen hN_le

/-- **Divisor-constant bound at a marked prime.** For any Frobenius cycle `T` with `T.p = p` whose
even letters count the a-places inducing `l`, three times the divisor constant at the source rank
and degree `x * D.b` is at most `12 * D.heckeScalingExponent p ι l / (2 ^ D.e * p)`. -/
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

end TauCeti.OneSidedBound.AdmissibleData
