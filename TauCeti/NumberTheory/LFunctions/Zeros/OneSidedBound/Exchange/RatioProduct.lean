/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.MainPair
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Exchange.LValueProd

import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder

/-!
# `Γ_j` of a twist as a squared product of ratios

Let `D` be admissible data with `m = 2 ^ e` lifts and `r = 3 ^ e'`, let `1 ≤ j ≤ m`, and let
`Γ_j(ϑ)` be the product of the L-values of the three exchange pairs `p_* = (ν_*, z_*)`,
`p₊ = (ν₊, m)` and `p₋ = (ν₋, m / 2)` of `j` (`AdmissibleData.exchangeLValueProd`), twisted by a
weight-zero tame character `ϑ` whose modulus `T` is disjoint from the auxiliary places of `D`.
By `AdmissibleData.exchangeLValueProd_eq_mul`, `Γ_j(ϑ) / Γ_j(1)` is a power of `∏_{v ∈ T} N(v)`
times the square of the product of the ratios `ratio((ν_i, z), ϑ, ±1)` over the points
`1 ≤ z ≤ z_i` of the three pairs. The pair `(ν_*, z)` is a main pair for `j` when
`7 (m / 2) < z ≤ z_*`, which gives `k / 2` points, `k = r + 1 - m`; every other factor comes from
a ramified pair, and there are `7 (m / 2) + m + m / 2 = 5 m` of them.

## Main results

* `AdmissibleData.isRamified_of_hasWeightTamePart_zpow`: a critical pair with tame part `ω ^ n`,
  `n ∈ ℤ`, `q₂ ∤ |n|`, is ramified.
* `AdmissibleData.isMainPair_mainExchangePair`: for `1 ≤ j ≤ m`, `p_*` is a main pair for `j`.
* `AdmissibleData.exists_exchangeLValueProd_eq_mul_prod_ratio_sq`: there are `e ≥ 0`, main pairs
  `(p_a)_{a ∈ A}` for `j` with `2 #A = k`, and ramified pairs `(q_b)_{b ∈ B}` with signs `s_b`
  and `#B = 5 m`, none depending on the twist, such that for every `ϑ` as above
  `Γ_j(ϑ) = (∏_{v ∈ T} N(v))^e (∏_a ratio(p_a, ϑ, 1) ∏_b ratio(q_b, ϑ, s_b))² Γ_j(1)`.

## Provenance

Adapts `New.Data.isMainPair_lowerPoint_exchangePair_none`,
`New.Data.isRamified_lowerPoint_exchangePair`, `New.Data.heckeValueProd_eq_mul_prod_ratio_sq` and
`New.Data.exists_heckeValueProd_eq_mul_prod_ratio` in
`src/New/OneLift/HeckeValues/TwistedValueHeights.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
There the twist is a twist of the data; here `ϑ` is any weight-zero tame character whose modulus
is disjoint from the auxiliary places, and the uniformizers are a parameter.
-/

public noncomputable section

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter Finset
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "s" => 22 * D.e

local notation "E" => P.hostField (22 * D.e)

variable {D} in
/-- A critical pair whose character has tame part `ω ^ n` for an integer `n` with `q₂ ∤ |n|` is
ramified. -/
theorem isRamified_of_hasWeightTamePart_zpow {t B : ℕ}
    {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B} {c : InfinitePlace E → ℕ}
    {n : ℤ} (hn : ¬ P.q₂ s ∣ n.natAbs)
    (h : (P.hostCMType s).HasWeightTamePart (fun w ↦ -(c w : ℤ))
      (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ n) p.character) :
    p.IsRamified := by
  obtain rfl := p.negWeight_eq_of_hasWeightTamePart h
  refine p.isRamified_iff.2
    ⟨fun w hw ↦ D.conjPlace_notMem_auxiliaryPrimePlaces hw, _, h, fun w ↦ ?_⟩
  have h_ne := (D.completedAuxiliaryResidueChar_pow_ne_one_iff w n.natAbs).2 ⟨w.property, hn⟩
  rcases Int.natAbs_eq n with h_eq | h_eq <;> rw [h_eq] <;> simpa using h_ne

variable (W : WeilData (P.hostCMType (22 * D.e)))
  {ϖ : ∀ v : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))),
    (v.adicCompletion (P.hostField (22 * D.e)))ˣ}

/-- For `1 ≤ j ≤ m`, the pair `p_* = (μ_j⁰ υ₁ ^ n, z_*)` is a main pair for `j`. -/
theorem isMainPair_mainExchangePair {j : ℕ} (hj₁ : 1 ≤ j) (hj : j ≤ 2 ^ D.e) :
    D.IsMainPair (D.mainExchangePair W hj) j := by
  have h7 : 7 * 2 ^ D.e ≤ 3 ^ D.e' := by
    have := D.three_pow_eight_le_cutoff
    calc 7 * 2 ^ D.e ≤ x * x := Nat.mul_le_mul (by omega) D.chainLength_le_cutoff
      _ = x ^ 2 := (sq x).symm
      _ ≤ x ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ 3 ^ D.e' := D.rank_mem.1
  have h2 : 2 ≤ 2 ^ D.e := Nat.le_self_pow D.e_pos.ne' 2
  refine ⟨hj₁, hj, ?_, ?_, ?_, fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [mainExchangePair_point, mainPairPoint_def]
    generalize 2 ^ D.e = m at *
    generalize 3 ^ D.e' = r at *
    omega
  · rw [mainExchangePair_point, mainPairPoint_def]
    generalize 2 ^ D.e = m at *
    generalize 3 ^ D.e' = r at *
    omega
  · simpa [negWeight_mainExchangePair] using D.hasWeightTamePart_untwistedLiftChar_mul_pow W j
  · simp [negWeight_mainExchangePair]
  · have := D.mainPairShift_add_mainPairPoint_le j (P.hostPlaceEquiv s w)
    simp only [negWeight_mainExchangePair, mainPairShift_def, mainPairPoint_def] at this ⊢
    generalize D.liftWeight j (P.hostPlaceEquiv s w) = κ at *
    generalize 2 ^ D.e = m at *
    generalize 3 ^ D.e' = r at *
    omega

/-- The pair `p` lowered to the point `y` when `1 ≤ y ≤ z`, and `p` otherwise. -/
private def atPoint {K : Type} [Field K] [NumberField K] [IsCMField K] {Φ : CMType K}
    {Q : Finset (HeightOneSpectrum (𝓞 K))} {t B : ℕ} (p : CriticalPair Φ Q t B) (y : ℕ) :
    CriticalPair Φ Q t B :=
  if h : 0 < y ∧ y ≤ p.point then p.lowerPoint y h.1 h.2 else p

private theorem isRamified_atPoint {K : Type} [Field K] [NumberField K] [IsCMField K]
    {Φ : CMType K} {Q : Finset (HeightOneSpectrum (𝓞 K))} {t B : ℕ} {p : CriticalPair Φ Q t B}
    (hp : p.IsRamified) (y : ℕ) : (atPoint p y).IsRamified := by
  unfold atPoint
  split_ifs
  exacts [(CriticalPair.isRamified_lowerPoint _ _ _ _).2 hp, hp]

/-- The ratio product of `p = (ν, z)` at `ϑ ^ σ` is the product of the ratios of `(ν, y)` at `ϑ`
and `σ`, `1 ≤ y ≤ z`. -/
private theorem normOnePartialLRatioProd_zpow_eq_prod {K : Type} [Field K] [NumberField K]
    [IsCMField K] {Φ : CMType K} {Q T : Finset (HeightOneSpectrum (𝓞 K))} {t B : ℕ}
    (ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ) (p : CriticalPair Φ Q t B)
    (ϑ : NormOneTameCharacter (maximalRealSubfield K) K T) (σ : ℤ) :
    normOnePartialLRatioProd p.automorphicCharacter ϖ Q (ϑ.automorphicCharacter ^ σ) T p.point =
      ∏ y ∈ Ioc 0 p.point, (atPoint p y).ratio ϖ ϑ σ := by
  rw [normOnePartialLRatioProd_def, ← Icc_add_one_left_eq_Ioc, zero_add]
  refine prod_congr rfl fun y hy ↦ ?_
  obtain ⟨hy₁, hy⟩ := mem_Icc.1 hy
  have hy₀ : 0 < y := hy₁
  simp only [atPoint, hy₀, hy, and_self, ↓reduceDIte]
  rw [CriticalPair.ratio_def,
    CriticalPair.automorphicCharacter_lowerPoint, CriticalPair.lowerPoint_point]

/-- **`Γ_j(ϑ)` as a squared product of ratios.** For `1 ≤ j ≤ m` and uniformizers `ϖ` there are
an exponent `e`, main pairs `(p_a)_{a ∈ A}` for `j` with `2 #A = k = r + 1 - m`, and ramified
pairs `(q_b)_{b ∈ B}` with signs `s_b` and `#B = 5 m`, none depending on the twist, such that
for every weight-zero tame character `ϑ` whose modulus `T` is disjoint from the auxiliary places,
`Γ_j(ϑ) = (∏_{v ∈ T} N(v))^e (∏_a ratio(p_a, ϑ, 1) ∏_b ratio(q_b, ϑ, s_b))² Γ_j(1)`. -/
theorem exists_exchangeLValueProd_eq_mul_prod_ratio_sq
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion (P.hostField (22 * D.e))) = WithZero.exp (-1))
    {j : ℕ} (hj₁ : 1 ≤ j) (hj : j ≤ 2 ^ D.e) :
    ∃ (e : ℕ) (A : Finset ℕ) (B : Finset (Σ _ : Option Bool, ℕ))
      (p : ℕ → CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces (5 * 3 ^ D.e') (4 * D.b))
      (q : (Σ _ : Option Bool, ℕ) →
        CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces (5 * 3 ^ D.e') (4 * D.b))
      (σ : (Σ _ : Option Bool, ℕ) → ℤˣ),
      2 * #A = 3 ^ D.e' + 1 - 2 ^ D.e ∧ #B = 5 * 2 ^ D.e ∧
      (∀ a ∈ A, D.IsMainPair (p a) j) ∧ (∀ b, (q b).IsRamified) ∧
      ∀ (T : Finset (HeightOneSpectrum (𝓞 E)))
        (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T), Disjoint D.auxiliaryPrimePlaces T →
        D.exchangeLValueProd W ϖ hj ϑ = (∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ e *
          ((∏ a ∈ A, (p a).ratio ϖ ϑ 1) * ∏ b ∈ B, (q b).ratio ϖ ϑ (σ b)) ^ 2 *
            D.exchangeLValueProd W ϖ hj (1 : NormOneTameCharacter (maximalRealSubfield E) E ∅) := by
  have h_main := D.isMainPair_mainExchangePair W hj₁ hj
  have h2 : 2 ≤ 2 ^ D.e := Nat.le_self_pow D.e_pos.ne' 2
  have hm : Even (2 ^ D.e) := (Nat.even_pow' D.e_pos.ne').2 even_two
  have hr : Odd (3 ^ D.e') := Odd.pow (by decide)
  let pair : Option Bool → CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces (5 * 3 ^ D.e')
    (4 * D.b) := fun i ↦ i.elim (D.mainExchangePair W hj) (D.signExchangePair W · j)
  let bound : Option Bool → ℕ := fun i ↦ i.elim (7 * (2 ^ D.e / 2)) D.signPoint
  refine ⟨D.mainPairPoint ^ 2 + D.signPoint true ^ 2 + D.signPoint false ^ 2,
    Ioc (7 * (2 ^ D.e / 2)) D.mainPairPoint, univ.sigma fun i ↦ Ioc 0 (bound i),
    atPoint (D.mainExchangePair W hj), fun b ↦ atPoint (pair b.1) b.2,
    fun b ↦ if b.1 = some false then -1 else 1, ?_, ?_, fun a ha ↦ ?_, fun b ↦ ?_,
    fun T ϑ hT ↦ ?_⟩
  · rw [Nat.card_Ioc, mainPairPoint_def]
    obtain ⟨m', hm'⟩ := hm
    obtain ⟨r', hr'⟩ := hr
    omega
  · simp only [card_sigma, Nat.card_Ioc, Fintype.sum_option, Fintype.sum_bool, bound, Option.elim,
      signPoint_true, signPoint_false]
    obtain ⟨m', hm'⟩ := hm
    omega
  · obtain ⟨ha₁, ha₂⟩ := mem_Ioc.1 ha
    have hz : 0 < a ∧ a ≤ (D.mainExchangePair W hj).point := ⟨by omega, by simpa using ha₂⟩
    simp only [atPoint, hz, and_self, ↓reduceDIte]
    exact h_main.lowerPoint hz.1 hz.2 (by omega)
  · refine isRamified_atPoint ?_ _
    have hq : 8 * 2 ^ D.e < P.q₂ s := P.eight_mul_two_pow_lt_q₂ (by omega)
    have hj' : ¬ P.q₂ s ∣ j := Nat.not_dvd_of_pos_of_lt hj₁ (by omega)
    rcases b with ⟨_ | plus, y⟩
    · exact h_main.isRamified
    · change (D.signExchangePair W plus j).IsRamified
      refine isRamified_of_hasWeightTamePart_zpow (c := fun _ ↦ D.signPoint plus)
        (n := if plus then (j : ℤ) else -j) ?_ ?_
      swap
      · rw [signExchangePair_character]
        exact D.hasWeightTamePart_zpow_mul_chiM_zpow W plus j
      cases plus <;> simpa using hj'
  · have h_prod
        (p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces (5 * 3 ^ D.e') (4 * D.b)) :
        p.ratioProd ϖ ϑ = ∏ y ∈ Ioc 0 p.point, (atPoint p y).ratio ϖ ϑ 1 := by
      rw [CriticalPair.ratioProd_def, ← normOnePartialLRatioProd_zpow_eq_prod, zpow_one]
    have h_neg := normOnePartialLRatioProd_zpow_eq_prod ϖ (D.signExchangePair W false j) ϑ (-1)
    rw [zpow_neg_one, signExchangePair_point] at h_neg
    rw [D.exchangeLValueProd_eq_mul W hϖ hj ϑ hT, h_prod, h_prod, h_neg, prod_sigma,
      Fintype.prod_option, Fintype.prod_bool, mainExchangePair_point, signExchangePair_point,
      ← prod_Ioc_consecutive _ (Nat.zero_le (7 * (2 ^ D.e / 2)))
        (by rw [mainPairPoint_def]; omega : 7 * (2 ^ D.e / 2) ≤ D.mainPairPoint)]
    simp only [bound, pair, Option.elim, reduceCtorEq, ↓reduceIte, Units.val_one,
      Units.val_neg, Option.some.injEq, Bool.true_eq_false]
    ring

end TauCeti.OneSidedBound.AdmissibleData
