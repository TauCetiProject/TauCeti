/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.CircleMethod.HankelArc
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Div

/-!
# The exact-denominator part of a Hankel-rank stratum

A frequency vector `b ∈ K^L` lies on the stratum `A_m ∖ A_(m-1)` of the Hankel-rank arcs exactly
when its frequency `α = ∑_{r=1}^{L} b_r T^(-r)` has a Padé approximant `h₁ / h₂` of level `m` but
none of lower level; for `2 m ≤ L` this approximant is reduced and unique. The *exact-denominator
arc* `U_m` consists of the points of the stratum whose approximant has a denominator of degree
exactly `m`. These are the frequencies that agree through `T^(-L)` with a reduced fraction
`h₁ / h₂`, `h₂` monic of degree `m` and `deg h₁ < m`, and such a fraction is determined by `b`.
The good part of each major arc is thereby parametrized by pairs of polynomials, the chart on
which the major-arc exponential sums of Browning and Sawin are evaluated.

The forward map sends a pair `(h₁, h₂)` to its *fraction frequency*, the first `L` Laurent
coefficients of `h₁ / h₂` at infinity. For monic `h₂` these are the coefficients of the polynomial
part `(T^L h₁) /ₘ h₂` of `T^L h₁ / h₂`, so they are polynomial in the coefficients of `h₁` and
`h₂`.

## Main definitions

* `TauCeti.fractionFrequency L h₁ h₂`: the first `L` Laurent coefficients of `h₁ / h₂` at
  infinity.
* `TauCeti.reducedFractionPairs K m`: the coprime pairs `(h₁, h₂)` with `h₂` monic of degree `m`
  and `deg h₁ < m`.
* `TauCeti.exactDenominatorArc K L m`: the exact-denominator arc `U_m ⊆ A_m ∖ A_(m-1)`.
* `TauCeti.exactDenominatorChart`: for `2 m ≤ L`, the bijection from `reducedFractionPairs K m`
  onto `U_m` given by the fraction frequency.

## Main results

* `TauCeti.fractionFrequency_eq_iff_inftyValuation_le`: `fractionFrequency L h₁ h₂` is the
  unique `b` whose frequency agrees with `h₁ / h₂` through `T^(-L)`.
* `TauCeti.isFrequencyPadeApproximant_iff_fractionFrequency_eq`: a fraction whose denominator has
  degree exactly `m` is a Padé approximant of level `m` of `b` exactly when `b` is its fraction
  frequency.
* `TauCeti.forall_fractionFrequency_notMem_hankelArc_iff`: for `2 m ≤ L + 1`, the fraction
  frequency of `h₁ / h₂` lies outside `A_(m-1)` exactly when `h₁` and `h₂` are coprime.
* `TauCeti.image_fractionFrequency_reducedFractionPairs`: for `2 m ≤ L + 1`, `U_m` is the image
  of the reduced pairs.
* `TauCeti.bijOn_fractionFrequency`: for `2 m ≤ L`, the fraction frequency is a bijection from
  the reduced pairs onto `U_m`.
* `TauCeti.mem_exactDenominatorArc_iff_natDegree_eq`: for `2 m ≤ L`, a point of the stratum lies
  in `U_m` exactly when its unique Padé approximant has a denominator of degree `m`.
* `TauCeti.mem_exactDenominatorArc_iff_det_ne_zero`: for `2 m ≤ L`, `U_m` is the part of `A_m`
  where the leading `m × m` block `(b_(i+j-1))_{1 ≤ i, j ≤ m}` of `H_m(b)` is invertible, so
  `U_m` is cut out of `A_m` by the nonvanishing of one Hankel minor.
* `TauCeti.exactDenominatorArc_zero`, `TauCeti.exactDenominatorArc_one`: `U_0 = {0}`, and for
  `L ≠ 0` the arc `U_1` consists of the geometric progressions `b_r = c a^r` with `c ≠ 0`.

## References

* T. D. Browning and W. Sawin, *A geometric version of the circle method*, Ann. of Math. (2) 191
  (2020), 893–948, §2, Lemma 2.4, and §3, Lemma 3.1 with its proof.
-/

public section

open Polynomial Matrix

namespace TauCeti

variable {K : Type*} [Field K] {L m : ℕ} {b : Fin L → K} {h₁ h₂ : K[X]}

/-! ### The frequency vector of a fraction -/

variable (L) in
/-- The *fraction frequency* of `h₁ / h₂`: its first `L` Laurent coefficients at infinity, with
entry `r` the coefficient of `T^(-(r+1))`. For monic `h₂` with `deg h₁ < deg h₂` it is read off
from the polynomial part `(T^L h₁) /ₘ h₂` of `T^L h₁ / h₂`, whose coefficient of `T^(L-1-r)` is
entry `r`; see `TauCeti.fractionFrequency_eq_iff_inftyValuation_le`. -/
noncomputable def fractionFrequency (h₁ h₂ : K[X]) : Fin L → K :=
  fun r => ((X ^ L * h₁) /ₘ h₂).coeff (L - 1 - r)

variable (L) in
theorem fractionFrequency_apply (h₁ h₂ : K[X]) (r : Fin L) :
    fractionFrequency L h₁ h₂ r = ((X ^ L * h₁) /ₘ h₂).coeff (L - 1 - r) :=
  (rfl)

variable (L) in
/-- The zero fraction has zero frequency. -/
@[simp]
theorem fractionFrequency_zero_left (h₂ : K[X]) : fractionFrequency L 0 h₂ = 0 := by
  funext r
  simp [fractionFrequency_apply]

/-- The numerator `T^L α` of the fraction frequency is the polynomial part of `T^L h₁ / h₂`. -/
theorem frequencyNumerator_fractionFrequency (hdeg : h₁.degree < h₂.natDegree) :
    frequencyNumerator (fractionFrequency L h₁ h₂) = (X ^ L * h₁) /ₘ h₂ := by
  refine frequencyNumerator_eq_of_degree_lt ?_
  by_cases hmon : h₂.Monic
  · refine degree_divByMonic_lt_of_degree_lt hmon ?_
    rw [degree_mul, degree_X_pow, Nat.cast_add, add_comm (h₂.natDegree : WithBot ℕ)]
    exact WithBot.add_lt_add_left WithBot.coe_ne_bot hdeg
  · simp [divByMonic_eq_of_not_monic _ hmon]

/-- The polynomial form of the fraction frequency: `b` is the fraction frequency of `h₁ / h₂`
exactly when the error `h₂ · T^L α - T^L h₁` has degree `< deg h₂`. -/
theorem fractionFrequency_eq_iff_degree_lt (hmon : h₂.Monic) (hdeg : h₁.degree < h₂.natDegree) :
    fractionFrequency L h₁ h₂ = b ↔
      (h₂ * frequencyNumerator b - X ^ L * h₁).degree < (h₂.natDegree : WithBot ℕ) := by
  constructor
  · rintro rfl
    have h := modByMonic_add_div (X ^ L * h₁) h₂
    rw [frequencyNumerator_fractionFrequency hdeg,
      show h₂ * ((X ^ L * h₁) /ₘ h₂) - X ^ L * h₁ = -((X ^ L * h₁) %ₘ h₂) by
        linear_combination h,
      degree_neg, ← degree_eq_natDegree hmon.ne_zero]
    exact degree_modByMonic_lt _ hmon
  · intro hE
    -- The error is minus the remainder, so `T^L α` is the quotient.
    obtain ⟨hq, -⟩ := div_modByMonic_unique (f := X ^ L * h₁) (frequencyNumerator b)
      (X ^ L * h₁ - h₂ * frequencyNumerator b) hmon
      ⟨by ring, by rwa [← neg_sub, degree_neg, degree_eq_natDegree hmon.ne_zero]⟩
    funext r
    rw [fractionFrequency_apply, hq, coeff_frequencyNumerator]

/-- A fraction whose denominator is monic of degree exactly `m` is a Padé approximant of level
`m` of `b` exactly when `b` is its fraction frequency. -/
theorem isFrequencyPadeApproximant_iff_fractionFrequency_eq [DecidableEq (RatFunc K)]
    (hmon : h₂.Monic) (hdeg : h₂.natDegree = m) (h₁deg : h₁.degree < m) :
    IsFrequencyPadeApproximant m b h₁ h₂ ↔ fractionFrequency L h₁ h₂ = b := by
  subst hdeg
  rw [isFrequencyPadeApproximant_iff_degree_lt, fractionFrequency_eq_iff_degree_lt hmon h₁deg]
  exact ⟨fun h => h.2.2.2, fun h => ⟨hmon, le_rfl, h₁deg, h⟩⟩

/-- **The fraction frequency as Laurent coefficients.** For monic `h₂` with `deg h₁ < deg h₂`,
the fraction frequency of `h₁ / h₂` is the unique `b` whose frequency agrees with `h₁ / h₂`
through `T^(-L)`, that is `α - h₁ / h₂ = O(T^(-L-1))` at infinity. -/
theorem fractionFrequency_eq_iff_inftyValuation_le [DecidableEq (RatFunc K)] (hmon : h₂.Monic)
    (hdeg : h₁.degree < h₂.natDegree) :
    fractionFrequency L h₁ h₂ = b ↔
      RatFunc.inftyValuation K (frequencyRatFunc b -
          algebraMap K[X] (RatFunc K) h₁ / algebraMap K[X] (RatFunc K) h₂) ≤
        WithZero.exp (-(L : ℤ) - 1) := by
  rw [← isFrequencyPadeApproximant_iff_fractionFrequency_eq hmon rfl hdeg]
  refine ⟨fun h => ?_, fun h => ⟨hmon, le_rfl, hdeg, ?_⟩⟩
  · simpa using h.inftyValuation_le
  · simpa using h

/-- A fraction with monic denominator of degree `≤ m` is a Padé approximant of level `m` of its
fraction frequency. -/
theorem isFrequencyPadeApproximant_fractionFrequency [DecidableEq (RatFunc K)] (hmon : h₂.Monic)
    (hdeg : h₂.natDegree ≤ m) (h₁deg : h₁.degree < h₂.natDegree) :
    IsFrequencyPadeApproximant m (fractionFrequency L h₁ h₂) h₁ h₂ :=
  isFrequencyPadeApproximant_iff_degree_lt.mpr ⟨hmon, hdeg, h₁deg,
    ((fractionFrequency_eq_iff_degree_lt hmon h₁deg).mp rfl).trans_le (by exact_mod_cast hdeg)⟩

/-- The fraction frequency of `h₁ / h₂` lies in the Hankel-rank arc `A_m` when `h₂` has degree
`≤ m` and `deg h₁ < deg h₂`. -/
theorem fractionFrequency_mem_hankelArc (hdeg : h₂.natDegree ≤ m)
    (h₁deg : h₁.degree < h₂.natDegree) : fractionFrequency L h₁ h₂ ∈ hankelArc K L m := by
  classical
  by_cases hmon : h₂.Monic
  · exact mem_hankelArc_iff_exists_isFrequencyPadeApproximant.mpr
      ⟨h₁, h₂, isFrequencyPadeApproximant_fractionFrequency hmon hdeg h₁deg⟩
  -- Division by a non-monic polynomial is zero by convention, and `0 ∈ A_0 ⊆ A_m`.
  have h0 : fractionFrequency L h₁ h₂ = 0 := by
    funext r
    simp [fractionFrequency_apply, divByMonic_eq_of_not_monic _ hmon]
  rw [h0]
  exact hankelArc_mono L (Nat.zero_le m) (by simp)

/-- **Reduced fractions lie on the rank stratum.** For `2 m ≤ L + 1`, the fraction frequency of
`h₁ / h₂`, with `h₂` monic of degree `m` and `deg h₁ < m`, lies outside every arc `A_k` with
`k < m` exactly when `h₁` and `h₂` are coprime. -/
theorem forall_fractionFrequency_notMem_hankelArc_iff (hmL : 2 * m ≤ L + 1) (hmon : h₂.Monic)
    (hdeg : h₂.natDegree = m) (h₁deg : h₁.degree < m) :
    (∀ k < m, fractionFrequency L h₁ h₂ ∉ hankelArc K L k) ↔ IsCoprime h₁ h₂ := by
  classical
  subst hdeg
  refine ⟨(isFrequencyPadeApproximant_fractionFrequency hmon le_rfl h₁deg).isCoprime,
    fun hc k hk hb => ?_⟩
  -- An approximant `g₁ / g₂` of lower level has the same cross products as `h₁ / h₂`, so the
  -- coprimality of `h₁` and `h₂` forces `h₂ ∣ g₂`, which is too large a divisor.
  obtain ⟨g₁, g₂, hg⟩ := mem_hankelArc_iff_exists_isFrequencyPadeApproximant.mp hb
  obtain ⟨hgmon, hgdeg, -, hgE⟩ := isFrequencyPadeApproximant_iff_degree_lt.mp hg
  have hcross := mul_eq_mul_of_degree_mul_frequencyNumerator_sub_lt
    ((fractionFrequency_eq_iff_degree_lt hmon h₁deg).mp rfl) hgE (by omega) (by omega)
  have hdvd : h₂ ∣ g₂ := hc.symm.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left h₂ g₁)
  have := natDegree_le_of_dvd hdvd hgmon.ne_zero
  omega

/-! ### Reduced pairs and the exact-denominator arc -/

variable (K) in
/-- The *reduced pairs* of degree `m`: the pairs `(h₁, h₂)` of polynomials with `h₂` monic of
degree `m`, `deg h₁ < m`, and `h₁` coprime to `h₂`. They are the reduced fractions `h₁ / h₂`
with denominator of degree exactly `m`, parametrized by the `2 m` free coefficients of `h₁` and
`h₂`. -/
def reducedFractionPairs (m : ℕ) : Set (K[X] × K[X]) :=
  {p | p.2.Monic ∧ p.2.natDegree = m ∧ p.1.degree < m ∧ IsCoprime p.1 p.2}

theorem mem_reducedFractionPairs_iff {p : K[X] × K[X]} :
    p ∈ reducedFractionPairs K m ↔
      p.2.Monic ∧ p.2.natDegree = m ∧ p.1.degree < m ∧ IsCoprime p.1 p.2 :=
  Iff.rfl

variable (K) in
/-- The *exact-denominator arc* `U_m`: the points `b` of the stratum `A_m ∖ A_(m-1)` whose
frequency agrees through `T^(-L)` with a fraction `h₁ / h₂`, `h₂` monic of degree exactly `m` and
`deg h₁ < m`. For `2 m ≤ L` such a fraction is the unique Padé approximant of level `m` of `b`
(`TauCeti.mem_exactDenominatorArc_iff_natDegree_eq`), so `U_m` is the part of the stratum whose
reduced Padé denominator has degree exactly `m`. -/
def exactDenominatorArc (L m : ℕ) : Set (Fin L → K) :=
  {b | (∀ k < m, b ∉ hankelArc K L k) ∧
    ∃ h₁ h₂ : K[X], h₂.Monic ∧ h₂.natDegree = m ∧ h₁.degree < m ∧ fractionFrequency L h₁ h₂ = b}

theorem mem_exactDenominatorArc_iff :
    b ∈ exactDenominatorArc K L m ↔ (∀ k < m, b ∉ hankelArc K L k) ∧
      ∃ h₁ h₂ : K[X], h₂.Monic ∧ h₂.natDegree = m ∧ h₁.degree < m ∧
        fractionFrequency L h₁ h₂ = b :=
  Iff.rfl

/-- The exact-denominator arc `U_m` lies in the arc `A_m`. -/
theorem exactDenominatorArc_subset_hankelArc : exactDenominatorArc K L m ⊆ hankelArc K L m := by
  rintro _ ⟨-, h₁, h₂, -, hdeg, h₁deg, rfl⟩
  exact fractionFrequency_mem_hankelArc hdeg.le (hdeg ▸ h₁deg)

/-- Points of the exact-denominator arc `U_m` lie outside every arc `A_k` with `k < m`. -/
theorem notMem_hankelArc_of_mem_exactDenominatorArc (hb : b ∈ exactDenominatorArc K L m)
    {k : ℕ} (hk : k < m) : b ∉ hankelArc K L k :=
  hb.1 k hk

/-- The exact-denominator arc `U_m` in terms of Padé approximants: the points of the stratum
`A_m ∖ A_(m-1)` with a Padé approximant of level `m` whose denominator has degree `m`. -/
theorem mem_exactDenominatorArc_iff_exists_isFrequencyPadeApproximant [DecidableEq (RatFunc K)] :
    b ∈ exactDenominatorArc K L m ↔ (∀ k < m, b ∉ hankelArc K L k) ∧
      ∃ h₁ h₂ : K[X], IsFrequencyPadeApproximant m b h₁ h₂ ∧ h₂.natDegree = m := by
  refine and_congr_right fun _ => ⟨fun ⟨h₁, h₂, hmon, hdeg, h₁deg, hb⟩ =>
    ⟨h₁, h₂, (isFrequencyPadeApproximant_iff_fractionFrequency_eq hmon hdeg h₁deg).mpr hb, hdeg⟩,
    fun ⟨h₁, h₂, h, hdeg⟩ => ⟨h₁, h₂, h.monic, hdeg, hdeg ▸ h.degree_lt, ?_⟩⟩
  exact (isFrequencyPadeApproximant_iff_fractionFrequency_eq h.monic hdeg
    (hdeg ▸ h.degree_lt)).mp h

/-- For `2 m ≤ L`, a point of the stratum `A_m ∖ A_(m-1)` lies in the exact-denominator arc `U_m`
exactly when its Padé approximant of level `m`, which is unique, has a denominator of degree
`m`. -/
theorem mem_exactDenominatorArc_iff_natDegree_eq [DecidableEq (RatFunc K)] (hmL : 2 * m ≤ L)
    (hb : ∀ k < m, b ∉ hankelArc K L k) (h : IsFrequencyPadeApproximant m b h₁ h₂) :
    b ∈ exactDenominatorArc K L m ↔ h₂.natDegree = m := by
  rw [mem_exactDenominatorArc_iff_exists_isFrequencyPadeApproximant]
  refine ⟨fun ⟨_, g₁, g₂, hg, hgdeg⟩ => ?_, fun hdeg => ⟨hb, h₁, h₂, h, hdeg⟩⟩
  rwa [(h.unique hg hmL hb).2]

/-- **The exact-denominator arc as an image.** For `2 m ≤ L + 1`, the exact-denominator arc
`U_m` is the set of fraction frequencies of the reduced pairs of degree `m`. -/
theorem image_fractionFrequency_reducedFractionPairs (hmL : 2 * m ≤ L + 1) :
    (fun p : K[X] × K[X] => fractionFrequency L p.1 p.2) '' reducedFractionPairs K m =
      exactDenominatorArc K L m := by
  ext b
  constructor
  · rintro ⟨⟨h₁, h₂⟩, ⟨hmon, hdeg, h₁deg, hc⟩, rfl⟩
    exact ⟨(forall_fractionFrequency_notMem_hankelArc_iff hmL hmon hdeg h₁deg).mpr hc,
      h₁, h₂, hmon, hdeg, h₁deg, rfl⟩
  · rintro ⟨hb, h₁, h₂, hmon, hdeg, h₁deg, rfl⟩
    exact ⟨(h₁, h₂), ⟨hmon, hdeg, h₁deg,
      (forall_fractionFrequency_notMem_hankelArc_iff hmL hmon hdeg h₁deg).mp hb⟩, rfl⟩

/-- For `2 m ≤ L`, distinct reduced pairs of degree `m` have distinct fraction frequencies. -/
theorem injOn_fractionFrequency (hmL : 2 * m ≤ L) :
    Set.InjOn (fun p : K[X] × K[X] => fractionFrequency L p.1 p.2) (reducedFractionPairs K m) := by
  classical
  rintro ⟨h₁, h₂⟩ ⟨hmon, hdeg, h₁deg, hc⟩ ⟨g₁, g₂⟩ ⟨hgmon, hgdeg, hg₁deg, -⟩ hfg
  simp only at hfg
  -- Both pairs are Padé approximants of level `m` of the same point of the stratum.
  have h := (isFrequencyPadeApproximant_iff_fractionFrequency_eq (b := fractionFrequency L h₁ h₂)
    hmon hdeg h₁deg).mpr rfl
  have hg := (isFrequencyPadeApproximant_iff_fractionFrequency_eq hgmon hgdeg hg₁deg).mpr hfg.symm
  have hb := (forall_fractionFrequency_notMem_hankelArc_iff (L := L) (by omega) hmon hdeg
    h₁deg).mpr hc
  obtain ⟨rfl, rfl⟩ := h.unique hg hmL hb
  rfl

/-- **The exact-denominator chart.** For `2 m ≤ L`, the fraction frequency is a bijection from
the reduced pairs of degree `m` onto the exact-denominator arc `U_m`. -/
theorem bijOn_fractionFrequency (hmL : 2 * m ≤ L) :
    Set.BijOn (fun p : K[X] × K[X] => fractionFrequency L p.1 p.2) (reducedFractionPairs K m)
      (exactDenominatorArc K L m) := by
  rw [← image_fractionFrequency_reducedFractionPairs (by omega)]
  exact (injOn_fractionFrequency hmL).bijOn_image

/-- **The exact-denominator chart** `(h₁, h₂) ↦ b`, for `2 m ≤ L`: the identification of the
reduced pairs of degree `m` with the exact-denominator arc `U_m` sending `(h₁, h₂)` to the first
`L` Laurent coefficients of `h₁ / h₂`. -/
noncomputable def exactDenominatorChart (hmL : 2 * m ≤ L) :
    reducedFractionPairs K m ≃ exactDenominatorArc K L m :=
  (bijOn_fractionFrequency hmL).equiv _

@[simp]
theorem coe_exactDenominatorChart_apply (hmL : 2 * m ≤ L) (p : reducedFractionPairs K m) :
    (exactDenominatorChart hmL p : Fin L → K) = fractionFrequency L p.val.1 p.val.2 :=
  (rfl)

@[simp]
theorem fractionFrequency_exactDenominatorChart_symm_apply (hmL : 2 * m ≤ L)
    (b : exactDenominatorArc K L m) :
    fractionFrequency L ((exactDenominatorChart hmL).symm b).val.1
      ((exactDenominatorChart hmL).symm b).val.2 = b := by
  rw [← coe_exactDenominatorChart_apply hmL, Equiv.apply_symm_apply]

/-- The inverse of the exact-denominator chart sends a point of `U_m` to its Padé approximant of
level `m`. -/
theorem isFrequencyPadeApproximant_exactDenominatorChart_symm_apply [DecidableEq (RatFunc K)]
    (hmL : 2 * m ≤ L) (b : exactDenominatorArc K L m) :
    IsFrequencyPadeApproximant m (b : Fin L → K) ((exactDenominatorChart hmL).symm b).val.1
      ((exactDenominatorChart hmL).symm b).val.2 := by
  obtain ⟨hmon, hdeg, h₁deg, -⟩ := ((exactDenominatorChart hmL).symm b).property
  exact (isFrequencyPadeApproximant_iff_fractionFrequency_eq hmon hdeg h₁deg).mpr
    (fractionFrequency_exactDenominatorChart_symm_apply hmL b)

/-! ### The leading Hankel minor -/

/-- The leading columns `0, …, m - 1` of `H_m(b)` applied to `c` give the coefficients of
`p_c · T^L α`, where `p_c = ∑_j c_j T^j`. -/
private theorem submatrix_castSucc_mulVec_apply [DecidableEq K] {n : ℕ} (r : Fin n → Fin (L - m))
    (c : Fin m → K) (i : Fin n) :
    ((frequencyHankelMatrix L m b).submatrix r Fin.castSucc *ᵥ c) i =
      (ofFn m c * frequencyNumerator b).coeff (L - 1 - r i) := by
  -- Extend `c` by a zero entry in the last column.
  set c' : Fin (m + 1) → K := toFn (m + 1) (ofFn m c)
  have hc' : ofFn (m + 1) c' = ofFn m c := ofFn_comp_toFn_eq_id_of_natDegree_lt
    (Nat.lt_succ_of_le (natDegree_le_of_degree_le (ofFn_degree_lt c).le))
  rw [← hc', ← frequencyHankelMatrix_mulVec_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Fin.sum_univ_castSucc]
  simp [c', toFn, ofFn_coeff_eq_val_of_lt, ofFn_coeff_eq_zero_of_ge]

/-- A monic `g` of degree `< m` killing the coefficients of `T^m, …, T^(L-1)` in `g · T^L α`
gives a kernel vector of the leading `m × m` block of `H_m(b)`. -/
private theorem det_submatrix_eq_zero_of_monic (hmL : 2 * m ≤ L) {g : K[X]} (hg : g.Monic)
    (hdeg : g.natDegree < m)
    (hcoeff : ∀ t, m ≤ t → t < L → (g * frequencyNumerator b).coeff t = 0) :
    ((frequencyHankelMatrix L m b).submatrix (Fin.castLE (by omega : m ≤ L - m))
      Fin.castSucc).det = 0 := by
  classical
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨toFn m g, fun h => ?_, funext fun i => ?_⟩
  · have := congrFun h ⟨g.natDegree, hdeg⟩
    simp [toFn, hg.coeff_natDegree] at this
  · rw [submatrix_castSucc_mulVec_apply, ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg,
      Pi.zero_apply, Fin.val_castLE]
    exact hcoeff _ (by omega) (by omega)

/-- The leading `m × m` block of `H_m(b)` is invertible at the fraction frequency of a reduced
pair of degree `m`. -/
private theorem det_submatrix_fractionFrequency_ne_zero (hmL : 2 * m ≤ L) (hmon : h₂.Monic)
    (hdeg : h₂.natDegree = m) (h₁deg : h₁.degree < m) (hc : IsCoprime h₁ h₂) :
    ((frequencyHankelMatrix L m (fractionFrequency L h₁ h₂)).submatrix
      (Fin.castLE (by omega : m ≤ L - m)) Fin.castSucc).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨c, hc0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set N := frequencyNumerator (fractionFrequency L h₁ h₂)
  set p := ofFn m c
  have hp0 : p ≠ 0 := (map_ne_zero_iff _ (injective_ofFn _)).mpr hc0
  have hpdeg : p.natDegree < m := (natDegree_lt_iff_degree_lt hp0).mpr (ofFn_degree_lt c)
  -- The kernel vector says that `p · T^L α` has no terms in degrees `L - m, …, L - 1`, so its
  -- remainder `w` modulo `T^L` has degree `< L - m`.
  set w := (p * N) %ₘ X ^ L
  set u := (p * N) /ₘ X ^ L
  have hwu : w + X ^ L * u = p * N := modByMonic_add_div _ (X ^ L)
  have hw : w.degree < ((L - m : ℕ) : WithBot ℕ) := by
    refine degree_lt_iff_coeff_zero _ _ |>.mpr fun t ht => ?_
    rcases lt_or_ge t L with htL | htL
    · have h := congrFun hker ⟨L - 1 - t, by omega⟩
      rw [submatrix_castSucc_mulVec_apply, Fin.val_castLE, Pi.zero_apply,
        show L - 1 - (L - 1 - t) = t by omega] at h
      rwa [coeff_modByMonic_X_pow _ htL]
    · exact coeff_modByMonic_X_pow_of_le _ htL
  -- Clearing denominators, `T^L (p h₁ - h₂ u)` has degree `< L`, so `p h₁ = h₂ u`.
  have hE := (fractionFrequency_eq_iff_degree_lt (L := L) hmon (hdeg ▸ h₁deg)).mp rfl
  rw [hdeg] at hE
  have hlt : (X ^ L * (p * h₁ - h₂ * u)).degree < (L : WithBot ℕ) := by
    rw [show X ^ L * (p * h₁ - h₂ * u) = w * h₂ - (h₂ * N - X ^ L * h₁) * p by
      linear_combination (-h₂) * hwu]
    exact (degree_sub_le _ _).trans_lt (max_lt
      ((degree_mul_lt_of_degree_lt_of_natDegree_le hw hdeg.le).trans_le
        (by exact_mod_cast (by omega : L - m + m ≤ L)))
      ((degree_mul_lt_of_degree_lt_of_natDegree_le hE (Nat.le_pred_of_lt hpdeg)).trans_le
        (by exact_mod_cast (by omega : m + (m - 1) ≤ L))))
  have hcross : p * h₁ = h₂ * u := sub_eq_zero.mp <|
    (mul_eq_zero.mp (eq_zero_of_dvd_of_degree_lt (dvd_mul_right _ _)
      (by rwa [degree_X_pow]))).resolve_left (pow_ne_zero _ X_ne_zero)
  -- Coprimality then forces `h₂ ∣ p`, impossible for the nonzero `p` of degree `< m`.
  have hdvd : h₂ ∣ p := hc.symm.dvd_of_dvd_mul_left ⟨u, by rw [mul_comm h₁, hcross]⟩
  have := natDegree_le_of_dvd hdvd hp0
  omega

/-- **The exact-denominator arc is open in `A_m`.** For `2 m ≤ L`, a point `b` of `A_m` lies in
the exact-denominator arc `U_m` exactly when the leading `m × m` block `(b_(i+j-1))_{1 ≤ i, j ≤ m}`
of its Hankel matrix `H_m(b)` is invertible. -/
theorem mem_exactDenominatorArc_iff_det_ne_zero (hmL : 2 * m ≤ L) :
    b ∈ exactDenominatorArc K L m ↔ b ∈ hankelArc K L m ∧
      ((frequencyHankelMatrix L m b).submatrix (Fin.castLE (by omega : m ≤ L - m))
        Fin.castSucc).det ≠ 0 := by
  classical
  constructor
  · intro hb
    refine ⟨exactDenominatorArc_subset_hankelArc hb, ?_⟩
    rw [← image_fractionFrequency_reducedFractionPairs (by omega)] at hb
    obtain ⟨⟨h₁, h₂⟩, ⟨hmon, hdeg, h₁deg, hc⟩, rfl⟩ := hb
    exact det_submatrix_fractionFrequency_ne_zero hmL hmon hdeg h₁deg hc
  · rintro ⟨hbm, hdet⟩
    -- An invertible block rules out the lower arcs and denominators of degree `< m`.
    have hb : ∀ k < m, b ∉ hankelArc K L k := fun k hk hk' => hdet <| by
      obtain ⟨g, hg, hgdeg, hgc⟩ := mem_hankelArc_iff_exists_monic.mp
        (hankelArc_mono L (show k ≤ m - 1 by omega) hk')
      exact det_submatrix_eq_zero_of_monic hmL hg (by omega) fun t ht htL =>
        hgc t (by omega) htL
    obtain ⟨h₁, h₂, h⟩ := mem_hankelArc_iff_exists_isFrequencyPadeApproximant.mp hbm
    refine (mem_exactDenominatorArc_iff_natDegree_eq hmL hb h).mpr ?_
    obtain ⟨hmon, hdeg, -, hE⟩ := isFrequencyPadeApproximant_iff_degree_lt.mp h
    by_contra hne
    refine hdet (det_submatrix_eq_zero_of_monic hmL hmon (by omega) fun t ht htL => ?_)
    have h := coeff_eq_zero_of_degree_lt (hE.trans_le (by exact_mod_cast ht))
    rwa [coeff_sub, coeff_X_pow_mul', ite_eq_right (by omega), sub_zero] at h

/-! ### The arcs `U_0` and `U_1` -/

variable (K L) in
/-- The exact-denominator arc `U_0` is the zero vector alone, the frequency of the reduced pair
`(0, 1)`. -/
@[simp]
theorem exactDenominatorArc_zero : exactDenominatorArc K L 0 = {0} := by
  ext b
  simp only [mem_exactDenominatorArc_iff, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true,
    true_and, Set.mem_singleton_iff, Nat.cast_zero]
  constructor
  · rintro ⟨h₁, h₂, -, -, h₁deg, rfl⟩
    rw [degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp h₁deg), fractionFrequency_zero_left]
  · rintro rfl
    exact ⟨0, 1, monic_one, natDegree_one, by simp, fractionFrequency_zero_left L 1⟩

variable (L) in
/-- The fraction frequency of `c / (T - a)` is the geometric progression `b_r = c a^r`, the
expansion `c / (T - a) = ∑_{r ≥ 0} c a^r T^(-(r+1))`. -/
theorem fractionFrequency_C_X_sub_C (c a : K) :
    fractionFrequency L (C c) (X - C a) = fun r : Fin L => c * a ^ (r : ℕ) := by
  funext r
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hdeg : (X ^ L * C c).natDegree = L := by
    rw [mul_comm, natDegree_C_mul_X_pow _ _ hc]
  -- Only the leading coefficient `c` of `T^L c` contributes to the quotient by `T - a`.
  rw [fractionFrequency_apply, coeff_divByMonic_X_sub_C, hdeg,
    Finset.sum_eq_single_of_mem L (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) fun i _ hiL => by
      simp [hiL],
    show L - (L - 1 - r + 1) = r by omega]
  simp only [mul_comm (X ^ L), coeff_C_mul_X_pow, ↓reduceIte]
  exact mul_comm _ _

/-- For `L ≠ 0`, the exact-denominator arc `U_1` consists of the geometric progressions
`b_r = c a^r` with `c ≠ 0`, the frequencies of the reduced fractions `c / (T - a)`. -/
theorem exactDenominatorArc_one (hL : L ≠ 0) :
    exactDenominatorArc K L 1 = {b | ∃ c ≠ 0, ∃ a : K, b = fun r : Fin L => c * a ^ (r : ℕ)} := by
  rw [← image_fractionFrequency_reducedFractionPairs (by omega)]
  ext b
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_reducedFractionPairs_iff, Prod.exists]
  constructor
  · rintro ⟨h₁, h₂, ⟨hmon, hdeg, h₁deg, hc⟩, rfl⟩
    have h₂eq : h₂ = X - C (-h₂.coeff 0) := by
      rw [C_neg, sub_neg_eq_add]
      exact hmon.eq_X_add_C hdeg
    have h₁eq : h₁ = C (h₁.coeff 0) :=
      eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.mp (by exact_mod_cast h₁deg))
    obtain ⟨c, rfl⟩ : ∃ c, h₁ = C c := ⟨_, h₁eq⟩
    obtain ⟨a, rfl⟩ : ∃ a, h₂ = X - C a := ⟨_, h₂eq⟩
    refine ⟨c, fun h0 => ?_, a, fractionFrequency_C_X_sub_C L c a⟩
    rw [h0, C_0, isCoprime_zero_left] at hc
    exact not_isUnit_X_sub_C a hc
  · rintro ⟨c, hc, a, rfl⟩
    refine ⟨C c, X - C a, ⟨monic_X_sub_C a, natDegree_X_sub_C a, ?_, ?_⟩,
      fractionFrequency_C_X_sub_C L c a⟩
    · exact degree_C_le.trans_lt (by decide)
    · exact ⟨C c⁻¹, 0, by rw [zero_mul, add_zero, ← C_mul, inv_mul_cancel₀ hc, C_1]⟩

/-! ### Checks -/

/-- The fraction `T / (T² - T) = 1 / (T - 1)` is not reduced, and its frequency
`(1, 1, 1, 1)` lies in the lower arc `A_1`: the frequency of a non-coprime pair of degree two
drops to a smaller denominator. -/
example : fractionFrequency 4 (X : ℚ[X]) (X ^ 2 - X) ∈ hankelArc ℚ 4 1 := by
  have hmon : (X ^ 2 - X : ℚ[X]).Monic := by monicity!
  have hdeg : (X ^ 2 - X : ℚ[X]).natDegree = 2 := by compute_degree!
  by_contra h
  have hc := (forall_fractionFrequency_notMem_hankelArc_iff (L := 4) (by norm_num) hmon hdeg
    (by rw [degree_X]; decide)).mp fun k hk hk' =>
      h (hankelArc_mono 4 (show k ≤ 1 by omega) hk')
  have hX : (X : ℚ[X]) ∣ X ^ 2 - X := ⟨X - 1, by ring⟩
  exact not_isUnit_X (hc.isUnit_of_dvd' dvd_rfl hX)

end TauCeti
