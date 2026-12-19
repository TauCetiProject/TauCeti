/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.InformationComplexity.MinimalError
public import TauCeti.NumericalAnalysis.InformationComplexity.Tractability
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.PSeries

/-!
# Tractability of linear problems on Hilbert spaces

Let `S_d : E_d → G_d` be a family of bounded linear operators, indexed by the dimension `d`, and
let `n(d, ε)` be the absolute-error information complexity of `S_d` on the unit ball of `E_d`
with all continuous linear functionals as information (`TauCeti.linearComplexity`). With the
one-based eigenvalues `λ_{d,j} = a_{j-1}(S_d)²` given by the approximation numbers of
`ContinuousLinearMap.singularValue`, the *tail constant* is
`C₂ = sup_{d ≥ 1} (∑_{j ≥ ⌈C₁ d^{q₁}⌉} λ_{d,j}^τ)^{1/τ} d^{-q₂}` in `ℝ≥0∞`
(`TauCeti.tailConstant`).

The minimal error with `n` functionals is at most `aₙ(S_d)` for every bounded `S_d`, so
`n(d, ε)` is at most the number of `j` with `a_j(S_d) ≥ ε`; the first `⌈C₁ d^{q₁}⌉ - 1` of them
are at most `C₁ d^{q₁}`, and the others at most `ε^{-2τ}` times the tail sum, which is at most
`C₂^τ d^{q₂ τ}`. This gives `n(d, ε) ≤ (C₁ + C₂^τ) d^{max(q₁, q₂τ)} ε^{-2τ}` for `d ≥ 1` and
`ε ∈ (0, 1]`. Conversely, when `E_d` is an inner product space the minimal error is exactly
`aₙ(S_d)`, so a bound `n(d, ε) ≤ C d^q ε^{-p}` gives `a_j(S_d) ≤ (C' d^q / j)^{1/P}` for large `j`,
and a finite tail constant with `τ = P`.

Neither compactness of `S_d` nor completeness of the spaces is assumed; for the tractability
criteria the domains are real inner product spaces and the codomains seminormed spaces.

## Main definitions

* `TauCeti.linearComplexity E' G' S d ε`: the information complexity `n(d, ε)` of `S d` on the
  unit ball with all continuous linear functionals, for the absolute error `ε`.
* `TauCeti.tailConstant E' G' S C₁ q₁ q₂ τ`: the tail constant `C₂`.

## Main results

* `ContinuousLinearMap.add_one_mul_rpow_le_tsum_of_le_singularValue`: if `ε ≤ a_{m+k}(S)`, then
  `(k + 1) ε^r ≤ ∑_{j ≥ m} a_j(S)^r`.
* `ContinuousLinearMap.informationComplexity_closedBall_le_add_tsum_div`: for every `m`,
  `n(ε) ≤ m + ε^{-r} ∑_{j ≥ m} a_j(S)^r`.
* `ContinuousLinearMap.singularValue_le_of_informationComplexity_closedBall_le`: on an inner
  product space, `n(ε) ≤ n` gives `aₙ(S) ≤ ε`.
* `ContinuousLinearMap.singularValue_le_rpow_of_forall_informationComplexity_le`,
  `ContinuousLinearMap.tsum_singularValue_rpow_le_of_forall_informationComplexity_le`: on an
  inner product space, `n(ε) ≤ D ε^{-P}` gives `a_j(S) ≤ (D / j)^{1/P}` for `j > D`, and a tail
  `∑_{j + 1 ≥ N} a_j(S)^{2P} ≤ 2 D` for `N > D + 1`.
* `TauCeti.tailConstant_le_iff`, `TauCeti.tsum_le_tailConstant_rpow_mul`: the tail constant
  bounds each tail sum by `C₂^τ d^{q₂ τ}`.
* `TauCeti.linearComplexity_le_of_tailConstant`: the bound
  `n(d, ε) ≤ (C₁ + C₂^τ) d^{max(q₁, q₂τ)} ε^{-2τ}`.
* `TauCeti.exists_tailConstant_ne_top_of_forall_le`: a polynomial bound on `n(d, ε)` gives a
  finite tail constant.
* `TauCeti.isPolynomiallyTractable_iff_tailConstant`: polynomial tractability holds iff `C₂ < ∞`
  for some `C₁ > 0`, `q₁, q₂ ≥ 0` and `τ > 0`.
* `TauCeti.isStronglyPolynomiallyTractable_iff_tailConstant`: strong polynomial tractability
  holds iff `C₂ < ∞` for some `C₁ > 0`, `τ > 0` and `q₁ = q₂ = 0`.

## References

* E. Novak and H. Wozniakowski, *Tractability of Multivariate Problems, Volume I: Linear
  Information*, EMS Tracts in Mathematics 6, European Mathematical Society, 2008, Theorem 5.1,
  p. 157. The source assumes compact nonzero operators between Hilbert spaces.
-/

public section

noncomputable section

open Metric Set
open scoped ENNReal NNReal

namespace ContinuousLinearMap

variable {E G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- **Counting large approximation numbers.** If `ε ≤ a_{m+k}(S)`, then the `k + 1` approximation
numbers `a_m(S), …, a_{m+k}(S)` are at least `ε`, so `(k + 1) ε^r ≤ ∑_{j ≥ m} a_j(S)^r`. For
`r < 0` the sum is `⊤`. -/
theorem add_one_mul_rpow_le_tsum_of_le_singularValue (S : E →L[ℝ] G) (r : ℝ)
    (m k : ℕ) {ε : ℝ≥0∞} (h : ε ≤ S.singularValue (m + k)) :
    (k + 1 : ℝ≥0∞) * ε ^ r ≤ ∑' j, if m ≤ j then (S.singularValue j : ℝ≥0∞) ^ r else 0 := by
  have hshift : ∑' i, (fun j ↦ if m ≤ j then (S.singularValue j : ℝ≥0∞) ^ r else 0) (m + i) ≤
      ∑' j, if m ≤ j then (S.singularValue j : ℝ≥0∞) ^ r else 0 :=
    tsum_comp_le_tsum_of_injective (add_right_injective m)
      (fun j ↦ if m ≤ j then (S.singularValue j : ℝ≥0∞) ^ r else 0)
  rcases lt_or_ge r 0 with hr | hr
  · -- for `r < 0` every term is at least `‖S‖ ^ r ≠ 0`, so the sum is `⊤`
    refine le_top.trans ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ)
      (c := (‖S‖₊ : ℝ≥0∞) ^ r) ?_).symm.le.trans ((tsum_le_tsum fun i ↦ ?_).trans hshift))
    · simp [ENNReal.rpow_eq_zero_iff, hr.not_gt]
    · simp only [Nat.le_add_right m i, ↓reduceIte]
      obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ r = -t := ⟨-r, by linarith, by ring⟩
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow
        (ENNReal.coe_le_coe.2 (S.singularValue_le_nnnorm _)) ht.le)
  calc (k + 1 : ℝ≥0∞) * ε ^ r = ∑ _i ∈ Finset.range (k + 1), ε ^ r := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rfl
    _ ≤ ∑ i ∈ Finset.range (k + 1),
          (fun j ↦ if m ≤ j then (S.singularValue j : ℝ≥0∞) ^ r else 0) (m + i) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        simp only [Nat.le_add_right m i, ↓reduceIte]
        refine ENNReal.rpow_le_rpow (h.trans (ENNReal.coe_le_coe.2
          (S.antitone_singularValue ?_))) hr
        rw [Finset.mem_range] at hi
        omega
    _ ≤ ∑' i, (fun j ↦ if m ≤ j then (S.singularValue j : ℝ≥0∞) ^ r else 0) (m + i) :=
        sum_le_tsum _
    _ ≤ _ := hshift

/-- **Complexity from a tail of approximation numbers.** For a bounded linear map `S` between
seminormed spaces, on the unit ball with all continuous linear functionals, every `m`, every
real `r` and every tolerance `ε ≠ 0`, `n(ε) ≤ m + ε^{-r} ∑_{j ≥ m} a_j(S)^r`. -/
theorem informationComplexity_closedBall_le_add_tsum_div (S : E →L[ℝ] G) (r : ℝ)
    (m : ℕ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    (TauCeti.informationComplexity S (closedBall 0 1) univ ε : ℝ≥0∞) ≤
      m + (∑' j, if m ≤ j then (S.singularValue j : ℝ≥0∞) ^ r else 0) / ε ^ r := by
  set T := ∑' j, if m ≤ j then (S.singularValue j : ℝ≥0∞) ^ r else 0
  rcases eq_or_ne (T / ε ^ r) ⊤ with hT | hT
  · simp [hT]
  set k := ⌊(T / ε ^ r).toReal⌋₊
  have hk : (k : ℝ≥0∞) ≤ T / ε ^ r := by
    rw [← ENNReal.ofReal_toReal hT, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg)
  -- `a_{m+k}(S) < ε`, since otherwise `(k + 1) ε^r ≤ T`
  have hlt : (S.singularValue (m + k) : ℝ≥0∞) < ε := by
    by_contra! h
    have hεtop : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
    have h2 : (k + 1 : ℝ≥0∞) ≤ T / ε ^ r :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.rpow_pos (pos_iff_ne_zero.2 hε) hεtop).ne')
        (Or.inl (ENNReal.rpow_ne_top_of_nonneg' (pos_iff_ne_zero.2 hε) hεtop))).2
        (S.add_one_mul_rpow_le_tsum_of_le_singularValue r m k h)
    have h3 := (ENNReal.toReal_le_toReal (by simp) hT).2 h2
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_natCast, ENNReal.toReal_one] at h3
    linarith [Nat.lt_floor_add_one (T / ε ^ r).toReal]
  calc _ ≤ ((m + k : ℕ) : ℝ≥0∞) := by
        exact_mod_cast TauCeti.informationComplexity_le_of_minimalError_lt
          ((S.minimalError_closedBall_le_singularValue _).trans_lt hlt)
    _ ≤ _ := by
        push_cast
        gcongr

/-- **Approximation numbers from the complexity.** For a bounded linear map `S` from a real inner
product space to a seminormed space, on the unit ball with all continuous linear functionals,
`n(ε) ≤ n` gives `aₙ(S) ≤ ε`. -/
theorem singularValue_le_of_informationComplexity_closedBall_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (S : H →L[ℝ] G) {n : ℕ} {ε : ℝ≥0∞}
    (h : TauCeti.informationComplexity S (closedBall 0 1) univ ε ≤ n) :
    (S.singularValue n : ℝ≥0∞) ≤ ε :=
  (S.singularValue_le_minimalError_closedBall n univ).trans
    (TauCeti.minimalError_le_of_informationComplexity_le univ_nonempty h)

/-- **Approximation numbers from a power bound on the complexity.** For a bounded linear map `S`
from a real inner product space to a seminormed space, on the unit ball with all continuous
linear functionals, if `n(ε) ≤ D ε^{-P}` for every `ε ∈ (0, 1)`, with `D > 0`, then
`a_j(S) ≤ (D / j)^{1/P}` for every natural `j > D`; for `P ≤ 0` these `a_j(S)` vanish. -/
theorem singularValue_le_rpow_of_forall_informationComplexity_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (S : H →L[ℝ] G) {D P : ℝ} (hD : 0 < D)
    (h : ∀ ε ∈ Ioo (0 : ℝ) 1, (TauCeti.informationComplexity S (closedBall 0 1) univ
      (ENNReal.ofReal ε) : ℝ≥0∞) ≤ ENNReal.ofReal (D * ε ^ (-P))) {j : ℕ} (hj : D < j) :
    (S.singularValue j : ℝ) ≤ (D / j) ^ (1 / P) := by
  have hj0 : (0 : ℝ) < j := hD.trans hj
  have hDj : 0 < D / j := div_pos hD hj0
  -- `a_j(S) ≤ ε` whenever `D ε^{-P} ≤ j`
  have key (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hεj : D * ε ^ (-P) ≤ j) :
      (S.singularValue j : ℝ) ≤ ε := by
    have hb : (TauCeti.informationComplexity S (closedBall 0 1) univ (ENNReal.ofReal ε) :
        ℝ≥0∞) ≤ (j : ℕ∞) := by
      refine (h ε hε).trans ?_
      rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hεj
    have := S.singularValue_le_of_informationComplexity_closedBall_le (ENat.toENNReal_le.1 hb)
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff hε.1.le] at this
  rcases lt_or_ge 0 P with hP | hP
  · refine key _ ⟨Real.rpow_pos_of_pos hDj _, Real.rpow_lt_one hDj.le ((div_lt_one hj0).2 hj)
      (by positivity)⟩ (le_of_eq ?_)
    rw [← Real.rpow_mul hDj.le, one_div_mul_eq_div, neg_div, div_self hP.ne', Real.rpow_neg_one,
      inv_div]
    field_simp
  -- for `P ≤ 0` every `ε ∈ (0, 1)` qualifies, so `a_j(S) = 0`
  refine (le_of_forall_pos_lt_add fun δ hδ ↦ ?_).trans (Real.rpow_pos_of_pos hDj _).le
  have hε : min (δ / 2) 2⁻¹ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
  have := key _ hε ((mul_le_of_le_one_right hD.le
    (Real.rpow_le_one hε.1.le hε.2.le (neg_nonneg.2 hP))).trans hj.le)
  linarith [min_le_left (δ / 2) 2⁻¹]

/-- **The tail of the approximation numbers under a power bound on the complexity.** For a
bounded linear map `S` from a real inner product space to a seminormed space, on the unit ball
with all continuous linear functionals, if `n(ε) ≤ D ε^{-P}` for every `ε ∈ (0, 1)`, with
`P > 0`, then `∑_{j + 1 ≥ N} a_j(S)^{2P} ≤ 2 D` for every natural `N > D + 1`. For `D ≤ 0` all
`a_j(S)` vanish. -/
theorem tsum_singularValue_rpow_le_of_forall_informationComplexity_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (S : H →L[ℝ] G) {D P : ℝ} (hP : 0 < P)
    (h : ∀ ε ∈ Ioo (0 : ℝ) 1, (TauCeti.informationComplexity S (closedBall 0 1) univ
      (ENNReal.ofReal ε) : ℝ≥0∞) ≤ ENNReal.ofReal (D * ε ^ (-P))) {N : ℕ} (hN : D + 1 < N) :
    ∑' j : ℕ, (if N ≤ j + 1 then (S.singularValue j : ℝ≥0∞) ^ (2 * P) else 0) ≤
      ENNReal.ofReal (2 * D) := by
  rcases le_or_gt D 0 with hD | hD
  · -- `n(ε) = 0` for every `ε ∈ (0, 1)`, so every `a_j(S)` vanishes
    have hsv (j : ℕ) : (S.singularValue j : ℝ≥0∞) = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) zero_le
      have hε : min (δ : ℝ) 2⁻¹ ∈ Ioo (0 : ℝ) 1 :=
        ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
      have hb := (h _ hε).trans_eq (ENNReal.ofReal_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg hD (Real.rpow_nonneg hε.1.le _)))
      refine (S.singularValue_le_of_informationComplexity_closedBall_le (n := j)
        (ENat.toENNReal_le.1 (hb.trans zero_le))).trans ?_
      rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    simp [hsv, ENNReal.zero_rpow_of_pos (by positivity : 0 < 2 * P)]
  -- the tail starts beyond `D`, and its terms are at most `D² / j²`
  have hterm (j : ℕ) : (if N ≤ j + 1 then (S.singularValue j : ℝ≥0∞) ^ (2 * P) else 0) ≤
      ENNReal.ofReal (D ^ 2) * if ⌊D⌋₊ < j then ((j : ℝ≥0∞) ^ 2)⁻¹ else 0 := by
    split_ifs with h1 h2
    · have hj := (Nat.floor_lt hD.le).1 h2
      have hj0 : (0 : ℝ) < j := hD.trans hj
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _)
        (by positivity), ← ENNReal.ofReal_natCast j, ← ENNReal.ofReal_pow hj0.le,
        ← ENNReal.ofReal_inv_of_pos (pow_pos hj0 2), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (S.singularValue j : ℝ) ^ (2 * P) ≤ ((D / j) ^ (1 / P)) ^ (2 * P) :=
            Real.rpow_le_rpow (NNReal.coe_nonneg _)
              (S.singularValue_le_rpow_of_forall_informationComplexity_le hD h hj) (by positivity)
        _ = D ^ 2 * ((j : ℝ) ^ 2)⁻¹ := by
            rw [← Real.rpow_mul (by positivity), show 1 / P * (2 * P) = 2 by field_simp,
              Real.rpow_two, div_pow, div_eq_mul_inv]
    · have : (N : ℝ) ≤ j + 1 := by exact_mod_cast h1
      exact absurd ((Nat.floor_lt hD.le).2 (by linarith)) h2
    all_goals exact zero_le
  have hk := Nat.lt_floor_add_one D
  refine (tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (TauCeti.tsum_ite_lt_inv_sq_le_two_div _) _).trans ?_
  rw [← ENNReal.ofReal_natCast ⌊D⌋₊, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add
    (by positivity) zero_le_one, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos
    (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end ContinuousLinearMap

namespace TauCeti

section Families

variable (E' G' : ℕ → Type*) [∀ d, SeminormedAddCommGroup (E' d)] [∀ d, NormedSpace ℝ (E' d)]
  [∀ d, SeminormedAddCommGroup (G' d)] [∀ d, NormedSpace ℝ (G' d)]

/-- The absolute-error information complexity `n(d, ε)` of a family of operators `S_d` on the
unit balls, with all continuous linear functionals as information. -/
def linearComplexity (S : ∀ d, E' d →L[ℝ] G' d) (d : ℕ) (ε : ℝ) : ℕ∞ :=
  informationComplexity (S d) (closedBall 0 1) univ (ENNReal.ofReal ε)

/-- The tail constant `C₂ = sup_{d ≥ 1} (∑_{j ≥ ⌈C₁ d^{q₁}⌉} λ_{d,j}^τ)^{1/τ} d^{-q₂}` in `ℝ≥0∞`,
with the one-based eigenvalues `λ_{d,j} = a_{j-1}(S_d)²`: the sum runs over the zero-based
indices `j` with `⌈C₁ d^{q₁}⌉ ≤ j + 1`. -/
def tailConstant (S : ∀ d, E' d →L[ℝ] G' d) (C₁ q₁ q₂ τ : ℝ) : ℝ≥0∞ :=
  ⨆ (d : ℕ) (_ : 1 ≤ d),
    (∑' j : ℕ, if ⌈C₁ * (d : ℝ) ^ q₁⌉₊ ≤ j + 1 then
        ((S d).singularValue j : ℝ≥0∞) ^ (2 * τ) else 0) ^ (1 / τ) * (d : ℝ≥0∞) ^ (-q₂)

variable {E' G'}

theorem linearComplexity_def (S : ∀ d, E' d →L[ℝ] G' d) (d : ℕ) (ε : ℝ) :
    linearComplexity E' G' S d ε =
      informationComplexity (S d) (closedBall 0 1) univ (ENNReal.ofReal ε) := by
  rw [linearComplexity]

theorem tailConstant_def (S : ∀ d, E' d →L[ℝ] G' d) (C₁ q₁ q₂ τ : ℝ) :
    tailConstant E' G' S C₁ q₁ q₂ τ = ⨆ (d : ℕ) (_ : 1 ≤ d),
      (∑' j : ℕ, if ⌈C₁ * (d : ℝ) ^ q₁⌉₊ ≤ j + 1 then
        ((S d).singularValue j : ℝ≥0∞) ^ (2 * τ) else 0) ^ (1 / τ) * (d : ℝ≥0∞) ^ (-q₂) := by
  rw [tailConstant]

/-- The tail constant is at most `c` iff every dimension `d ≥ 1` contributes at most `c`. -/
theorem tailConstant_le_iff {S : ∀ d, E' d →L[ℝ] G' d} {C₁ q₁ q₂ τ : ℝ} {c : ℝ≥0∞} :
    tailConstant E' G' S C₁ q₁ q₂ τ ≤ c ↔ ∀ d : ℕ, 1 ≤ d →
      (∑' j : ℕ, if ⌈C₁ * (d : ℝ) ^ q₁⌉₊ ≤ j + 1 then
        ((S d).singularValue j : ℝ≥0∞) ^ (2 * τ) else 0) ^ (1 / τ) * (d : ℝ≥0∞) ^ (-q₂) ≤ c := by
  rw [tailConstant_def, iSup₂_le_iff]

/-- For `d ≥ 1` and `τ > 0`, the tail sum is at most `C₂^τ d^{q₂ τ}`. -/
theorem tsum_le_tailConstant_rpow_mul (S : ∀ d, E' d →L[ℝ] G' d) {C₁ q₁ q₂ τ : ℝ} (hτ : 0 < τ)
    {d : ℕ} (hd : 1 ≤ d) :
    (∑' j : ℕ, if ⌈C₁ * (d : ℝ) ^ q₁⌉₊ ≤ j + 1 then
        ((S d).singularValue j : ℝ≥0∞) ^ (2 * τ) else 0) ≤
      tailConstant E' G' S C₁ q₁ q₂ τ ^ τ * (d : ℝ≥0∞) ^ (q₂ * τ) := by
  set T := ∑' j : ℕ, if ⌈C₁ * (d : ℝ) ^ q₁⌉₊ ≤ j + 1 then
    ((S d).singularValue j : ℝ≥0∞) ^ (2 * τ) else 0
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hd)
  have h' : T ^ (1 / τ) ≤ tailConstant E' G' S C₁ q₁ q₂ τ * (d : ℝ≥0∞) ^ q₂ := calc
    T ^ (1 / τ) = T ^ (1 / τ) * (d : ℝ≥0∞) ^ (-q₂) * (d : ℝ≥0∞) ^ q₂ := by
      rw [mul_assoc, ← ENNReal.rpow_add _ _ hd0 (ENNReal.natCast_ne_top d), neg_add_cancel,
        ENNReal.rpow_zero, mul_one]
    _ ≤ _ := by
      gcongr
      exact tailConstant_le_iff.1 le_rfl d hd
  calc T = (T ^ (1 / τ)) ^ τ := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hτ.ne', ENNReal.rpow_one]
    _ ≤ (tailConstant E' G' S C₁ q₁ q₂ τ * (d : ℝ≥0∞) ^ q₂) ^ τ := ENNReal.rpow_le_rpow h' hτ.le
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hτ.le, ← ENNReal.rpow_mul]

/-- **The tractability bound** (Novak–Wozniakowski, Theorem 5.1). For `τ > 0`, `d ≥ 1` and
`ε ∈ (0, 1]`, `n(d, ε) ≤ (C₁ + C₂^τ) d^{max(q₁, q₂τ)} ε^{-2τ}`, where `C₁` enters as
`ENNReal.ofReal C₁` (so as `0` when `C₁ ≤ 0`). The bound is `⊤`, so trivial, when `C₂ = ⊤`. -/
theorem linearComplexity_le_of_tailConstant (S : ∀ d, E' d →L[ℝ] G' d) {C₁ q₁ q₂ τ : ℝ}
    (hτ : 0 < τ) (d : ℕ) (hd : 1 ≤ d) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    (linearComplexity E' G' S d ε : ℝ≥0∞) ≤
      (ENNReal.ofReal C₁ + tailConstant E' G' S C₁ q₁ q₂ τ ^ τ) *
        (d : ℝ≥0∞) ^ max q₁ (q₂ * τ) * ENNReal.ofReal (ε ^ (-2 * τ)) := by
  set N := ⌈C₁ * (d : ℝ) ^ q₁⌉₊
  have hε0 : ENNReal.ofReal ε ≠ 0 := by simpa using hε.1
  have h1 := (S d).informationComplexity_closedBall_le_add_tsum_div (2 * τ) (N - 1) hε0
  simp only [Nat.sub_le_iff_le_add] at h1
  have hT := tsum_le_tailConstant_rpow_mul S (C₁ := C₁) (q₁ := q₁) (q₂ := q₂) hτ hd
  -- the first `N - 1` indices number at most `C₁ d^{q₁}`
  have hm : ((N - 1 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal C₁ * (d : ℝ≥0∞) ^ q₁ := by
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    rw [← ENNReal.ofReal_natCast (d : ℕ), ENNReal.ofReal_rpow_of_pos hdpos,
      ← ENNReal.ofReal_mul' (Real.rpow_nonneg hdpos.le _)]
    have hNf : N - 1 ≤ ⌊C₁ * (d : ℝ) ^ q₁⌋₊ := by
      have := Nat.ceil_le_floor_add_one (C₁ * (d : ℝ) ^ q₁)
      omega
    refine (Nat.cast_le.2 hNf).trans ?_
    rcases le_total 0 (C₁ * (d : ℝ) ^ q₁) with hx | hx
    · rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.floor_le hx)
    · simp [Nat.floor_of_nonpos hx]
  have hdiv : ∀ x : ℝ≥0∞, x / ENNReal.ofReal ε ^ (2 * τ) = x * ENNReal.ofReal (ε ^ (-2 * τ)) := by
    intro x
    rw [div_eq_mul_inv, ENNReal.ofReal_rpow_of_pos hε.1, ← ENNReal.ofReal_inv_of_pos
      (Real.rpow_pos_of_pos hε.1 _), ← Real.rpow_neg hε.1.le, neg_mul]
  have hε1 : 1 ≤ ENNReal.ofReal (ε ^ (-2 * τ)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε.1 hε.2 (by linarith))
  have hd1 : (1 : ℝ≥0∞) ≤ d := by exact_mod_cast hd
  rw [linearComplexity_def]
  calc _ ≤ _ := h1
    _ ≤ ENNReal.ofReal C₁ * (d : ℝ≥0∞) ^ max q₁ (q₂ * τ) * ENNReal.ofReal (ε ^ (-2 * τ)) +
        tailConstant E' G' S C₁ q₁ q₂ τ ^ τ * (d : ℝ≥0∞) ^ max q₁ (q₂ * τ) *
          ENNReal.ofReal (ε ^ (-2 * τ)) := by
        rw [hdiv]
        gcongr ?_ + ?_
        · have hA : (d : ℝ≥0∞) ^ q₁ ≤ (d : ℝ≥0∞) ^ max q₁ (q₂ * τ) :=
            ENNReal.rpow_le_rpow_of_exponent_le hd1 (le_max_left _ _)
          calc _ ≤ ENNReal.ofReal C₁ * (d : ℝ≥0∞) ^ q₁ := hm
            _ ≤ ENNReal.ofReal C₁ * (d : ℝ≥0∞) ^ max q₁ (q₂ * τ) * 1 := by
                rw [mul_one]
                gcongr
            _ ≤ _ := by gcongr
        · have hB : (d : ℝ≥0∞) ^ (q₂ * τ) ≤ (d : ℝ≥0∞) ^ max q₁ (q₂ * τ) :=
            ENNReal.rpow_le_rpow_of_exponent_le hd1 (le_max_right _ _)
          gcongr ?_ * _
          exact hT.trans (by gcongr)
    _ = _ := by ring

end Families

section InnerProduct

variable {E' G' : ℕ → Type*} [∀ d, NormedAddCommGroup (E' d)] [∀ d, InnerProductSpace ℝ (E' d)]
  [∀ d, SeminormedAddCommGroup (G' d)] [∀ d, NormedSpace ℝ (G' d)]

/-- **A polynomial bound on the complexity gives a finite tail constant** (Novak–Wozniakowski,
Theorem 5.1). For a family of operators on real inner product spaces, if
`n(d, ε) ≤ C d^q ε^{-p}` for all `d ≥ 1` and `ε ∈ (0, 1)`, then the tail constant with
`q₁ = max q 0`, `q₂ = q₁ / τ` and some `C₁ > 0`, `τ > 0` is finite. -/
theorem exists_tailConstant_ne_top_of_forall_le (S : ∀ d, E' d →L[ℝ] G' d) {C p q : ℝ}
    (h : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1,
      (linearComplexity E' G' S d ε : ℝ≥0∞) ≤ ENNReal.ofReal (C * (d : ℝ) ^ q * ε ^ (-p))) :
    ∃ C₁ τ : ℝ, 0 < C₁ ∧ 0 < τ ∧ tailConstant E' G' S C₁ (max q 0) (max q 0 / τ) τ ≠ ⊤ := by
  set q' := max q 0
  set P := max p 0 + 1
  set C' := max C 0 + 1
  have hP : 0 < P := by positivity
  refine ⟨C' + 2, P, by positivity, hP, ne_top_of_le_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top :
      ENNReal.ofReal (2 * C') ^ (1 / P) ≠ ⊤) (tailConstant_le_iff.2 fun d hd ↦ ?_)⟩
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ q' := Real.one_le_rpow (by exact_mod_cast hd) (le_max_right _ _)
  have hD : 0 < C' * (d : ℝ) ^ q' := by positivity
  -- `n(d, ε) ≤ D ε^{-P}` with `D = C' d^{q'}`, and the tail starts beyond `D + 1`
  have htail := (S d).tsum_singularValue_rpow_le_of_forall_informationComplexity_le hP
    (fun ε hε ↦ by
      rw [← linearComplexity_def]
      refine (h d hd ε hε).trans (ENNReal.ofReal_le_ofReal (mul_le_mul (mul_le_mul
        ((le_max_left C 0).trans (le_add_of_nonneg_right zero_le_one))
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (le_max_left _ _))
        (by positivity) (by positivity)) (Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2.le
          (neg_le_neg ((le_max_left p 0).trans (le_add_of_nonneg_right zero_le_one))))
        (Real.rpow_nonneg hε.1.le _) hD.le)))
    (N := ⌈(C' + 2) * (d : ℝ) ^ q'⌉₊) (by nlinarith [Nat.le_ceil ((C' + 2) * (d : ℝ) ^ q')])
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hd)
  calc _ ≤ (ENNReal.ofReal (2 * C') * (d : ℝ≥0∞) ^ q') ^ (1 / P) * (d : ℝ≥0∞) ^ (-(q' / P)) := by
        gcongr
        refine htail.trans_eq ?_
        rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast d,
          ENNReal.ofReal_rpow_of_pos hdpos]
    _ = ENNReal.ofReal (2 * C') ^ (1 / P) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_assoc,
          ← ENNReal.rpow_add _ _ hd0 (ENNReal.natCast_ne_top d),
          show q' * (1 / P) + -(q' / P) = 0 by ring, ENNReal.rpow_zero, mul_one]

/-- **Polynomial tractability criterion** (Novak–Wozniakowski, Theorem 5.1). A family of operators
on real inner product spaces is polynomially tractable, for the absolute error on the unit balls
with all continuous linear functionals, iff its tail constant is finite for some `C₁ > 0`,
`q₁, q₂ ≥ 0` and `τ > 0`. -/
theorem isPolynomiallyTractable_iff_tailConstant (S : ∀ d, E' d →L[ℝ] G' d) :
    IsPolynomiallyTractable (linearComplexity E' G' S) ↔
      ∃ C₁ q₁ q₂ τ : ℝ, 0 < C₁ ∧ 0 ≤ q₁ ∧ 0 ≤ q₂ ∧ 0 < τ ∧
        tailConstant E' G' S C₁ q₁ q₂ τ ≠ ⊤ := by
  rw [isPolynomiallyTractable_iff]
  constructor
  · rintro ⟨C, p, q, -, -, hq, h⟩
    obtain ⟨C₁, τ, hC₁, hτ, hT⟩ := exists_tailConstant_ne_top_of_forall_le S h
    rw [max_eq_left hq] at hT
    exact ⟨C₁, q, q / τ, τ, hC₁, hq, div_nonneg hq hτ.le, hτ, hT⟩
  · rintro ⟨C₁, q₁, q₂, τ, -, hq₁, -, hτ, hT⟩
    refine ⟨(ENNReal.ofReal C₁ + tailConstant E' G' S C₁ q₁ q₂ τ ^ τ).toReal, 2 * τ,
      max q₁ (q₂ * τ), ENNReal.toReal_nonneg, by positivity, le_max_of_le_left hq₁,
      fun d hd ε hε ↦ (linearComplexity_le_of_tailConstant S (C₁ := C₁) (q₁ := q₁) (q₂ := q₂)
        hτ d hd (Ioo_subset_Ioc_self hε)).trans_eq ?_⟩
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.rpow_ne_top_of_nonneg hτ.le hT⟩), ← ENNReal.ofReal_rpow_of_pos hdpos,
      ENNReal.ofReal_natCast, neg_mul]

/-- **Strong polynomial tractability criterion** (Novak–Wozniakowski, Theorem 5.1). A family of
operators on real inner product spaces is strongly polynomially tractable, for the absolute error
on the unit balls with all continuous linear functionals, iff its tail constant with
`q₁ = q₂ = 0` is finite for some `C₁ > 0` and `τ > 0`. -/
theorem isStronglyPolynomiallyTractable_iff_tailConstant (S : ∀ d, E' d →L[ℝ] G' d) :
    IsStronglyPolynomiallyTractable (linearComplexity E' G' S) ↔
      ∃ C₁ τ : ℝ, 0 < C₁ ∧ 0 < τ ∧ tailConstant E' G' S C₁ 0 0 τ ≠ ⊤ := by
  rw [isStronglyPolynomiallyTractable_iff]
  constructor
  · rintro ⟨C, p, -, -, h⟩
    obtain ⟨C₁, τ, hC₁, hτ, hT⟩ := exists_tailConstant_ne_top_of_forall_le S (q := 0)
      (by simpa only [Real.rpow_zero, mul_one] using h)
    rw [max_self, zero_div] at hT
    exact ⟨C₁, τ, hC₁, hτ, hT⟩
  · rintro ⟨C₁, τ, -, hτ, hT⟩
    refine ⟨(ENNReal.ofReal C₁ + tailConstant E' G' S C₁ 0 0 τ ^ τ).toReal, 2 * τ,
      ENNReal.toReal_nonneg, by positivity, fun d hd ε hε ↦ ?_⟩
    have h := linearComplexity_le_of_tailConstant S (C₁ := C₁) (q₁ := 0) (q₂ := 0) hτ d hd
      (Ioo_subset_Ioc_self hε)
    rw [zero_mul, max_self, ENNReal.rpow_zero, mul_one] at h
    refine h.trans_eq ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2
      ⟨ENNReal.ofReal_ne_top, ENNReal.rpow_ne_top_of_nonneg hτ.le hT⟩), neg_mul]

end InnerProduct

end TauCeti
