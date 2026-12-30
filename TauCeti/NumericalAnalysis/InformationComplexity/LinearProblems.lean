/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.InformationComplexity.MinimalError
public import TauCeti.NumericalAnalysis.InformationComplexity.Tractability
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.Order.Floor.Extended
import TauCeti.Analysis.PSeries
import TauCeti.Analysis.PSeries.Antitone
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Tractability of linear problems via approximation numbers

Let `S_d : E_d → G_d` be a family of bounded linear operators, indexed by the dimension `d`, and
let `n(d, ε)` be the absolute-error information complexity of `S_d` on the unit ball of `E_d`
with all continuous linear functionals as information (`TauCeti.linearComplexity`). Write
`λ_{d,j} := a_{j-1}(S_d)²` for the one-based squared approximation numbers, where
`a_j(S_d)` is given by `ContinuousLinearMap.singularValue`. For compact operators between
Hilbert spaces these are the eigenvalues of `S_d* S_d` in decreasing order, counted with
multiplicity and padded with zeros. The *tail constant* is
`C₂ = sup_{d ≥ 1} (∑_{j ≥ ⌈C₁ d^{q₁}⌉} λ_{d,j}^τ)^{1/τ} d^{-q₂}` in `ℝ≥0∞`
(`TauCeti.tailConstant`).

The minimal error with `n` functionals is at most `aₙ(S_d)` for every bounded `S_d`, so
`n(d, ε)` is at most the number of indices `j` with `a_j(S_d) ≥ ε`. For `C₁ > 0` and `τ > 0`,
at most `C₁ d^{q₁}` such indices satisfy `j < ⌈C₁ d^{q₁}⌉ - 1`. The number of remaining indices
is at most `ε^{-2τ}` times the tail sum, which is bounded by `C₂^τ d^{q₂ τ}`. This gives
`n(d, ε) ≤ (C₁ + C₂^τ) d^{max(q₁, q₂τ)} ε^{-2τ}` for `d ≥ 1` and `ε ∈ (0, 1]`.
Conversely, when `E_d` is an inner product space the minimal error is exactly `aₙ(S_d)`.
Given a bound `n(d, ε) ≤ C d^q ε^{-p}` for `d ≥ 1` and `ε ∈ (0, 1)`, take `P = max p 0 + 1`,
`C' = max C 0 + 1` and `q' = max q 0`. Then `a_j(S_d) ≤ (C' d^{q'} / j)^{1/P}` for
`j > C' d^{q'}`, giving a finite tail constant with `τ = P`.

Neither compactness of `S_d` nor completeness of the spaces is assumed; for the tractability
criteria the domains are real inner product spaces and the codomains seminormed spaces.

## Main definitions

* `TauCeti.linearComplexity E' G' S d ε`: the information complexity `n(d, ε)` of `S d` on the
  unit ball with all continuous linear functionals, for the absolute error `ε`.
* `TauCeti.tailConstant E' G' S C₁ q₁ q₂ τ`: the tail constant `C₂`.

## Main results

* `ContinuousLinearMap.informationComplexity_closedBall_le_add_tsum_div`: for `ε ≠ 0` and every `m`,
  `n(ε) ≤ m + ε^{-r} ∑_{j ≥ m} a_j(S)^r`.
* `ContinuousLinearMap.informationComplexity_closedBall_mul_rpow_le`: for `r ≥ 0`, every `m` and
  every `ε`, `n(ε) ε^r ≤ m ε^r + ∑_{j ≥ m} a_j(S)^r`.
* `ContinuousLinearMap.singularValue_le_rpow_of_forall_informationComplexity_le`,
  `ContinuousLinearMap.tsum_singularValue_rpow_le_of_forall_informationComplexity_le`: on an
  inner product space, assume `n(ε) ≤ D ε^{-P}` for all `ε ∈ (0, 1)`. If `D ≥ 0`, then
  `a_j(S) ≤ (D / j)^{1/P}` for `j > D`. If `P > 0`, then
  `∑_{j + 1 ≥ N} a_j(S)^{2P} ≤ 2 D` for `N > D + 1`.
* `TauCeti.tailConstant_le_iff`, `TauCeti.le_tailConstant`: the tail constant is the least upper
  bound of the contributions of the dimensions `d ≥ 1`.
* `TauCeti.tsum_le_tailConstant_rpow_mul`: the tail constant bounds each tail sum by
  `C₂^τ d^{q₂ τ}`.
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
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ENat.floor_eq_top.not.mpr hT)
  have hk₁ : (k : ℝ≥0∞) ≤ T / ε ^ r := by simpa using ENat.le_floor.mp hk.le
  -- `a_{m+k}(S) < ε`, since otherwise `(k + 1) ε^r ≤ T`
  have hlt : (S.singularValue (m + k) : ℝ≥0∞) < ε := by
    by_contra! h
    have hεtop : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
    have h2 : (k + 1 : ℝ≥0∞) ≤ T / ε ^ r :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.rpow_pos (pos_iff_ne_zero.2 hε) hεtop).ne')
        (Or.inl (ENNReal.rpow_ne_top_of_nonneg' (pos_iff_ne_zero.2 hε) hεtop))).2
        (S.antitone_singularValue.add_one_mul_rpow_le_tsum r m k h)
    exact h2.not_gt (by simpa using (ENat.floor_le (ENat.natCast_ne_top k)).mp hk.ge)
  calc _ ≤ ((m + k : ℕ) : ℝ≥0∞) := by
        exact_mod_cast S.informationComplexity_closedBall_le_of_singularValue_lt hlt
    _ ≤ _ := by
        push_cast
        gcongr

/-- **Chebyshev bound for the information complexity.** For `r ≥ 0`, every `m` and every tolerance
`ε`, the information complexity of `S` on the unit ball satisfies
`n(ε) ε^r ≤ m ε^r + ∑_{j ≥ m} a_j(S)^r`. This is
`ContinuousLinearMap.informationComplexity_closedBall_le_add_tsum_div` multiplied by `ε^r`, and it
also holds for `ε = 0`. -/
theorem informationComplexity_closedBall_mul_rpow_le (S : E →L[ℝ] G) (m : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (ε : ℝ≥0∞) :
    (TauCeti.informationComplexity S (closedBall 0 1) univ ε : ℝ≥0∞) * ε ^ r ≤
      m * ε ^ r + ∑' j, if m ≤ j then (S.singularValue j : ℝ≥0∞) ^ r else 0 := by
  rcases eq_or_ne ε 0 with rfl | hε
  · rcases hr.eq_or_lt with rfl | hr
    · -- the tail sum has infinitely many terms equal to `1`
      have hT : ∑' j : ℕ, (if m ≤ j then (1 : ℝ≥0∞) else 0) = ⊤ := by
        refine top_le_iff.1 ?_
        rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero]
        simpa using tsum_comp_le_tsum_of_injective (add_left_injective m)
          fun j ↦ if m ≤ j then (1 : ℝ≥0∞) else 0
      simp [hT]
    · simp [ENNReal.zero_rpow_of_pos hr]
  · calc _ ≤ _ := mul_le_mul_left (S.informationComplexity_closedBall_le_add_tsum_div r m hε) _
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add_right (ENNReal.mul_le_of_le_div le_rfl) _

/-- **Approximation numbers from a power bound on the complexity.** For a bounded linear map `S`
from a real inner product space to a seminormed space, on the unit ball with any class of
continuous linear functionals, if `n(ε) ≤ D ε^{-P}` for every `ε ∈ (0, 1)`, with `D ≥ 0`, then
`a_j(S) ≤ (D / j)^{1/P}` for every natural `j > D`. -/
theorem singularValue_le_rpow_of_forall_informationComplexity_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (S : H →L[ℝ] G)
    {Λ : Set (StrongDual ℝ H)} {D P : ℝ} (hD : 0 ≤ D)
    (h : ∀ ε ∈ Ioo (0 : ℝ) 1, (TauCeti.informationComplexity S (closedBall 0 1) Λ
      (ENNReal.ofReal ε) : ℝ≥0∞) ≤ ENNReal.ofReal (D * ε ^ (-P))) {j : ℕ} (hj : D < j) :
    (S.singularValue j : ℝ) ≤ (D / j) ^ (1 / P) := by
  -- `n(ε) ≤ j` whenever `D ε^{-P} ≤ j`
  have hb (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hεj : D * ε ^ (-P) ≤ j) :
      TauCeti.informationComplexity S (closedBall 0 1) Λ (ENNReal.ofReal ε) ≤ j := by
    refine ENat.toENNReal_le.1 ((h ε hε).trans ?_)
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hεj
  rcases hD.eq_or_lt with hD | hD
  · subst D
    rw [S.singularValue_eq_zero_of_forall_informationComplexity_le fun ε hε ↦
      hb ε hε (by simp), NNReal.coe_zero]
    exact Real.rpow_nonneg (by simp) _
  have hj0 : (0 : ℝ) < j := hD.trans hj
  have hDj : 0 < D / j := div_pos hD hj0
  rcases lt_or_ge 0 P with hP | hP
  · have hε : (D / j) ^ (1 / P) ∈ Ioo (0 : ℝ) 1 := ⟨Real.rpow_pos_of_pos hDj _,
      Real.rpow_lt_one hDj.le ((div_lt_one hj0).2 hj) (by positivity)⟩
    refine (ENNReal.ofReal_le_ofReal_iff hε.1.le).1 ?_
    rw [ENNReal.ofReal_coe_nnreal]
    refine S.singularValue_le_of_informationComplexity_closedBall_le (hb _ hε (le_of_eq ?_))
    rw [← Real.rpow_mul hDj.le, one_div_mul_eq_div, neg_div, div_self hP.ne', Real.rpow_neg_one,
      inv_div]
    field_simp
  -- for `P ≤ 0` every `ε ∈ (0, 1)` has `n(ε) ≤ D ≤ j`, so `a_j(S) = 0`
  rw [S.singularValue_eq_zero_of_forall_informationComplexity_le fun ε hε ↦ hb ε hε
    ((mul_le_of_le_one_right hD.le (Real.rpow_le_one hε.1.le hε.2.le (neg_nonneg.2 hP))).trans
      hj.le), NNReal.coe_zero]
  exact (Real.rpow_pos_of_pos hDj _).le

/-- **The tail of the approximation numbers under a power bound on the complexity.** For a
bounded linear map `S` from a real inner product space to a seminormed space, on the unit ball
with any class of linear functionals, if `n(ε) ≤ D ε^{-P}` for every `ε ∈ (0, 1)`, with
`P > 0`, then `∑_{j + 1 ≥ N} a_j(S)^{2P} ≤ 2 D` for every natural `N > D + 1`. -/
theorem tsum_singularValue_rpow_le_of_forall_informationComplexity_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (S : H →L[ℝ] G)
    {Λ : Set (StrongDual ℝ H)} {D P : ℝ} (hP : 0 < P)
    (h : ∀ ε ∈ Ioo (0 : ℝ) 1, (TauCeti.informationComplexity S (closedBall 0 1) Λ
      (ENNReal.ofReal ε) : ℝ≥0∞) ≤ ENNReal.ofReal (D * ε ^ (-P))) {N : ℕ} (hN : D + 1 < N) :
    ∑' j : ℕ, (if N ≤ j + 1 then (S.singularValue j : ℝ≥0∞) ^ (2 * P) else 0) ≤
      ENNReal.ofReal (2 * D) := by
  rcases le_or_gt D 0 with hD | hD
  · -- `n(ε) = 0` for every `ε ∈ (0, 1)`, so every `a_j(S)` vanishes
    have hsv (j : ℕ) : (S.singularValue j : ℝ≥0∞) = 0 := by
      rw [S.singularValue_eq_zero_of_forall_informationComplexity_le (j := j) fun ε hε ↦
        ENat.toENNReal_le.1 (((h ε hε).trans_eq (ENNReal.ofReal_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg hD (Real.rpow_nonneg hε.1.le _)))).trans zero_le),
        ENNReal.coe_zero]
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
              (S.singularValue_le_rpow_of_forall_informationComplexity_le hD.le h hj)
              (by positivity)
        _ = D ^ 2 * ((j : ℝ) ^ 2)⁻¹ := by
            rw [← Real.rpow_mul (by positivity), show 1 / P * (2 * P) = 2 by field_simp,
              Real.rpow_two, div_pow, div_eq_mul_inv]
    · have : (N : ℝ) ≤ j + 1 := by exact_mod_cast h1
      exact absurd ((Nat.floor_lt hD.le).2 (by linarith)) h2
    all_goals exact zero_le
  have hk := Nat.lt_floor_add_one D
  refine (tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (⌊D⌋₊.tsum_ite_lt_inv_sq_le_two_div) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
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
with one-based squared approximation numbers `λ_{d,j} := a_{j-1}(S_d)²`. For compact maps between
Hilbert spaces these are the ordered eigenvalues of `S_d* S_d`, padded with zeros. The sum uses
zero-based indices `j` with `⌈C₁ d^{q₁}⌉ ≤ j + 1`. -/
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

/-- Every dimension `d ≥ 1` contributes at most the tail constant. -/
theorem le_tailConstant {S : ∀ d, E' d →L[ℝ] G' d} {C₁ q₁ q₂ τ : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    (∑' j : ℕ, if ⌈C₁ * (d : ℝ) ^ q₁⌉₊ ≤ j + 1 then
        ((S d).singularValue j : ℝ≥0∞) ^ (2 * τ) else 0) ^ (1 / τ) * (d : ℝ≥0∞) ^ (-q₂) ≤
      tailConstant E' G' S C₁ q₁ q₂ τ :=
  tailConstant_le_iff.1 le_rfl d hd

/-- For `d ≥ 1` and `τ > 0`, the tail sum is at most `C₂^τ d^{q₂ τ}`. -/
theorem tsum_le_tailConstant_rpow_mul (S : ∀ d, E' d →L[ℝ] G' d) {C₁ q₁ q₂ τ : ℝ} (hτ : 0 < τ)
    {d : ℕ} (hd : 1 ≤ d) :
    (∑' j : ℕ, if ⌈C₁ * (d : ℝ) ^ q₁⌉₊ ≤ j + 1 then
        ((S d).singularValue j : ℝ≥0∞) ^ (2 * τ) else 0) ≤
      tailConstant E' G' S C₁ q₁ q₂ τ ^ τ * (d : ℝ≥0∞) ^ (q₂ * τ) := by
  exact (ENNReal.rpow_one_div_mul_rpow_neg_le_iff hτ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd))
    (ENNReal.natCast_ne_top d)).1 (le_tailConstant hd)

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
    by_cases hN : N = 0
    · simp [hN]
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal ((Nat.ceil_eq_iff hN).1 rfl).1.le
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

-- Put the finite tail bound in the real-valued form used by both tractability criteria.
private theorem exists_linearComplexity_bound_of_tailConstant_ne_top
    (S : ∀ d, E' d →L[ℝ] G' d) {C₁ q₁ q₂ τ : ℝ} (hτ : 0 < τ)
    (hT : tailConstant E' G' S C₁ q₁ q₂ τ ≠ ⊤) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1,
      (linearComplexity E' G' S d ε : ℝ≥0∞) ≤
        ENNReal.ofReal (K * (d : ℝ) ^ max q₁ (q₂ * τ) * ε ^ (-(2 * τ))) := by
  refine ⟨(ENNReal.ofReal C₁ + tailConstant E' G' S C₁ q₁ q₂ τ ^ τ).toReal,
    ENNReal.toReal_nonneg, fun d hd ε hε ↦ (linearComplexity_le_of_tailConstant S
      (C₁ := C₁) (q₁ := q₁) (q₂ := q₂) hτ d hd (Ioo_subset_Ioc_self hε)).trans_eq ?_⟩
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      ENNReal.rpow_ne_top_of_nonneg hτ.le hT⟩), ← ENNReal.ofReal_rpow_of_pos hdpos,
    ENNReal.ofReal_natCast, neg_mul]

/-- A finite tail constant with positive power implies polynomial tractability for
operators between seminormed spaces (Novak–Wozniakowski, Theorem 5.1). -/
theorem isPolynomiallyTractable_of_tailConstant_ne_top (S : ∀ d, E' d →L[ℝ] G' d)
    {C₁ q₁ q₂ τ : ℝ} (hτ : 0 < τ) (hT : tailConstant E' G' S C₁ q₁ q₂ τ ≠ ⊤) :
    IsPolynomiallyTractable (linearComplexity E' G' S) := by
  obtain ⟨K, hK, h⟩ := exists_linearComplexity_bound_of_tailConstant_ne_top S hτ hT
  refine isPolynomiallyTractable_iff.2 ⟨K, 2 * τ, max (max q₁ (q₂ * τ)) 0, hK,
    by positivity, le_max_right _ _, fun d hd ε hε ↦ (h d hd ε hε).trans ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hε0 := hε.1
  gcongr ENNReal.ofReal (K * ?_ * _)
  exact Real.rpow_le_rpow_of_exponent_le hd1 (le_max_left _ _)

/-- A finite tail constant with zero dimension exponents and positive power implies strong
polynomial tractability between seminormed spaces (Novak–Wozniakowski, Theorem 5.1). -/
theorem isStronglyPolynomiallyTractable_of_tailConstant_ne_top (S : ∀ d, E' d →L[ℝ] G' d)
    {C₁ τ : ℝ} (hτ : 0 < τ) (hT : tailConstant E' G' S C₁ 0 0 τ ≠ ⊤) :
    IsStronglyPolynomiallyTractable (linearComplexity E' G' S) := by
  obtain ⟨K, hK, h⟩ := exists_linearComplexity_bound_of_tailConstant_ne_top S hτ hT
  exact isStronglyPolynomiallyTractable_iff.2 ⟨K, 2 * τ, hK, by positivity,
    by simpa only [zero_mul, max_self, Real.rpow_zero, mul_one] using h⟩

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
  -- `n(d, ε) ≤ D ε^{-P}` with `D = C' d^{q'}`, comparing the factors `C ≤ C'`, `d^q ≤ d^{q'}`
  -- and `ε^{-p} ≤ ε^{-P}`
  have hC : C ≤ C' := (le_max_left C 0).trans (le_add_of_nonneg_right zero_le_one)
  have hq : (d : ℝ) ^ q ≤ (d : ℝ) ^ q' :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (le_max_left _ _)
  have hbound (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
      (TauCeti.informationComplexity (S d) (closedBall 0 1) univ (ENNReal.ofReal ε) : ℝ≥0∞) ≤
        ENNReal.ofReal (C' * (d : ℝ) ^ q' * ε ^ (-P)) := by
    rw [← linearComplexity_def]
    refine (h d hd ε hε).trans (ENNReal.ofReal_le_ofReal ?_)
    have hp : ε ^ (-p) ≤ ε ^ (-P) := Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2.le
      (neg_le_neg ((le_max_left p 0).trans (le_add_of_nonneg_right zero_le_one)))
    have hε0 : 0 < ε := hε.1
    gcongr ?_ * ?_ * ?_
  -- the tail starts beyond `D + 1`
  have htail := (S d).tsum_singularValue_rpow_le_of_forall_informationComplexity_le hP hbound
    (N := ⌈(C' + 2) * (d : ℝ) ^ q'⌉₊) (by nlinarith [Nat.le_ceil ((C' + 2) * (d : ℝ) ^ q')])
  refine (ENNReal.rpow_one_div_mul_rpow_neg_le_iff hP (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd))
    (ENNReal.natCast_ne_top d)).2 (htail.trans_eq ?_)
  rw [one_div, ENNReal.rpow_inv_rpow hP.ne', div_mul_cancel₀ _ hP.ne', ← mul_assoc,
    ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast d,
    ENNReal.ofReal_rpow_of_pos hdpos]

/-- **Polynomial tractability criterion** (Novak–Wozniakowski, Theorem 5.1). A family of operators
on real inner product spaces is polynomially tractable, for the absolute error on the unit balls
with all continuous linear functionals, iff its tail constant is finite for some `C₁ > 0`,
`q₁, q₂ ≥ 0` and `τ > 0`. -/
theorem isPolynomiallyTractable_iff_tailConstant (S : ∀ d, E' d →L[ℝ] G' d) :
    IsPolynomiallyTractable (linearComplexity E' G' S) ↔
      ∃ C₁ q₁ q₂ τ : ℝ, 0 < C₁ ∧ 0 ≤ q₁ ∧ 0 ≤ q₂ ∧ 0 < τ ∧
        tailConstant E' G' S C₁ q₁ q₂ τ ≠ ⊤ := by
  constructor
  · rw [isPolynomiallyTractable_iff]
    rintro ⟨C, p, q, -, -, hq, h⟩
    obtain ⟨C₁, τ, hC₁, hτ, hT⟩ := exists_tailConstant_ne_top_of_forall_le S h
    rw [max_eq_left hq] at hT
    exact ⟨C₁, q, q / τ, τ, hC₁, hq, div_nonneg hq hτ.le, hτ, hT⟩
  · rintro ⟨C₁, q₁, q₂, τ, -, -, -, hτ, hT⟩
    exact isPolynomiallyTractable_of_tailConstant_ne_top S hτ hT

/-- **Strong polynomial tractability criterion** (Novak–Wozniakowski, Theorem 5.1). A family of
operators on real inner product spaces is strongly polynomially tractable, for the absolute error
on the unit balls with all continuous linear functionals, iff its tail constant with
`q₁ = q₂ = 0` is finite for some `C₁ > 0` and `τ > 0`. -/
theorem isStronglyPolynomiallyTractable_iff_tailConstant (S : ∀ d, E' d →L[ℝ] G' d) :
    IsStronglyPolynomiallyTractable (linearComplexity E' G' S) ↔
      ∃ C₁ τ : ℝ, 0 < C₁ ∧ 0 < τ ∧ tailConstant E' G' S C₁ 0 0 τ ≠ ⊤ := by
  constructor
  · rw [isStronglyPolynomiallyTractable_iff]
    rintro ⟨C, p, -, -, h⟩
    obtain ⟨C₁, τ, hC₁, hτ, hT⟩ := exists_tailConstant_ne_top_of_forall_le S (q := 0)
      (by simpa only [Real.rpow_zero, mul_one] using h)
    rw [max_self, zero_div] at hT
    exact ⟨C₁, τ, hC₁, hτ, hT⟩
  · rintro ⟨C₁, τ, -, hτ, hT⟩
    exact isStronglyPolynomiallyTractable_of_tailConstant_ne_top S hτ hT

end InnerProduct

end TauCeti
