/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Algebra.Order.AsymptoticSpectrum.Spectrum
public import TauCeti.LinearAlgebra.CoordTensor.BlockFamily
public import TauCeti.LinearAlgebra.CoordTensor.Price.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.LinearAlgebra.CoordTensor.StrassenPreorder

/-!
# Prices are logarithms of spectral points

Let `H` be a price on a finite set `ι` of parties over a semifield `K` (`TauCeti.IsPrice`), and let
`δ = H(Δ(2))` be its value at the label `Δ(2)`, the diagonal tensor with one index of dimension `2`
at every party and both diagonal entries `1`. This file proves the normalisation lemma for prices:

* *Labels.* With at least one party, `H(Δ(q)) = δ · log₂ q` for every `q ≥ 1`
  (`TauCeti.IsPrice.apply_diagonal_one`). The label `Δ(q)` is the unit tensor `⟨q⟩`
  (`TauCeti.CoordTensor.diagonal_one_eq_unaryCast`), so `q ↦ H ⟨q⟩` is monotone and turns
  products into sums; comparing `qᵏ` with the powers of `2` around it pins it down.
* *Scale zero.* If `δ = 0`, `H` vanishes on nonzero tensors
  (`TauCeti.IsPrice.apply_eq_zero_of_apply_diagonal_eq_zero`): a nonzero tensor `T` of tensor rank
  `r` is a restriction of `⟨r⟩`, so `0 ≤ H T ≤ δ · log₂ r = 0`.
* *Positive scale.* If `δ > 0` and there are at least two parties, `F T = 2 ^ (H T / δ)` on nonzero
  tensors and `F T = 0` at zero tensors is a point of the asymptotic spectrum of restriction, so
  `H = δ · log₂ F` on nonzero tensors (`TauCeti.IsPrice.exists_mem_asymptoticSpectrum`). `F` is
  monotone and multiplicative, and `F ⟨n⟩ = n` by the value of labels. The sum constant `c` of `H`,
  which also bounds direct sums (`TauCeti.IsPrice.apply_add_le`), gives
  `F (T + U) ≤ 2 ^ (c / δ) · max (F T) (F U)`, and additivity up to a constant factor suffices for
  a spectral point of a Strassen preorder
  (`TauCeti.IsStrassenPreorder.mem_asymptoticSpectrum_of_map_add_le_mul_max`).

The converse, that `c · log₂ F` is a price for every spectral point `F` and `c ≥ 0`, is not proved
here: its sum constant needs ordinary sums as restrictions of direct sums.

## Main results

* `TauCeti.IsPrice.apply_diagonal_one`: the value of a price at the label `Δ(q)`.
* `TauCeti.IsPrice.apply_eq_zero_of_apply_diagonal_eq_zero`: a price vanishing at `Δ(2)` vanishes
  on nonzero tensors.
* `TauCeti.IsPrice.exists_mem_asymptoticSpectrum`: a price with positive value `δ` at `Δ(2)` is
  `δ · log₂` of a spectral point on nonzero tensors.

## References

* OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, preprint dated November 24,
  2026, in the repository [openai/math](https://github.com/openai/math); not peer reviewed. Prices
  as logarithms of spectral points are in Section 2.1, p. 7, and the normalisation by binomial
  blocks in Section 2.2, p. 8.
* V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384 (1988), 102–152.
-/

public section

namespace TauCeti

open CoordTensor

variable {K ι : Type*} [Semifield K] [Fintype ι] [DecidableEq ι] {H : CoordTensor K ι → ℝ}

namespace IsPrice

section Label

variable [Nonempty ι] (hH : IsPrice H)
include hH

/-- `n ↦ H ⟨n⟩` turns products of nonzero natural numbers into sums. -/
private theorem apply_unaryCast_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    H (Nat.unaryCast (m * n)) = H (Nat.unaryCast m) + H (Nat.unaryCast n) := by
  have h := antisymmRel_restrictLE_unaryCast_mul (F := K) (ι := ι) m n
  rw [← hH.map_mul (coeff_unaryCast_ne_zero hm) (coeff_unaryCast_ne_zero hn)]
  exact hH.apply_eq_of_antisymmRel h
    (h.1.coeff_ne_zero (coeff_unaryCast_ne_zero (mul_ne_zero hm hn)))

/-- `n ↦ H ⟨n⟩` turns powers of a nonzero natural number into multiples. -/
private theorem apply_unaryCast_pow {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    H (Nat.unaryCast (n ^ k)) = k * H (Nat.unaryCast n) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, hH.apply_eq_of_antisymmRel
      antisymmRel_restrictLE_unaryCast_one coeff_one_ne_zero, hH.apply_one]
  | succ k ih =>
    rw [pow_succ, hH.apply_unaryCast_mul (pow_ne_zero k hn) hn, ih]
    push_cast
    ring

/-- For every `k`, `k` times the distance between `H ⟨n⟩` and `δ · log₂ n`, with `δ = H ⟨2⟩`, is at
most `δ`: with `L = ⌊log₂ nᵏ⌋`, `⟨2 ^ L⟩ ≤ ⟨nᵏ⟩ ≤ ⟨2 ^ (L + 1)⟩` gives
`L · δ ≤ k · H ⟨n⟩ ≤ (L + 1) · δ`, and `L ≤ k · log₂ n < L + 1`. -/
private theorem mul_abs_apply_unaryCast_sub_le {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    k * |H (Nat.unaryCast n) - H (Nat.unaryCast 2) * Real.logb 2 n| ≤ H (Nat.unaryCast 2) := by
  have hδ : 0 ≤ H (Nat.unaryCast 2) := hH.nonneg (coeff_unaryCast_ne_zero two_ne_zero)
  have hnk : n ^ k ≠ 0 := pow_ne_zero k hn
  have h₁ : 2 ^ Nat.log 2 (n ^ k) ≤ n ^ k := Nat.pow_log_le_self 2 hnk
  have h₂ : n ^ k ≤ 2 ^ (Nat.log 2 (n ^ k) + 1) := (Nat.lt_pow_succ_log_self one_lt_two _).le
  have hA := hH.mono (coeff_unaryCast_ne_zero (pow_ne_zero _ two_ne_zero))
    (coeff_unaryCast_ne_zero hnk) (unaryCast_restrictLE_unaryCast (F := K) (ι := ι) h₁)
  have hB := hH.mono (coeff_unaryCast_ne_zero hnk)
    (coeff_unaryCast_ne_zero (pow_ne_zero _ two_ne_zero))
    (unaryCast_restrictLE_unaryCast (F := K) (ι := ι) h₂)
  rw [hH.apply_unaryCast_pow two_ne_zero, hH.apply_unaryCast_pow hn] at hA hB
  push_cast at hB
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hC := Real.logb_le_logb_of_le one_lt_two (by positivity)
    (by exact_mod_cast h₁ : ((2 : ℕ) : ℝ) ^ Nat.log 2 (n ^ k) ≤ (n : ℝ) ^ k)
  have hD := Real.logb_le_logb_of_le one_lt_two (pow_pos hn' k)
    (by exact_mod_cast h₂ : (n : ℝ) ^ k ≤ ((2 : ℕ) : ℝ) ^ (Nat.log 2 (n ^ k) + 1))
  simp only [Real.logb_pow, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, mul_one] at hC hD
  push_cast at hD
  have hC' := mul_le_mul_of_nonneg_left hC hδ
  have hD' := mul_le_mul_of_nonneg_left hD hδ
  rw [← abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k), ← abs_mul, abs_le]
  constructor <;> nlinarith

/-- With at least one party, a price gives the unit tensor `⟨n⟩`, `n ≠ 0`, the value `δ · log₂ n`,
where `δ = H ⟨2⟩`. -/
private theorem apply_unaryCast {n : ℕ} (hn : n ≠ 0) :
    H (Nat.unaryCast n) = H (Nat.unaryCast 2) * Real.logb 2 n := by
  refine sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (le_of_not_gt fun hpos => ?_) (abs_nonneg _)))
  obtain ⟨k, hk⟩ := exists_nat_gt (H (Nat.unaryCast 2) /
    |H (Nat.unaryCast n) - H (Nat.unaryCast 2) * Real.logb 2 n|)
  rw [div_lt_iff₀ hpos] at hk
  linarith [hH.mul_abs_apply_unaryCast_sub_le hn k]

/-- **The value of a label.** With at least one party, a price gives the label `Δ(q)`, the diagonal
tensor with one index of dimension `q ≠ 0` at every party and all diagonal entries `1`, the value
`δ · log₂ q`, where `δ` is its value at `Δ(2)`. -/
theorem apply_diagonal_one {q : ℕ} (hq : q ≠ 0) :
    H (diagonal (fun _ => q) (1 : Fin q → K)) =
      H (diagonal (fun _ => 2) (1 : Fin 2 → K)) * Real.logb 2 q := by
  rw [diagonal_one_eq_unaryCast, diagonal_one_eq_unaryCast, hH.apply_unaryCast hq]

/-- **A price of scale zero vanishes.** With at least one party, a price whose value at the label
`Δ(2)` is `0` vanishes on nonzero tensors: a nonzero tensor of tensor rank `r` is a restriction of
the unit tensor `⟨r⟩ = Δ(r)`, of value `0 · log₂ r`. -/
theorem apply_eq_zero_of_apply_diagonal_eq_zero (h : H (diagonal (fun _ => 2) (1 : Fin 2 → K)) = 0)
    {T : CoordTensor K ι} (hT : T.coeff ≠ 0) : H T = 0 := by
  rw [diagonal_one_eq_unaryCast] at h
  have hle : T.restrictLE (Nat.unaryCast T.tensorRank) :=
    restrictLE_unaryCast_iff.2 (tensorRank_le_iff.1 le_rfl)
  have hR : T.tensorRank ≠ 0 := fun hR => by
    rw [hR, Nat.unaryCast.eq_1] at hle
    exact hle.coeff_ne_zero hT (funext fun x => coeff_zero x)
  refine le_antisymm ?_ (hH.nonneg hT)
  calc H T ≤ H (Nat.unaryCast T.tensorRank) := hH.mono hT (hle.coeff_ne_zero hT) hle
    _ = 0 := by rw [hH.apply_unaryCast hR, h, zero_mul]

end Label

section SpectralPoint

/-- The spectral point of a price `H` of scale `δ`: `2 ^ (H T / δ)` at nonzero tensors and `0` at
zero tensors. -/
private noncomputable def expDiv (H : CoordTensor K ι → ℝ) (δ : ℝ) (T : CoordTensor K ι) : ℝ :=
  open scoped Classical in if T.coeff = 0 then 0 else 2 ^ (H T / δ)

variable {δ : ℝ}

private theorem expDiv_of_coeff_ne_zero {T : CoordTensor K ι} (hT : T.coeff ≠ 0) :
    expDiv H δ T = 2 ^ (H T / δ) := by
  simp [expDiv, hT]

private theorem expDiv_of_coeff_eq_zero {T : CoordTensor K ι} (hT : T.coeff = 0) :
    expDiv H δ T = 0 := by
  simp [expDiv, hT]

private theorem expDiv_nonneg (T : CoordTensor K ι) : 0 ≤ expDiv H δ T := by
  by_cases hT : T.coeff = 0
  · rw [expDiv_of_coeff_eq_zero hT]
  · rw [expDiv_of_coeff_ne_zero hT]
    positivity

variable (hH : IsPrice H)
include hH

private theorem expDiv_eq_of_antisymmRel {T U : CoordTensor K ι} (h : AntisymmRel restrictLE T U) :
    expDiv H δ T = expDiv H δ U := by
  by_cases hU : U.coeff = 0
  · rw [expDiv_of_coeff_eq_zero hU,
      expDiv_of_coeff_eq_zero (not_not.1 fun hT => h.1.coeff_ne_zero hT hU)]
  · rw [expDiv_of_coeff_ne_zero hU, expDiv_of_coeff_ne_zero (h.2.coeff_ne_zero hU),
      hH.apply_eq_of_antisymmRel h hU]

private theorem expDiv_mono (hδ : 0 ≤ δ) {U T : CoordTensor K ι} (h : U.restrictLE T) :
    expDiv H δ U ≤ expDiv H δ T := by
  by_cases hU : U.coeff = 0
  · exact (expDiv_of_coeff_eq_zero hU).trans_le (expDiv_nonneg T)
  · rw [expDiv_of_coeff_ne_zero hU, expDiv_of_coeff_ne_zero (h.coeff_ne_zero hU)]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (div_le_div_of_nonneg_right (hH.mono hU (h.coeff_ne_zero hU) h) hδ)

private theorem expDiv_mul (T U : CoordTensor K ι) :
    expDiv H δ (T * U) = expDiv H δ T * expDiv H δ U := by
  by_cases hTU : T.coeff = 0 ∨ U.coeff = 0
  · rw [expDiv_of_coeff_eq_zero (coeff_mul_eq_zero_iff.2 hTU)]
    rcases hTU with hT | hU
    · rw [expDiv_of_coeff_eq_zero hT, zero_mul]
    · rw [expDiv_of_coeff_eq_zero hU, mul_zero]
  · push Not at hTU
    rw [expDiv_of_coeff_ne_zero (fun h => hTU.1 ((coeff_mul_eq_zero_iff.1 h).resolve_right hTU.2)),
      expDiv_of_coeff_ne_zero hTU.1, expDiv_of_coeff_ne_zero hTU.2, hH.map_mul hTU.1 hTU.2, add_div,
      Real.rpow_add two_pos]

/-- With at least one party, a sum constant `c` of `H` makes `expDiv H δ` additive up to the factor
`2 ^ (c / δ)` on direct sums. -/
private theorem expDiv_add_le [Nonempty ι] (hδ : 0 < δ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : HasSumConst H c) (T U : CoordTensor K ι) :
    expDiv H δ (T + U) ≤ 2 ^ (c / δ) * max (expDiv H δ T) (expDiv H δ U) := by
  have hκ : 1 ≤ (2 : ℝ) ^ (c / δ) := Real.one_le_rpow one_le_two (div_nonneg hc0 hδ.le)
  have hmax : 0 ≤ max (expDiv H δ T) (expDiv H δ U) := (expDiv_nonneg T).trans (le_max_left _ _)
  by_cases hT : T.coeff = 0
  · rw [hH.expDiv_eq_of_antisymmRel ((antisymmRel_restrictLE_add_comm T U).trans
      (antisymmRel_restrictLE_add_of_coeff_eq_zero U hT))]
    exact (le_max_right _ _).trans (le_mul_of_one_le_left hmax hκ)
  by_cases hU : U.coeff = 0
  · rw [hH.expDiv_eq_of_antisymmRel (antisymmRel_restrictLE_add_of_coeff_eq_zero T hU)]
    exact (le_max_left _ _).trans (le_mul_of_one_le_left hmax hκ)
  have hmono : Monotone fun x : ℝ => (2 : ℝ) ^ x := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le one_le_two h
  rw [expDiv_of_coeff_ne_zero ((restrictLE_self_add T U).coeff_ne_zero hT),
    expDiv_of_coeff_ne_zero hT, expDiv_of_coeff_ne_zero hU]
  calc (2 : ℝ) ^ (H (T + U) / δ) ≤ 2 ^ ((max (H T) (H U) + c) / δ) :=
        hmono (div_le_div_of_nonneg_right (hH.apply_add_le hc hT hU) hδ.le)
    _ = 2 ^ (c / δ) * max (2 ^ (H T / δ)) (2 ^ (H U / δ)) := by
        rw [add_div, Real.rpow_add two_pos, mul_comm, ← max_div_div_right hδ.le, hmono.map_max]

end SpectralPoint

/-- **The normalisation lemma.** With at least two parties, a price `H` whose value `δ` at the label
`Δ(2)` is positive is `δ · log₂` of a point `F` of the asymptotic spectrum of restriction on nonzero
tensors. The spectral point is `F T = 2 ^ (H T / δ)` on nonzero tensors and `F T = 0` at zero
tensors. -/
theorem exists_mem_asymptoticSpectrum [Nontrivial ι] (hH : IsPrice H)
    (hδ : 0 < H (diagonal (fun _ => 2) (1 : Fin 2 → K))) :
    ∃ F ∈ asymptoticSpectrum (restrictLE : CoordTensor K ι → CoordTensor K ι → Prop),
      ∀ T : CoordTensor K ι, T.coeff ≠ 0 →
        H T = H (diagonal (fun _ => 2) (1 : Fin 2 → K)) * Real.logb 2 (F T) := by
  rw [diagonal_one_eq_unaryCast] at hδ ⊢
  obtain ⟨c, hc0, hc⟩ := hH.exists_hasSumConst
  refine ⟨expDiv H (H (Nat.unaryCast 2)),
    isStrassenPreorder_restrictLE.mem_asymptoticSpectrum_of_map_add_le_mul_max
      (fun U T h => hH.expDiv_mono hδ.le h) hH.expDiv_mul (fun n => ?_)
      (hH.expDiv_add_le hδ hc0 hc), fun T hT => ?_⟩
  · -- The unit tensor `⟨n⟩` has value `δ · log₂ n`.
    rcases eq_or_ne n 0 with rfl | hn
    · rw [Nat.unaryCast.eq_1, expDiv_of_coeff_eq_zero (funext fun x => coeff_zero x),
        Nat.cast_zero]
    · rw [expDiv_of_coeff_ne_zero (coeff_unaryCast_ne_zero hn), hH.apply_unaryCast hn,
        mul_div_cancel_left₀ _ hδ.ne',
        Real.rpow_logb two_pos (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hn)]
  · rw [expDiv_of_coeff_ne_zero hT, Real.logb_rpow two_pos (by norm_num), mul_div_cancel₀ _ hδ.ne']

end IsPrice

end TauCeti
