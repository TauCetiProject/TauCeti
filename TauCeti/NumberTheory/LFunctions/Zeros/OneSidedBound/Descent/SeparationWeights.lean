/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Descent.Parameter
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.HolomorphicChamber
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Order

/-!
# The weights of the separation argument on the descent spaces `W_j`

For admissible data `D` with `m = 2 ^ D.e`, target rank `r = 3 ^ D.e'`, source rank
`k = r + 1 - m`, half-gap `g = r ^ 8` and `1 ≤ j ≤ m`, the space `W_j` has the signs
`D.signsW j`: `+1` before the cut `k + j - 1`, `-1` from it on. This file defines

* `D.orderW j`: the order `-1 - c` on positive and `r - 1 - c` on negative basis vectors, which
  lists the positive vectors first, each sign block in decreasing number;
* `D.conjHolomorphicWeight j τ`: the lowest `K`-type of the parameter `-D.paramW τ`, the weight
  `u` of the conjugates of good forms;
* `D.kernelWeight j τ`: the weight `u°` of the kernel of the pair `(W_j, V°)`, a staircase in the
  column counts `D.colsMinusAt j τ` of `μ⁻`, with shift `j - ⌊m / 2⌋`;
* `D.nStar = 2 f t ³` with `f` the number of infinite places and `t = 5 r`;

and proves that `orderW` is positive-first, that both weights are `K`-dominant for it and have the
holomorphic gap `300 n_*`, that `paramW` increases along `orderW` within each sign, and that the
entries of `conjHolomorphicWeight` are at most `5 b` in modulus.

Adapted from `New.Data.orderW`, `New.Data.conjHolomorphicWeight`, `New.Data.kernelWeight`,
`New.Data.nStar`, `New.Data.isPosFirstOrder_orderW`, `New.Data.paramW_lt_of_orderW_lt`,
`New.Data.isKDominant_kernelWeight`, `New.Data.isKDominant_conjHolomorphicWeight`,
`New.Data.hasHolGap_kernelWeight`, `New.Data.hasHolGap_conjHolomorphicWeight`,
`New.Data.mul_nStar_le_sum_colsMinus`, `New.Data.mul_nStar_add_t_le_halfGap` and
`New.Data.abs_conjHolomorphicWeight_le` in `src/New/OneLift/ComparisonOperator/ExchangeData.lean`
of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`). There the
weights are read off the staircase form of the lowest `K`-type; here the `K`-dominance and the gap
of `conjHolomorphicWeight` come from the lowest `K`-type API on main, and `kernelWeight` is written
out by its two cases.
-/

public noncomputable section

open NumberField TauCeti.DiscreteSeries Finset
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "s" => 22 * D.e

local notation "E" => P.hostField (22 * D.e)

/-! ### Signs, order and size -/

/-- The signs of `W_j`: `1` before the cut `k + j - 1`, `-1` from it on. -/
abbrev signsW (j : ℕ) : Fin (3 ^ D.e') → ℤˣ :=
  fun c ↦ descentCutSign ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) c

/-- A basis vector of `W_j` has sign `1` exactly before the cut `k + j - 1`. -/
theorem signsW_eq_one_iff {j : ℕ} {c : Fin (3 ^ D.e')} :
    D.signsW j c = 1 ↔ (c : ℕ) < (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 :=
  descentCutSign_eq_one_iff

/-- A basis vector of `W_j` has sign `-1` exactly from the cut `k + j - 1` on. -/
theorem signsW_eq_neg_one_iff {j : ℕ} {c : Fin (3 ^ D.e')} :
    D.signsW j c = -1 ↔ (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 ≤ (c : ℕ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ descentCutSign_of_le h⟩
  by_contra hc
  -- `signsW` is an abbreviation for this `descentCutSign`
  have h' : descentCutSign ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) (c : ℕ) = -1 := h
  rw [descentCutSign_of_lt (not_le.1 hc)] at h'
  exact absurd h' (by decide)

/-- The number `n_* = 2 f t ³`, with `f` the number of infinite places of the host field and
`t = 5 r`. -/
def nStar : ℕ := Fintype.card (InfinitePlace E) * (2 * (5 * 3 ^ D.e') ^ 3)

/-- The defining formula of `nStar`. -/
theorem nStar_def : D.nStar = Fintype.card (InfinitePlace E) * (2 * (5 * 3 ^ D.e') ^ 3) :=
  (rfl)

/-- `300 n_* + t ≤ r ^ 8`: the host field has at most `x ^ 12 ≤ r ^ 3` infinite places. -/
theorem mul_nStar_add_le : 300 * D.nStar + 5 * 3 ^ D.e' ≤ (3 ^ D.e') ^ 8 := by
  have hf : Fintype.card (InfinitePlace E) ≤ x ^ 12 := by exact_mod_cast D.host_place_count_le
  have hx : 3 ^ 8 ≤ x := D.three_pow_eight_le_cutoff
  have hr : x ^ 5 ≤ 3 ^ D.e' := D.rank_mem.1
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hfr : Fintype.card (InfinitePlace E) ≤ (3 ^ D.e') ^ 3 :=
    calc _ ≤ x ^ 12 := hf
      _ ≤ x ^ 15 := Nat.pow_le_pow_right hx1 (by norm_num)
      _ = (x ^ 5) ^ 3 := by ring
      _ ≤ (3 ^ D.e') ^ 3 := Nat.pow_le_pow_left hr 3
  have hxr : x ≤ 3 ^ D.e' := le_trans (Nat.le_self_pow (by norm_num) x) hr
  have hr2 : 75001 ≤ (3 ^ D.e') ^ 2 :=
    le_trans (by norm_num : 75001 ≤ (3 ^ 8) ^ 2) (Nat.pow_le_pow_left (le_trans hx hxr) 2)
  have h3r : 3 ≤ 3 ^ D.e' := Nat.le_self_pow D.e'_pos.ne' 3
  have hr5 : 5 ≤ (3 ^ D.e') ^ 5 := le_trans (by norm_num : 5 ≤ 3 ^ 5) (Nat.pow_le_pow_left h3r 5)
  have h5r : 5 * 3 ^ D.e' ≤ (3 ^ D.e') ^ 6 := by
    calc 5 * 3 ^ D.e' ≤ (3 ^ D.e') ^ 5 * 3 ^ D.e' := Nat.mul_le_mul_right _ hr5
      _ = (3 ^ D.e') ^ 6 := by ring
  rw [nStar]
  calc 300 * (Fintype.card (InfinitePlace E) * (2 * (5 * 3 ^ D.e') ^ 3)) + 5 * 3 ^ D.e'
      = 75000 * (Fintype.card (InfinitePlace E) * (3 ^ D.e') ^ 3) + 5 * 3 ^ D.e' := by ring
    _ ≤ 75000 * ((3 ^ D.e') ^ 3 * (3 ^ D.e') ^ 3) + (3 ^ D.e') ^ 6 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hfr)) h5r
    _ = 75001 * (3 ^ D.e') ^ 6 := by ring
    _ ≤ (3 ^ D.e') ^ 2 * (3 ^ D.e') ^ 6 := Nat.mul_le_mul_right _ hr2
    _ = (3 ^ D.e') ^ 8 := by ring

/-- The order on the basis of `W_j`: `-1 - c` on vectors of sign `1` and `r - 1 - c` on vectors of
sign `-1`. Positive vectors come first, each sign block in decreasing number. -/
def orderW (j : ℕ) (c : Fin (3 ^ D.e')) : ℤ :=
  if D.signsW j c = 1 then -1 - (c : ℕ) else (3 ^ D.e' : ℕ) - 1 - (c : ℕ)

/-- The defining formula of `orderW`. -/
theorem orderW_def (j : ℕ) (c : Fin (3 ^ D.e')) :
    D.orderW j c =
      if D.signsW j c = 1 then -1 - ((c : ℕ) : ℤ) else ((3 ^ D.e' : ℕ) : ℤ) - 1 - ((c : ℕ) : ℤ) :=
  (rfl)

/-- Within one sign, `orderW` reverses the numbering of the basis. -/
theorem orderW_lt_iff {j : ℕ} {a b : Fin (3 ^ D.e')} (h : D.signsW j a = D.signsW j b) :
    D.orderW j a < D.orderW j b ↔ (b : ℕ) < a := by
  rw [orderW_def, orderW_def, h]
  split_ifs <;> omega

/-- The order `orderW j` is injective and puts every vector of sign `1` before every vector of
sign `-1`. -/
theorem isPosFirstOrder_orderW (j : ℕ) : IsPosFirstOrder (D.signsW j) (D.orderW j) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  refine isPosFirstOrder_iff.2 ⟨fun a b h ↦ ?_, fun a b ha hb ↦ ?_⟩
  · have := a.isLt
    have := b.isLt
    rw [orderW_def, orderW_def] at h
    split_ifs at h <;> exact Fin.ext (by omega)
  · have := b.isLt
    simp only [orderW_def, ha, hb, hne, ↓reduceIte]
    omega

/-! ### The parameter along the order -/

/-- Within one sign of `W_j`, the doubled target row increases along `orderW j`. -/
theorem paramW_lt_of_orderW_lt (τ : InfinitePlace E) {j : ℕ} {a b : Fin (3 ^ D.e')}
    (h_sign : D.signsW j a = D.signsW j b) (h_order : D.orderW j a < D.orderW j b) :
    D.paramW τ a < D.paramW τ b :=
  D.paramW_lt_of_lt ((D.orderW_lt_iff h_sign).1 h_order)

/-! ### The weight of the conjugates of good forms -/

/-- The weight `u` of the conjugates of good forms on `W_j` at `τ`: the lowest `K`-type of the
parameter `-D.paramW τ` with the signs of `W_j`. -/
def conjHolomorphicWeight (j : ℕ) (τ : InfinitePlace E) : Fin (3 ^ D.e') → ℤ :=
  lowestKType (D.signsW j) (-D.paramW τ)

/-- The defining formula of `conjHolomorphicWeight`. -/
theorem conjHolomorphicWeight_def (j : ℕ) (τ : InfinitePlace E) :
    D.conjHolomorphicWeight j τ = lowestKType (D.signsW j) (-D.paramW τ) :=
  (rfl)

/-- The weight `conjHolomorphicWeight j τ` is `K`-dominant for `orderW j`. -/
theorem isKDominant_conjHolomorphicWeight (j : ℕ) (τ : InfinitePlace E) :
    IsKDominant (D.signsW j) (D.orderW j) (D.conjHolomorphicWeight j τ) :=
  isKDominant_lowestKType_of_lt_of_eq _ (D.hasGap_paramW τ j).neg.injective
    (fun a b ↦ ⟨D.targetRow τ b - D.targetRow τ a, by simp only [Pi.neg_apply, paramW_def]; ring⟩)
    -- `(-f) a` is `-f a` by `Pi.neg_apply`
    fun a b hs ho ↦ show -D.paramW τ b < -D.paramW τ a from
      neg_lt_neg (D.paramW_lt_of_orderW_lt τ hs ho)

/-- Every entry of `conjHolomorphicWeight j τ` at a vector of sign `-1` exceeds every entry at a
vector of sign `1` by at least `300 n_*`. -/
theorem hasHolGap_conjHolomorphicWeight (j : ℕ) (τ : InfinitePlace E) :
    HasHolGap (D.signsW j) (D.conjHolomorphicWeight j τ) (300 * D.nStar) := by
  have hcross : ∀ a b, D.signsW j a = 1 → D.signsW j b = -1 →
      (-D.paramW τ) a < (-D.paramW τ) b := by
    intro a b ha hb
    rw [signsW_eq_one_iff] at ha
    rw [signsW_eq_neg_one_iff] at hb
    exact neg_lt_neg (D.paramW_lt_of_lt (by omega))
  have h := hasHolGap_lowestKType_of_holChamber (D.hasGap_paramW τ j).neg hcross
  have hn := D.mul_nStar_add_le
  refine hasHolGap_iff.2 fun a b ha hb ↦ ?_
  -- `h` is stated with `signsW` unfolded; restate it with `signsW` so that `omega` sees one atom
  have := hasHolGap_iff.1 (show HasHolGap (D.signsW j) (D.conjHolomorphicWeight j τ)
    (2 * (3 ^ D.e') ^ 8 + 1) from h) a b ha hb
  omega

/-- The entries of `conjHolomorphicWeight j τ` are at most `5 b` in modulus. -/
theorem abs_conjHolomorphicWeight_le (j : ℕ) (τ : InfinitePlace E) (c : Fin (3 ^ D.e')) :
    |(D.conjHolomorphicWeight j τ c : ℝ)| ≤ 5 * D.b := by
  have hl : |(-D.paramW τ) c| ≤ 2 * D.liftWeight (2 ^ D.e) (P.hostPlaceEquiv s τ) := by
    rw [Pi.neg_apply, abs_neg, paramW_def, abs_mul, abs_two]
    have := D.abs_targetRow_le τ c.isLt
    omega
  have hu := abs_lowestKType_le_abs_add (D.signsW j) (-D.paramW τ) c
  rw [Fintype.card_fin] at hu
  have hm := Nat.one_le_two_pow (n := D.e)
  have hrg : 3 ^ D.e' ≤ (3 ^ D.e') ^ 8 := Nat.le_self_pow (by norm_num) _
  have hmg : (3 ^ D.e') ^ 8 ≤ 2 ^ D.e * (3 ^ D.e') ^ 8 := Nat.le_mul_of_pos_left _ (by omega)
  have hB := D.liftWeight_le_two_mul_b (j := 2 * 2 ^ D.e) le_rfl (P.hostPlaceEquiv s τ)
  have hAB : D.liftWeight (2 ^ D.e) (P.hostPlaceEquiv s τ) + 2 * 3 ^ D.e' ≤
      D.liftWeight (2 * 2 ^ D.e) (P.hostPlaceEquiv s τ) := by
    rw [D.liftWeight_eq_cutoffWeight_add, D.liftWeight_eq_cutoffWeight_add]
    nlinarith
  have hc : |D.conjHolomorphicWeight j τ c| ≤ 5 * D.b := by
    rw [conjHolomorphicWeight_def]
    omega
  exact_mod_cast hc

/-! ### The weight of the kernel of `(W_j, V°)` -/

/-- The weight `u°` on `W_j` of the kernel of the pair `(W_j, V°)`: the shift `j - ⌊m / 2⌋` on
vectors of sign `1`; on a vector `c` of sign `-1` the shift plus the rank `t - 9 m - 1` of `V°`
plus the number of columns of `μ⁻` of height strictly between `r - 1 - c` and `t - 9 m - 1`. -/
def kernelWeight (j : ℕ) (τ : InfinitePlace E) (c : Fin (3 ^ D.e')) : ℤ :=
  if D.signsW j c = 1 then (j : ℤ) - (2 ^ D.e / 2 : ℕ)
  else (j : ℤ) - (2 ^ D.e / 2 : ℕ) + (5 * 3 ^ D.e' - 9 * 2 ^ D.e - 1 : ℕ) +
    ∑ y ∈ Ioo (3 ^ D.e' - 1 - (c : ℕ)) (5 * 3 ^ D.e' - 9 * 2 ^ D.e - 1),
      (D.colsMinusAt j τ y : ℤ)

/-- At a vector of sign `1`, `kernelWeight j τ` is the shift `j - ⌊m / 2⌋`. -/
theorem kernelWeight_of_eq_one {j : ℕ} {τ : InfinitePlace E} {c : Fin (3 ^ D.e')}
    (hc : D.signsW j c = 1) : D.kernelWeight j τ c = (j : ℤ) - (2 ^ D.e / 2 : ℕ) := by
  simp only [kernelWeight, hc, ↓reduceIte]

/-- At a vector `c` of sign `-1`, `kernelWeight j τ` is the shift `j - ⌊m / 2⌋` plus
`t - 9 m - 1` plus the number of columns of `μ⁻` of height strictly between `r - 1 - c` and
`t - 9 m - 1`. -/
theorem kernelWeight_of_eq_neg_one {j : ℕ} {τ : InfinitePlace E} {c : Fin (3 ^ D.e')}
    (hc : D.signsW j c = -1) :
    D.kernelWeight j τ c = (j : ℤ) - (2 ^ D.e / 2 : ℕ) + (5 * 3 ^ D.e' - 9 * 2 ^ D.e - 1 : ℕ) +
      ∑ y ∈ Ioo (3 ^ D.e' - 1 - (c : ℕ)) (5 * 3 ^ D.e' - 9 * 2 ^ D.e - 1),
        (D.colsMinusAt j τ y : ℤ) := by
  have hc' : ¬D.signsW j c = 1 := by rw [hc]; decide
  simp only [kernelWeight, hc', ↓reduceIte]

/-- The weight `kernelWeight j τ` is `K`-dominant for `orderW j`. -/
theorem isKDominant_kernelWeight (j : ℕ) (τ : InfinitePlace E) :
    IsKDominant (D.signsW j) (D.orderW j) (D.kernelWeight j τ) := by
  refine isKDominant_iff.2 fun a b hs ho ↦ ?_
  have hlt := (D.orderW_lt_iff hs).1 ho
  by_cases hb : D.signsW j b = 1
  · have ha : D.signsW j a = 1 := hs.trans hb
    simp only [D.kernelWeight_of_eq_one ha, D.kernelWeight_of_eq_one hb, le_refl]
  · have hb' : D.signsW j b = -1 := (Int.units_eq_one_or _).resolve_left hb
    rw [D.kernelWeight_of_eq_neg_one (hs.trans hb'), D.kernelWeight_of_eq_neg_one hb']
    have hsub : Ioo (3 ^ D.e' - 1 - (b : ℕ)) (5 * 3 ^ D.e' - 9 * 2 ^ D.e - 1) ⊆
        Ioo (3 ^ D.e' - 1 - (a : ℕ)) (5 * 3 ^ D.e' - 9 * 2 ^ D.e - 1) :=
      Ioo_subset_Ioo_left (by omega)
    have := sum_le_sum_of_subset_of_nonneg (f := fun y ↦ (D.colsMinusAt j τ y : ℤ)) hsub
      fun _ _ _ ↦ by positivity
    linarith

/-- For `j ≤ m`, the column count of `μ⁻` at the height `m - j` is `g - (t - 1) / 2 - 1`. -/
theorem colsMinusAt_chainLength_sub {j : ℕ} (hj : j ≤ 2 ^ D.e) (τ : InfinitePlace E) :
    (D.colsMinusAt j τ (2 ^ D.e - j) : ℤ) =
      ((3 ^ D.e') ^ 8 : ℕ) - ((5 * 3 ^ D.e' - 1) / 2 : ℕ) - 1 := by
  have hmr := D.hundred_mul_chainLength_le_rank
  have hm := Nat.one_le_two_pow (n := D.e)
  have hκ := D.rank_le_cutoffWeight (P.hostPlaceEquiv s τ)
  have hk : 0 < 3 ^ D.e' + 1 - 2 ^ D.e := by omega
  have hG0 : (0 : ℤ) ≤ 2 * j * ((3 ^ D.e') ^ 8 : ℕ) := by positivity
  have i2 : 3 ^ D.e' - (2 ^ D.e - j) = 3 ^ D.e' + 1 - 2 ^ D.e - 1 + j := by omega
  have h1 : -(D.cutoffWeight (P.hostPlaceEquiv s τ) : ℤ) - 2 * j * ((3 ^ D.e') ^ 8 : ℕ) ≤
      D.targetRow τ (3 ^ D.e' + 1 - 2 ^ D.e - 1 + j - 1) := by
    rw [targetRow_def]
    by_cases hi : 3 ^ D.e' + 1 - 2 ^ D.e - 1 + j - 1 + 1 < 3 ^ D.e' + 1 - 2 ^ D.e
    · rw [targetParameter_of_succ_lt _ _ hi]
      omega
    · rw [targetParameter_of_le_succ _ _ (not_lt.1 hi)]
      have he' : 3 ^ D.e' + 1 - 2 ^ D.e - 1 + j - 1 + 2 = 3 ^ D.e' + 1 - 2 ^ D.e + j := by omega
      have he : ((3 ^ D.e' + 1 - 2 ^ D.e - 1 + j - 1 : ℕ) : ℤ) + 2 -
          ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℤ) = j := by
        have := congrArg (Nat.cast : ℕ → ℤ) he'
        push_cast at this
        linarith
      rw [he]
      linarith
  have h2 : D.targetRow τ (3 ^ D.e' + 1 - 2 ^ D.e - 1 + j) =
      -(D.cutoffWeight (P.hostPlaceEquiv s τ) : ℤ) - 2 * j * ((3 ^ D.e') ^ 8 : ℕ) -
        2 * ((3 ^ D.e') ^ 8 : ℕ) := by
    rw [targetRow_def, targetParameter_sub_one_add hk]
    push_cast
    ring
  have h3 : (D.liftWeight j (P.hostPlaceEquiv s τ) : ℤ) =
      (D.cutoffWeight (P.hostPlaceEquiv s τ) : ℤ) + 2 * j * ((3 ^ D.e') ^ 8 : ℕ) +
        ((3 ^ D.e') ^ 8 : ℕ) := by
    rw [D.liftWeight_eq_cutoffWeight_add]
    push_cast
    ring
  have hn := D.mul_nStar_add_le
  have hG' : (((5 * 3 ^ D.e' - 1) / 2 : ℕ) : ℤ) + 1 ≤ (((3 ^ D.e') ^ 8 : ℕ) : ℤ) := by
    have : (5 * 3 ^ D.e' - 1) / 2 + 1 ≤ (3 ^ D.e') ^ 8 := by omega
    exact_mod_cast this
  rw [colsMinusAt_def, i2, h2, h3]
  generalize D.targetRow τ (3 ^ D.e' + 1 - 2 ^ D.e - 1 + j - 1) = A at h1 ⊢
  generalize (D.cutoffWeight (P.hostPlaceEquiv s τ) : ℤ) = κ at h1 ⊢
  generalize (((3 ^ D.e') ^ 8 : ℕ) : ℤ) = G at h1 hG' ⊢
  generalize 2 * (j : ℤ) * G = J at h1 ⊢
  rw [min_eq_right (by omega), Int.toNat_of_nonneg (by omega)]
  ring

/-- Every entry of `kernelWeight j τ` at a vector of sign `-1` exceeds every entry at a vector of
sign `1` by at least `300 n_*`. -/
theorem hasHolGap_kernelWeight (j : ℕ) (τ : InfinitePlace E) :
    HasHolGap (D.signsW j) (D.kernelWeight j τ) (300 * D.nStar) := by
  refine hasHolGap_iff.2 fun a b ha hb ↦ ?_
  have hb' := D.signsW_eq_neg_one_iff.1 hb
  have hmr := D.hundred_mul_chainLength_le_rank
  have hj : j ≤ 2 ^ D.e := by have := b.isLt; omega
  have hval := D.colsMinusAt_chainLength_sub hj τ
  have hn := D.mul_nStar_add_le
  have hmem : 2 ^ D.e - j ∈ Ioo (3 ^ D.e' - 1 - (b : ℕ)) (5 * 3 ^ D.e' - 9 * 2 ^ D.e - 1) := by
    rw [mem_Ioo]
    omega
  have hle := single_le_sum (f := fun y ↦ (D.colsMinusAt j τ y : ℤ)) (fun _ _ ↦ by positivity)
    hmem
  rw [D.kernelWeight_of_eq_one ha, D.kernelWeight_of_eq_neg_one hb]
  omega

/-- The order `orderW j` puts the signs `1` first; `conjHolomorphicWeight j τ` and
`kernelWeight j τ` are `K`-dominant for it and have holomorphic gap `300 n_*`; and the entries of
`conjHolomorphicWeight j τ` are at most `5 b` in modulus. -/
theorem weights_spec (j : ℕ) :
    IsPosFirstOrder (D.signsW j) (D.orderW j) ∧
    (∀ τ, IsKDominant (D.signsW j) (D.orderW j) (D.conjHolomorphicWeight j τ)) ∧
    (∀ τ, IsKDominant (D.signsW j) (D.orderW j) (D.kernelWeight j τ)) ∧
    (∀ τ, HasHolGap (D.signsW j) (D.conjHolomorphicWeight j τ) (300 * D.nStar)) ∧
    (∀ τ, HasHolGap (D.signsW j) (D.kernelWeight j τ) (300 * D.nStar)) ∧
    ∀ τ i, |(D.conjHolomorphicWeight j τ i : ℝ)| ≤ 5 * D.b :=
  ⟨D.isPosFirstOrder_orderW j, D.isKDominant_conjHolomorphicWeight j,
    D.isKDominant_kernelWeight j, D.hasHolGap_conjHolomorphicWeight j,
    D.hasHolGap_kernelWeight j, D.abs_conjHolomorphicWeight_le j⟩

end TauCeti.OneSidedBound.AdmissibleData
