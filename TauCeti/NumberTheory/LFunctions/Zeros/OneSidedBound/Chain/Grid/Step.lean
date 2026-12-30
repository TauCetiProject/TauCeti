/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Weight.Admissible
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Parameter.BlockRule
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Rank

/-!
# The steps of the grids of admissible data

Let `D` be admissible data. Along a step `(i, j) → (i + 1, j)` or `(i, j) → (i, j + 1)` of a grid
of `D`, this file gives the two inputs of the edge theorem besides the kernels: the parameters of
the two nodes correspond, and the characters of the step have the weights of the step.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.card_gridIndex`: the rank of the node `(i, j)`.
* `TauCeti.OneSidedBound.AdmissibleData.card_gridIndex_le_fourteen_mul_two_pow`,
  `TauCeti.OneSidedBound.AdmissibleData.five_hundred_mul_card_gridIndex_add_pow_three_le`: the rank
  of a node with indices at most `2 ^ D.e` is at most `14 * 2 ^ D.e * 3 ^ D.e'`, and the gap
  `500 (N + N') ^ 3` of two such nodes of ranks `N`, `N'` is at most twice the half-gap
  `(3 ^ D.e') ^ 8`.
* `TauCeti.OneSidedBound.AdmissibleData.occCount_gridSign_add_lt`: fewer than half of the combined
  signs at `(i, n + 1)` and `(i + 1, n + 1)` of a triangle are negative.
* `TauCeti.OneSidedBound.AdmissibleData.abs_gridParam_le`: for `i ≤ 2 ^ D.e` and
  `o + j ≤ 2 ^ D.e`, every entry of the doubled parameter `D.gridParam z o i j τ` has absolute
  value at most `20 * D.b`.
* `TauCeti.OneSidedBound.AdmissibleData.paramsCorrespond_neg_gridParam_succ_left`: for
  `i < 2 ^ D.e` and `j ≤ 2 ^ D.e`, the negated parameters of `(i, j)` and `(i + 1, j)` correspond
  (`TauCeti.ParamsCorrespond`) for the weights `D.gridWeight z i` of the two ranks.
* `TauCeti.OneSidedBound.AdmissibleData.paramsCorrespond_gridParam_succ_right`: for `i ≤ 2 ^ D.e`,
  `o + j < 2 ^ D.e` and `o` even or `i = 0`, the parameters with offset `o` of `(i, j)` and
  `(i, j + 1)` correspond for the weights `D.gridWeight (!z) (o + j)`. This covers the grids
  (`o = 0`) and the triangles (`i = 0`).
* `TauCeti.OneSidedBound.AdmissibleData.paramsCorrespond_leftPair`: for `i + j < 2 ^ D.e`, the
  negated parameters of `(i + 1, 0, j)` and `(i, 0, j + 1)` correspond for the left-pair weights
  `N - D.gridWeight (!z) i N`.
* `TauCeti.OneSidedBound.AdmissibleData.hasWeightTamePart_gridChar`: if `υ` has weight one and
  trivial tame part, and the finite set `S` of places contains the auxiliary places and, if
  `c` is true, the modulus of `ξ`, then `D.gridChar υ ξ c l r` has weight `D.gridWeight c l r`
  and tame part `D.gridTamePart ξ c l S`. The form for `υ` of arbitrary weight is
  `hasWeightTamePart_gridChar_of_weight`.

## Attribution

Adapted from leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0),
`src/New/UpperBound/Objects/Parameters.lean`, declarations
`New.Data.mul_card_gridIndex_add_pow_three_le`, `New.Data.abs_gridParam_le`,
`New.Data.paramsCorrespond_grid_succ_left`, `New.Data.paramsCorrespond_grid_succ_right` and
`New.Data.paramsCorrespond_leftPair`,
`src/New/Determinant/Chain/ChainNorms.lean`, declaration `New.Data.negCount_gridSigns_add_lt`, and
`src/New/Determinant/AuxiliaryForms/PathData.lean`, declaration `New.Data.gridChar_hasWeight`. Here
the block rule of a step is main's `TauCeti.ThetaLift.isBlockRule_neg_gridParam_succ_left`,
`TauCeti.ThetaLift.isBlockRule_gridParam_succ_right` and
`TauCeti.ThetaLift.isBlockRule_neg_gridParam_insert_first`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

/-! ### Ranks of the nodes -/

/-- The rank of the node `(i, j)` of the grid `z` of `D`: the stem has `3 ^ D.e' + z.toNat`
elements, and the blocks of the two families have `5 * 3 ^ D.e' + z.toNat` and
`5 * 3 ^ D.e' - z.toNat` elements. -/
theorem card_gridIndex (z : Bool) (i j : ℕ) :
    Fintype.card (D.GridIndex z i j) =
      (3 ^ D.e' + z.toNat) +
        (i * (5 * 3 ^ D.e' + z.toNat) + j * (5 * 3 ^ D.e' - z.toNat)) := by
  rw [← Nat.card_eq_fintype_card, ThetaLift.card_gridIndex,
    D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow]

/-- The rank of a node of a grid of `D` with both indices at most `2 ^ D.e` is at most
`14 * 2 ^ D.e * 3 ^ D.e'`. -/
theorem card_gridIndex_le_fourteen_mul_two_pow {z : Bool} {i j : ℕ} (hi : i ≤ 2 ^ D.e)
    (hj : j ≤ 2 ^ D.e) : Fintype.card (D.GridIndex z i j) ≤ 14 * 2 ^ D.e * 3 ^ D.e' := by
  have hm := D.chainLength_le_rank
  have h := ThetaLift.card_gridIndex_le_two_mul (enlarged := z)
    (r := 3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e) (t := 5 * 3 ^ D.e') (k := 3 ^ D.e')
    (m := 2 ^ D.e) (by
      rw [D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow]
      have := Nat.one_le_pow D.e' 3 (by norm_num)
      generalize (2 : ℕ) ^ D.e = M at hm ⊢
      omega) hi hj
  rw [Nat.card_eq_fintype_card] at h
  refine h.trans ?_
  have h1 := Nat.one_le_pow D.e' 3 (by norm_num)
  have h2 := Nat.one_le_two_pow (n := D.e)
  generalize (2 : ℕ) ^ D.e = M at h2 ⊢
  generalize (3 : ℕ) ^ D.e' = R at h1 ⊢
  nlinarith

/-- The rank of a node of a grid of `D` with both indices at most `2 ^ D.e` is at most
`14 (3 ^ D.e') ^ 2`. -/
theorem card_gridIndex_le_fourteen_mul {z : Bool} {i j : ℕ} (hi : i ≤ 2 ^ D.e)
    (hj : j ≤ 2 ^ D.e) : Fintype.card (D.GridIndex z i j) ≤ 14 * (3 ^ D.e') ^ 2 := by
  calc Fintype.card (D.GridIndex z i j)
      ≤ 14 * 2 ^ D.e * 3 ^ D.e' := D.card_gridIndex_le_fourteen_mul_two_pow hi hj
    _ ≤ 14 * 3 ^ D.e' * 3 ^ D.e' :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 14 D.chainLength_le_rank)
    _ = 14 * (3 ^ D.e') ^ 2 := by ring

/-- The gap `500 (N + N') ^ 3` for the ranks `N`, `N'` of two nodes of grids of `D` with all
indices at most `2 ^ D.e` is at most twice the half-gap `(3 ^ D.e') ^ 8`. -/
theorem five_hundred_mul_card_gridIndex_add_pow_three_le {z z' : Bool} {i j i' j' : ℕ}
    (hi : i ≤ 2 ^ D.e) (hj : j ≤ 2 ^ D.e) (hi' : i' ≤ 2 ^ D.e) (hj' : j' ≤ 2 ^ D.e) :
    500 * (Fintype.card (D.GridIndex z i j) + Fintype.card (D.GridIndex z' i' j')) ^ 3 ≤
      2 * ((3 : ℕ) ^ D.e') ^ 8 := by
  have hN := D.card_gridIndex_le_fourteen_mul (z := z) hi hj
  have hN' := D.card_gridIndex_le_fourteen_mul (z := z') hi' hj'
  -- the target rank is at least `x ^ 5 ≥ 3 ^ 40`, so its square exceeds `500 * 28 ^ 3 / 2`
  have hR : 5488000 ≤ ((3 : ℕ) ^ D.e') ^ 2 := by
    have h5 : x ^ 5 ≤ 3 ^ D.e' := D.rank_mem.1
    have hx : 3 ^ 8 ≤ x := D.three_pow_eight_le_cutoff
    calc 5488000 ≤ ((3 ^ 8) ^ 5) ^ 2 := by norm_num
      _ ≤ (x ^ 5) ^ 2 := by gcongr
      _ ≤ _ := by gcongr
  generalize Fintype.card (D.GridIndex z i j) = N at hN ⊢
  generalize Fintype.card (D.GridIndex z' i' j') = N' at hN' ⊢
  generalize (3 : ℕ) ^ D.e' = R at hN hN' hR ⊢
  calc 500 * (N + N') ^ 3 ≤ 500 * (28 * R ^ 2) ^ 3 := by gcongr; omega
    _ = 500 * 28 ^ 3 * R ^ 6 := by ring
    _ ≤ 2 * R ^ 2 * R ^ 6 := Nat.mul_le_mul_right _ (by linarith)
    _ = 2 * R ^ 8 := by ring

/-- The nodes of the enlarged grid have even rank. -/
theorem even_card_gridIndex_true (i j : ℕ) : Even (Fintype.card (D.GridIndex true i j)) := by
  rw [D.card_gridIndex]
  have h3 : Odd ((3 : ℕ) ^ D.e') := Odd.pow (by decide)
  have h5 : Odd (5 * (3 : ℕ) ^ D.e') := (by decide : Odd 5).mul h3
  simp only [Bool.toNat_true]
  exact (h3.add_one).add ((Even.mul_left (h5.add_one) i).add
    (Even.mul_left (h5.tsub_odd odd_one) j))

/-- Fewer than half of the combined signs at the nodes `(i, n + 1)` and `(i + 1, n + 1)` of the
triangle `z` are negative: only base entries can be negative, and each added block is strictly
larger than the base. -/
theorem occCount_gridSign_add_lt (z : Bool) (i n : ℕ) :
    Function.occCount (D.gridSign z i 0 (n + 1)) (-1) +
        Function.occCount (D.gridSign z (i + 1) 0 (n + 1)) (-1) <
      Fintype.card (D.GridIndex z 0 (n + 1)) := by
  have hle (o : ℕ) : Function.occCount (D.gridSign z o 0 (n + 1)) (-1) ≤
      3 ^ D.e' + z.toNat := by
    simpa [D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow] using
      ThetaLift.occCount_gridSign_neg_one_le (enlarged := z)
        (r := 3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e) (t := 5 * 3 ^ D.e') (i := 0) (j := n + 1)
        (3 ^ D.e' + 1 - 2 ^ D.e) o
  rw [D.card_gridIndex, zero_mul, zero_add]
  have hpow : 1 ≤ 3 ^ D.e' := Nat.one_le_pow D.e' 3 (by norm_num)
  have hz : z.toNat ≤ 1 := Bool.toNat_le z
  have hblock : 3 ^ D.e' + z.toNat < 5 * 3 ^ D.e' - z.toNat := by omega
  nlinarith [hle i, hle (i + 1)]

/-- The hypotheses of the block rule of a step of the grids (`TauCeti.ThetaLift.isBlockRule_*`)
on the base rank `k = 3 ^ D.e' + 1 - 2 ^ D.e`, the block length `t = 5 * 3 ^ D.e'`, the half-gap
`g = (3 ^ D.e') ^ 8` and any `κ`: `t < 2 g`, `k ≤ k / 2 + κ + 2 g` and `0 < k`. -/
private theorem blockRule_hyps (κ : ℕ) :
    5 * 3 ^ D.e' < 2 * ((3 : ℕ) ^ D.e') ^ 8 ∧
      3 ^ D.e' + 1 - 2 ^ D.e ≤ (3 ^ D.e' + 1 - 2 ^ D.e) / 2 + κ + 2 * ((3 : ℕ) ^ D.e') ^ 8 ∧
      0 < 3 ^ D.e' + 1 - 2 ^ D.e := by
  have hm := D.chainLength_le_rank
  have h2 := Nat.one_le_two_pow (n := D.e)
  have h5 := D.five_mul_rank_le_halfGap
  generalize (2 : ℕ) ^ D.e = M at hm h2 ⊢
  generalize ((3 : ℕ) ^ D.e') ^ 8 = G at h5 ⊢
  generalize (3 : ℕ) ^ D.e' = R at hm h5 ⊢
  omega

/-! ### Bounds on grid parameters -/

/-- Before the parity lowering, every entry of `gridEntry` at `(o, i, j)` with `i ≤ 2 ^ D.e` and
`o + j ≤ 2 ^ D.e` is strictly below `10 * D.liftWeight (2 * 2 ^ D.e) v` in absolute value. -/
private theorem abs_gridEntry_add_one_le (z : Bool) {o i j : ℕ} (hi : i ≤ 2 ^ D.e)
    (hj : o + j ≤ 2 ^ D.e) (v : (ZMod (P.q₁ (22 * D.e)))ˣ) (a : D.GridIndex z i j) :
    |ThetaLift.gridEntry z (3 ^ D.e' + 1 - 2 ^ D.e) (D.cutoffWeight v)
        (((3 : ℕ) ^ D.e') ^ 8) (2 ^ D.e) (5 * 3 ^ D.e') o i j a| + 1 ≤
      (10 * D.liftWeight (2 * 2 ^ D.e) v : ℕ) := by
  set g := ((3 : ℕ) ^ D.e') ^ 8
  have hlw : D.liftWeight (2 * 2 ^ D.e) v = D.cutoffWeight v + (4 * 2 ^ D.e + 1) * g := by
    rw [D.liftWeight_eq_cutoffWeight_add]
    ring
  have hmr := D.chainLength_le_rank
  have : (5 * 3 ^ D.e' : ℤ) ≤ g := by exact_mod_cast D.five_mul_rank_le_halfGap
  have : (1 : ℤ) ≤ g := by exact_mod_cast Nat.one_le_pow (8 : ℕ) (3 ^ D.e') (by positivity)
  have : (1 : ℤ) ≤ 2 ^ D.e := by exact_mod_cast Nat.one_le_two_pow (n := D.e)
  rcases a with n | ⟨l, b⟩ | ⟨l, b⟩
  · have hκ := D.rank_le_cutoffWeight v
    have hn : (n : ℕ) < 3 ^ D.e' + z.toNat := by
      have h3 := D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow
      have := n.isLt
      omega
    have htarget := abs_targetParameter_le (k := 3 ^ D.e' + 1 - 2 ^ D.e)
      (κ := D.cutoffWeight v) (g := g) (i := n) (j := 2 ^ D.e + 1) (by omega)
      (by cases z <;> simp at hn <;> omega)
    rw [abs_le] at htarget
    rw [ThetaLift.gridEntry_inl, ← le_sub_iff_add_le, abs_le]
    cases z <;> simp only [Bool.toNat_false, Bool.toNat_true, hlw] at htarget ⊢ <;>
      push_cast at htarget ⊢ <;> constructor <;> nlinarith
  · rw [ThetaLift.gridEntry_inr_inl, ← le_sub_iff_add_le, abs_le]
    have hl : ((l : ℕ) : ℤ) < 2 ^ D.e := by exact_mod_cast lt_of_lt_of_le l.isLt hi
    have hb : ((b : ℕ) : ℤ) < (5 * 3 ^ D.e' + z.toNat : ℕ) := by exact_mod_cast b.isLt
    cases z <;> simp only [Bool.toNat_false, Bool.toNat_true, hlw] at hb ⊢ <;>
      push_cast at hb ⊢ <;> constructor <;> nlinarith
  · rw [ThetaLift.gridEntry_inr_inr, ← le_sub_iff_add_le, abs_le]
    have hl : ((o + (l : ℕ) : ℕ) : ℤ) < 2 ^ D.e := by
      exact_mod_cast lt_of_lt_of_le (Nat.add_lt_add_left l.isLt o) hj
    have hb : ((b : ℕ) : ℤ) < (5 * 3 ^ D.e' - z.toNat : ℕ) := by exact_mod_cast b.isLt
    have ht1 : (1 : ℕ) ≤ 5 * 3 ^ D.e' := by
      have := Nat.one_le_pow D.e' 3 (by norm_num); omega
    cases z <;> simp only [Bool.toNat_false, Bool.toNat_true, hlw, Nat.sub_zero] at hb ⊢
    · push_cast at hl hb ⊢; constructor <;> nlinarith
    · rw [Nat.cast_sub ht1] at hb ⊢; push_cast at hl hb ⊢; constructor <;> nlinarith

/-- For `i ≤ 2 ^ D.e` and `o + j ≤ 2 ^ D.e`, every entry of the doubled parameter at the node
`(i, j)` with offset `o` has absolute value at most `20 * D.b`. -/
theorem abs_gridParam_le (z : Bool) {o i j : ℕ} (hi : i ≤ 2 ^ D.e) (hj : o + j ≤ 2 ^ D.e)
    (τ : InfinitePlace E) (a : D.GridIndex z i j) :
    |D.gridParam z o i j τ a| ≤ (20 * D.b : ℕ) := by
  set v := P.hostPlaceEquiv (22 * D.e) τ
  have htop : ((10 * D.liftWeight (2 * 2 ^ D.e) v : ℕ) : ℤ) ≤ (20 * D.b : ℕ) := by
    have := D.liftWeight_le_two_mul_b le_rfl v
    exact_mod_cast show 10 * D.liftWeight (2 * 2 ^ D.e) v ≤ 20 * D.b by omega
  have hlow : |(if z = false ∧ Odd (i + j) then (1 : ℤ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  have htri := abs_sub (ThetaLift.gridEntry z (3 ^ D.e' + 1 - 2 ^ D.e) (D.cutoffWeight v)
    (((3 : ℕ) ^ D.e') ^ 8) (2 ^ D.e) (5 * 3 ^ D.e') o i j a)
    (if z = false ∧ Odd (i + j) then (1 : ℤ) else 0)
  rw [gridParam_def, ThetaLift.gridParam_apply]
  linarith [D.abs_gridEntry_add_one_le z hi hj v a]

/-! ### Corresponding parameters along a step -/

/-- The weight `D.gridWeight c l r` at the infinite place `τ` is
`-(κ + (2 l + 3) g) + ⌊r / 2⌋` (`c` true) or `-(κ + (2 l + 3) g) + ⌈r / 2⌉` (`c` false), with
`κ = D.cutoffWeight` at `τ` and the half-gap `g = (3 ^ D.e') ^ 8`. -/
theorem gridWeight_eq_neg_add (c : Bool) (l r : ℕ) (τ : InfinitePlace E) :
    D.gridWeight c l r τ = -((D.cutoffWeight (P.hostPlaceEquiv _ τ) : ℤ) +
      (2 * (l : ℤ) + 3) * (((3 : ℕ) ^ D.e') ^ 8 : ℕ)) + ((r + (!c).toNat) / 2 : ℕ) := by
  rw [gridWeight_def, liftWeight_eq_cutoffWeight_add]
  push_cast
  ring

/-- In the enlarged grid the ranks are even, so `D.gridWeight (!z) l` at the rank of any node
`(a, b)` of the grid `z` uses the floor `⌊N / 2⌋` for both values of `z`. -/
private theorem gridWeight_not_card_gridIndex (z : Bool) (l a b : ℕ) (τ : InfinitePlace E) :
    D.gridWeight (!z) l (Fintype.card (D.GridIndex z a b)) τ =
      -((D.cutoffWeight (P.hostPlaceEquiv _ τ) : ℤ) + (2 * (l : ℤ) + 3) *
        (((3 : ℕ) ^ D.e') ^ 8 : ℕ)) + (Fintype.card (D.GridIndex z a b) / 2 : ℕ) := by
  rw [gridWeight_eq_neg_add]
  cases z
  · simp only [Bool.not_not, Bool.toNat_false, Nat.add_zero]
  · simp only [Bool.not_not, Bool.toNat_true,
      Nat.succ_div_of_not_dvd (D.even_card_gridIndex_true a b).add_one.not_two_dvd_nat]

/-- **The parameters correspond along a step `(i, j) → (i + 1, j)`.** For `i < 2 ^ D.e` and
`j ≤ 2 ^ D.e`, the negated parameters with offset `0` of the nodes `(i, j)` and `(i + 1, j)` of the
grid `z` correspond (`TauCeti.ParamsCorrespond`) for the weights `D.gridWeight z i` of their
ranks. -/
theorem paramsCorrespond_neg_gridParam_succ_left (z : Bool) {i j : ℕ} (hi : i < 2 ^ D.e)
    (hj : j ≤ 2 ^ D.e) :
    ParamsCorrespond (D.gridWeight z i (Fintype.card (D.GridIndex z i j)))
      (D.gridWeight z i (Fintype.card (D.GridIndex z (i + 1) j)))
      (fun τ ↦ -D.gridParam z 0 i j τ) (fun τ ↦ -D.gridParam z 0 (i + 1) j τ)
      (D.gridSign z 0 i j) (D.gridSign z 0 (i + 1) j) := by
  refine (paramsCorrespond_iff ..).2 fun τ ↦ ?_
  obtain ⟨htg, hk, hk₀⟩ := D.blockRule_hyps (D.cutoffWeight (P.hostPlaceEquiv _ τ))
  have h3 : Odd ((3 : ℕ) ^ D.e') := Odd.pow (by decide)
  have h := ThetaLift.isBlockRule_neg_gridParam_succ_left (enlarged := z) (o := 0) (j := j)
    (κ := D.cutoffWeight (P.hostPlaceEquiv _ τ)) (g := ((3 : ℕ) ^ D.e') ^ 8)
    (gap := 500 * (Fintype.card (D.GridIndex z i j) +
      Fintype.card (D.GridIndex z (i + 1) j)) ^ 3)
    ((by decide : Odd 5).mul h3) htg hk hk₀
    (by rw [D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow]; exact h3) hi Even.zero
    (by rwa [Nat.zero_add])
    (D.five_hundred_mul_card_gridIndex_add_pow_three_le hi.le hj hi hj)
  -- in the enlarged grid the ranks are even, so both roundings of half the rank agree
  have hw (a : ℕ) : D.gridWeight z i (Fintype.card (D.GridIndex z a j)) τ =
      -((D.cutoffWeight (P.hostPlaceEquiv _ τ) : ℤ) + (2 * (i : ℤ) + 3) *
        (((3 : ℕ) ^ D.e') ^ 8 : ℕ)) + ((Fintype.card (D.GridIndex z a j) + 1) / 2 : ℕ) := by
    rw [gridWeight_eq_neg_add]
    cases z
    · simp only [Bool.not_false, Bool.toNat_true]
    · simp only [Bool.not_true, Bool.toNat_false, Nat.add_zero,
        Nat.succ_div_of_not_dvd (D.even_card_gridIndex_true a j).add_one.not_two_dvd_nat]
  simpa only [hw, gridParam_def] using h

/-- **The parameters correspond along a step `(i, j) → (i, j + 1)`.** For `i ≤ 2 ^ D.e`,
`o + j < 2 ^ D.e`, and `o` even or `i = 0`, the parameters with offset `o` of the nodes `(i, j)` and
`(i, j + 1)` of the grid `z` correspond (`TauCeti.ParamsCorrespond`) for the weights
`D.gridWeight (!z) (o + j)` of their ranks. This covers the steps of the grids (`o = 0`) and of the
triangles (`i = 0`). -/
theorem paramsCorrespond_gridParam_succ_right (z : Bool) {o i j : ℕ} (hi : i ≤ 2 ^ D.e)
    (hj : o + j < 2 ^ D.e) (hoi : Even o ∨ i = 0) :
    ParamsCorrespond (D.gridWeight (!z) (o + j) (Fintype.card (D.GridIndex z i j)))
      (D.gridWeight (!z) (o + j) (Fintype.card (D.GridIndex z i (j + 1))))
      (D.gridParam z o i j) (D.gridParam z o i (j + 1))
      (D.gridSign z o i j) (D.gridSign z o i (j + 1)) := by
  refine (paramsCorrespond_iff ..).2 fun τ ↦ ?_
  obtain ⟨htg, hk, hk₀⟩ := D.blockRule_hyps (D.cutoffWeight (P.hostPlaceEquiv _ τ))
  have h3 : Odd ((3 : ℕ) ^ D.e') := Odd.pow (by decide)
  have hj' : j < 2 ^ D.e := (Nat.le_add_left j o).trans_lt hj
  have h := ThetaLift.isBlockRule_gridParam_succ_right (enlarged := z) (o := o) (i := i) (j := j)
    (κ := D.cutoffWeight (P.hostPlaceEquiv _ τ)) (g := ((3 : ℕ) ^ D.e') ^ 8)
    (gap := 500 * (Fintype.card (D.GridIndex z i j) +
      Fintype.card (D.GridIndex z i (j + 1))) ^ 3)
    ((by decide : Odd 5).mul h3) htg hk hk₀
    (by rw [D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow]; exact h3) hi hj hoi
    (D.five_hundred_mul_card_gridIndex_add_pow_three_le hi hj'.le hi hj')
  simpa only [D.gridWeight_not_card_gridIndex z (o + j) i, gridParam_def] using h

/-- **The parameters correspond along a left pair.** For `i + j < 2 ^ D.e`, the negated doubled
parameters of the nodes `(i + 1, j)` and `(i, j + 1)` of the triangle `z` correspond
(`TauCeti.ParamsCorrespond`) for the left-pair weights `N - gridWeight (!z) i N`. -/
theorem paramsCorrespond_leftPair (z : Bool) {i j : ℕ} (hij : i + j < 2 ^ D.e) :
    ParamsCorrespond
      (fun τ ↦ (Fintype.card (D.GridIndex z 0 j) : ℤ) -
        D.gridWeight (!z) i (Fintype.card (D.GridIndex z 0 j)) τ)
      (fun τ ↦ (Fintype.card (D.GridIndex z 0 (j + 1)) : ℤ) -
        D.gridWeight (!z) i (Fintype.card (D.GridIndex z 0 (j + 1))) τ)
      (fun τ ↦ -D.gridParam z (i + 1) 0 j τ) (fun τ ↦ -D.gridParam z i 0 (j + 1) τ)
      (D.gridSign z (i + 1) 0 j) (D.gridSign z i 0 (j + 1)) := by
  refine (paramsCorrespond_iff ..).2 fun τ ↦ ?_
  obtain ⟨htg, hk, hk₀⟩ := D.blockRule_hyps (D.cutoffWeight (P.hostPlaceEquiv _ τ))
  have h3 : Odd ((3 : ℕ) ^ D.e') := Odd.pow (by decide)
  have hj : j < 2 ^ D.e := (Nat.le_add_left j i).trans_lt hij
  have h := ThetaLift.isBlockRule_neg_gridParam_insert_first (enlarged := z)
    (k := 3 ^ D.e' + 1 - 2 ^ D.e) (o := i) (j := j)
    (κ := D.cutoffWeight (P.hostPlaceEquiv _ τ)) (g := ((3 : ℕ) ^ D.e') ^ 8)
    (gap := 500 * (Fintype.card (D.GridIndex z 0 j) +
      Fintype.card (D.GridIndex z 0 (j + 1))) ^ 3)
    ((by decide : Odd 5).mul h3) htg hk hk₀
    (by rw [D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow]; exact h3) hij
    (D.five_hundred_mul_card_gridIndex_add_pow_three_le (Nat.zero_le _) hj.le (Nat.zero_le _) hj)
  simpa only [D.gridWeight_not_card_gridIndex z i 0, gridParam_def] using h

/-! ### Weights of the characters of a step -/

variable [IsCMField (P.hostField (22 * D.e))]

local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))))

/-- The candidate tame part of the grid characters `D.gridChar υ ξ c l r` on a finite set `S` of
places: the residue characters `ω ^ (l + 1)`, times those of `ξ ^ (l + 1)` if `c` is true, each
extended by `1` to `S`. It does not depend on the rank `r`. It is the tame part of
`D.gridChar υ ξ c l r` when `υ` has trivial tame part and `S` contains the auxiliary places and, if
`c` is true, the modulus of `ξ` (`hasWeightTamePart_gridChar_of_weight`). -/
def gridTamePart {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (c : Bool) (l : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 E))) :
    (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle :=
  CMType.extendTamePart (S := S)
      (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ (l + 1)) *
    bif c then CMType.extendTamePart (S := S) (ξ.toTameCharacter ^ (l + 1)).residueCharacter
    else 1

/-- Unfolding lemma for `gridTamePart`. -/
theorem gridTamePart_def {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (c : Bool) (l : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 E))) :
    D.gridTamePart ξ c l S = CMType.extendTamePart (S := S)
        (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ (l + 1)) *
      bif c then CMType.extendTamePart (S := S) (ξ.toTameCharacter ^ (l + 1)).residueCharacter
      else 1 :=
  (rfl)

/-- On every finite set `S` of places, `D.gridTamePart ξ true l S` agrees with
`D.chainTamePart ξ (l + 1)`. -/
theorem gridTamePart_eq_chainTamePart (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) (l : ℕ)
    {S : Finset (HeightOneSpectrum (𝓞 E))} (v : S) :
    D.gridTamePart ξ true l S v = D.chainTamePart ξ (l + 1) v.val := by
  rw [gridTamePart_def, Bool.cond_true, Pi.mul_apply, chainTamePart_def]
  congr 1
  · by_cases hv : v.val ∈ D.auxiliaryPrimePlaces
    · rw [CMType.extendTamePart_of_mem v hv]
    · rw [CMType.extendTamePart_of_notMem v hv, D.completedAuxiliaryResidueChar_of_notMem hv,
        one_pow]
  · by_cases hv : v.val ∈ ξ.modulus
    · rw [CMType.extendTamePart_of_mem v hv, ← NormOneTameCharacter.residueCharacterAt_of_mem _ hv,
        NormOneTameCharacter.residueCharacterAt_pow]
    · rw [CMType.extendTamePart_of_notMem v hv,
        NormOneTameCharacter.residueCharacterAt_of_notMem _ hv, one_pow]

/-- **The weight of a grid character, for `υ` of arbitrary weight.** If `υ` has weight `e` and
trivial tame part, then on any finite set `S` of places containing the auxiliary places and, if `c`
is true, the modulus of `ξ`, the grid character `D.gridChar υ ξ c l r` has weight
`⌊r / 2⌋ e - (w₀ + (l + 1) Δ e)` (`c` true) or `⌈r / 2⌉ e - (w₀ + (l + 1) Δ e)` (`c` false), with
`w₀ = D.initialLiftWeight` and `Δ = 2 (3 ^ D.e') ^ 8`, and tame part `D.gridTamePart ξ c l S`. -/
theorem hasWeightTamePart_gridChar_of_weight {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    {e : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e 1 υ)
    (c : Bool) (l r : ℕ) {S : Finset (HeightOneSpectrum (𝓞 E))}
    (hauxS : D.auxiliaryPrimePlaces ⊆ S) (hξS : c = true → ξ.modulus ⊆ S) :
    (P.hostCMType (22 * D.e)).HasWeightTamePart
      (fun τ ↦ ((r + (!c).toNat) / 2 : ℕ) * e τ -
        ((D.initialLiftWeight (P.hostPlaceEquiv _ τ) : ℤ) +
          (2 * (l + 1) * ((3 : ℕ) ^ D.e') ^ 8 : ℕ) * e τ))
      (D.gridTamePart ξ c l S) (D.gridChar υ ξ c l r) := by
  have h₁ := (D.hasWeightTamePart_untwistedLiftChar_of_weight hυ (l + 1)).extendTamePart hauxS
  have h₂ : (P.hostCMType (22 * D.e)).HasWeightTamePart 0
      (bif c then CMType.extendTamePart (S := S) (ξ.toTameCharacter ^ (l + 1)).residueCharacter
        else 1)
      (bif c then (ξ.toTameCharacter ^ (l + 1)).toContinuousMonoidHom else 1) := by
    cases c
    · exact CMType.hasWeightTamePart_one
    · exact (NormOneTameCharacter.hasWeightTamePart _ _).extendTamePart (hξS rfl)
  have h₃ := (hυ.extendTamePart hauxS).pow ((r + (!c).toNat) / 2)
  rw [CMType.extendTamePart_one, one_pow] at h₃
  convert (h₁.mul h₂).mul h₃ using 1
  · funext τ
    simp
    ring
  · simp [gridTamePart_def]
  · exact D.gridChar_def υ ξ c l r

/-- **The weight of a grid character.** If `υ` has weight one and trivial tame part, then on any
finite set `S` of places containing the auxiliary places and, if `c` is true, the modulus of `ξ`,
the grid character `D.gridChar υ ξ c l r` has weight `D.gridWeight c l r` and tame part
`D.gridTamePart ξ c l S`. -/
theorem hasWeightTamePart_gridChar {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ)
    (c : Bool) (l r : ℕ) {S : Finset (HeightOneSpectrum (𝓞 E))}
    (hauxS : D.auxiliaryPrimePlaces ⊆ S) (hξS : c = true → ξ.modulus ⊆ S) :
    (P.hostCMType (22 * D.e)).HasWeightTamePart (D.gridWeight c l r) (D.gridTamePart ξ c l S)
      (D.gridChar υ ξ c l r) := by
  convert D.hasWeightTamePart_gridChar_of_weight ξ hυ c l r hauxS hξS using 1
  funext τ
  simp [gridWeight_def, liftWeight_def]

end TauCeti.OneSidedBound.AdmissibleData
