/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Gap
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Parameter
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signs of the theta-lift grid parameters

Let `0 < k`, `k ≤ k / 2 + κ + 2 g`, `t < 2 g` and `o ≤ m`, and let `o = 0` or `i = 0`: the node
`(i, j)` with offset `o` lies on a grid (`o = 0`) or on a triangle (`i = 0`). Write
`κ_a = κ + (2 a + 1) g`. At an entry `y = gridEntry x` of the node, the centres of
`thetaGridCenterSystem k κ g m t enlarged` outside `gridBlocks m o i j` that reverse the sign of
`y` are the down centres `-κ_{l+1}` with `l < a` and `l ∉ [o, o + j)` for a base index `x = n`
with `a = n + 1 - k`, none for an index of a block of the first kind, and the down centres with
`l < o` for an index of a block of the second kind. So the grid signature `gridSign k o` is
`(-1) ^ o` times the sign of the system (`TauCeti.ThetaLift.gridSign_eq_mul_sign`), and the doubled
parameter of the node is the parameter `λ_B` of `gridBlocks m o i j` with the signs `gridSign k o`
and the common sign `(-1) ^ o` (`TauCeti.ThetaLift.isParam_gridSign_gridParam`). Hence it has the
gap `2 g` for these signs (`TauCeti.ThetaLift.hasGap_gridSign_gridParam`).

## Main results

* `TauCeti.ThetaLift.gridSign_eq_mul_sign`: the grid signature is `(-1) ^ o` times the sign of the
  centre system.
* `TauCeti.ThetaLift.isParam_gridSign_gridParam`: the node is `λ_B` with its signs.
* `TauCeti.ThetaLift.hasGap_gridSign_gridParam`: the node has the gap `2 g` for its signs.

## Provenance

`New.Data.entrySign_eq_mul_sign`, `New.Data.gridSigns_eq_mul_sign`, `New.Data.isParam_gridParam`
and `New.Data.hasGap_gridParam` in [`New/UpperBound/Objects/Parameters.lean`][params] of grh-lean
(Apache 2.0, Copyright 2026 Anthropic PBC). There the signs and the parameters depend on admissible
data and an infinite place; here they depend on the numbers `k κ g m t` of main's
`thetaGridCenterSystem`, and the signs are main's `gridSign`. This file covers the sign half of
those results; the proofs, by counting the centres that reverse the sign of an entry, are new.

[params]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Parameters.lean
-/

public section

open Finset TauCeti.DiscreteSeries TauCeti.OneSidedBound

namespace TauCeti.ThetaLift

variable {enlarged : Bool} {k κ g m t o i j : ℕ}

local notation "𝒦" => thetaGridCenterSystem k κ g m t enlarged

/-- The number of `l < a` outside `[o, o + j)`, for `a ≤ m`. -/
private theorem card_filter_lt_not_Ico {a : ℕ} (ha : a ≤ m) :
    #{l : Fin m | (l : ℕ) < a ∧ ¬(o ≤ (l : ℕ) ∧ (l : ℕ) < o + j)} = a - min (a - o) j := by
  have h : ({l : Fin m | (l : ℕ) < a ∧ ¬(o ≤ (l : ℕ) ∧ (l : ℕ) < o + j)} :
      Finset (Fin m)).map Fin.valEmbedding = range a \ Ico o (o + j) := by
    ext n
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_sdiff,
      mem_range, mem_Ico]
    exact ⟨fun ⟨_, hl, h⟩ ↦ h ▸ hl, fun h ↦ ⟨⟨n, by omega⟩, h, rfl⟩⟩
  rw [← card_map, h, card_sdiff, range_eq_Ico, Ico_inter_Ico, Nat.card_Ico, Nat.card_Ico]
  omega

/-- The sign of the system at `y` is `(-1) ^ #S` for the set `S` of centres outside `B` that
reverse the sign of `y`. -/
private theorem sign_eq_neg_one_pow {B : Finset (Fin m ⊕ Fin m)} {y : ℤ}
    (S : Finset (Fin m ⊕ Fin m)) (hS : ∀ c, c ∈ S ↔ c ∉ B ∧ (𝒦).Flips c y) :
    (𝒦).sign B y = (-1) ^ #S := by
  rw [CenterSystem.sign_def]
  congr 2
  ext c
  rw [hS, mem_filter, mem_compl]

/-- For `b ≤ a`, `(-1) ^ o * (-1) ^ (a - b)` is `-1` exactly when `o + a + b` is odd. -/
private theorem neg_one_pow_add_sub {o a b : ℕ} (hb : b ≤ a) :
    ((-1 : ℤˣ) ^ o * (-1) ^ (a - b)) = if Odd (o + a + b) then -1 else 1 := by
  rw [← pow_add]
  split_ifs with h
  · exact Odd.neg_one_pow (Nat.odd_iff.2 (by have := Nat.odd_iff.1 h; omega))
  · exact Even.neg_one_pow (Nat.even_iff.2 (by have := Nat.not_odd_iff.1 h; omega))

/-- On the initial row `n + 1 < k` the doubled target parameter is small:
`|2 ς_n| + 1 ≤ 2 κ + 4 g`. -/
private theorem abs_two_mul_targetParameter_of_succ_lt (hk : k ≤ k / 2 + κ + 2 * g) {n : ℕ}
    (hn : n + 1 < k) : |2 * targetParameter k κ g n| + 1 ≤ 2 * κ + 4 * g := by
  rw [targetParameter_of_succ_lt _ _ hn]
  -- `k / 2` is `q` with `2 q ≤ k ≤ 2 q + 1`, and `n + 1 < k`
  generalize hq : k / 2 = q at hk ⊢
  have : 2 * q ≤ k ∧ k ≤ 2 * q + 1 := by omega
  have : (n : ℤ) + 1 < k := by exact_mod_cast hn
  rw [← le_sub_iff_add_le, abs_le]
  constructor <;> omega

/-- An up centre `κ_{l+1}` reverses no base entry: no base entry lies above `2 κ_1`. -/
private theorem not_flips_inl_base (hg : 0 < g) (hk : k ≤ k / 2 + κ + 2 * g) (l : Fin m)
    (n : Fin (k - 1 + m + enlarged.toNat)) :
    ¬(𝒦).Flips (.inl l) (2 * targetParameter k κ g n + enlarged.toNat) := by
  rw [(𝒦).flips_iff_of_kind_eq_up (thetaGridCenterSystem_kind_inl l),
    thetaGridCenterSystem_center_inl, not_lt]
  have he := Bool.toNat_le enlarged
  have hl : (3 : ℤ) * g ≤ (2 * (l : ℤ) + 3) * g := by nlinarith
  by_cases hn : (n : ℕ) + 1 < k
  · -- on the initial row the entry is at most `2 κ + 4 g`
    have h := abs_two_mul_targetParameter_of_succ_lt hk hn
    nlinarith [le_abs_self (2 * targetParameter k κ g n)]
  · rw [targetParameter_of_le_succ _ _ (by omega)]
    nlinarith

/-- A down centre `-κ_{l+1}` reverses the base entry with number `n` exactly when
`l < n + 1 - k`. -/
private theorem flips_inr_base_iff (hg : 0 < g) (hk : k ≤ k / 2 + κ + 2 * g) (l : Fin m)
    (n : Fin (k - 1 + m + enlarged.toNat)) :
    (𝒦).Flips (.inr l) (2 * targetParameter k κ g n + enlarged.toNat) ↔
      (l : ℕ) < (n : ℕ) + 1 - k := by
  rw [(𝒦).flips_iff_of_kind_eq_down (thetaGridCenterSystem_kind_inr l),
    thetaGridCenterSystem_center_inr]
  have he := Bool.toNat_le enlarged
  have hl : (3 : ℤ) * g ≤ (2 * (l : ℤ) + 3) * g := by nlinarith
  by_cases hn : (n : ℕ) + 1 < k
  · have h0 : (n : ℕ) + 1 - k = 0 := by omega
    rw [h0]
    simp only [Nat.not_lt_zero, iff_false, not_lt]
    -- on the initial row the entry is at least `-(2 κ + 4 g)`
    have h := abs_two_mul_targetParameter_of_succ_lt hk hn
    nlinarith [neg_abs_le (2 * targetParameter k κ g n)]
  · rw [targetParameter_of_le_succ _ _ (by omega)]
    have ha : (((n : ℕ) + 1 - k : ℕ) : ℤ) = (n : ℤ) + 1 - k := by omega
    constructor
    · intro h
      by_contra hla
      have hla' : (((n : ℕ) + 1 - k : ℕ) : ℤ) ≤ l := by exact_mod_cast not_lt.1 hla
      nlinarith [hla']
    · intro hla
      have hla' : (l : ℤ) + 1 ≤ (((n : ℕ) + 1 - k : ℕ) : ℤ) := by exact_mod_cast hla
      nlinarith [hla']

/-- No centre outside `B` reverses an entry of a block of the first kind: the up centres
`κ_{l+1}` with `l ≥ i` lie above it, and the down centres below it. -/
private theorem not_flips_upBlock (htg : t < 2 * g) {l' : Fin i} {c : Fin m ⊕ Fin m}
    (hc : c ∉ gridBlocks m 0 i j) (b : Fin (t + enlarged.toNat)) :
    ¬(𝒦).Flips c (2 * ((κ : ℤ) + (2 * (l' : ℤ) + 3) * g) + (t + enlarged.toNat : ℕ) - 1 -
      2 * (b : ℤ)) := by
  have he := Bool.toNat_le enlarged
  have hb : (b : ℤ) < t + enlarged.toNat := by exact_mod_cast b.isLt
  have htg' : (t : ℤ) < 2 * g := by exact_mod_cast htg
  rcases c with l | l
  · rw [inl_mem_gridBlocks, not_lt] at hc
    have hll : (l' : ℤ) + 1 ≤ l := by have := l'.isLt; omega
    rw [(𝒦).flips_iff_of_kind_eq_up (thetaGridCenterSystem_kind_inl l),
      thetaGridCenterSystem_center_inl, not_lt]
    push_cast
    nlinarith [hll, hb, htg']
  · rw [(𝒦).flips_iff_of_kind_eq_down (thetaGridCenterSystem_kind_inr l),
      thetaGridCenterSystem_center_inr, not_lt]
    push_cast
    nlinarith [hb, htg', (Nat.cast_nonneg l : (0 : ℤ) ≤ l), (Nat.cast_nonneg l' : (0 : ℤ) ≤ l'),
      (Nat.cast_nonneg b : (0 : ℤ) ≤ b)]

/-- An up centre reverses no entry of a block of the second kind, which lies below `0`. -/
private theorem not_flips_inl_downBlock (htg : t < 2 * g) (l' : Fin j) (l : Fin m)
    (b : Fin (t - enlarged.toNat)) :
    ¬(𝒦).Flips (.inl l) (-2 * ((κ : ℤ) + (2 * ((o + l' : ℕ) : ℤ) + 3) * g) +
      (t - enlarged.toNat : ℕ) - 1 - 2 * (b : ℤ)) := by
  have hte : ((t - enlarged.toNat : ℕ) : ℤ) ≤ t := by exact_mod_cast Nat.sub_le _ _
  have htg' : (t : ℤ) < 2 * g := by exact_mod_cast htg
  rw [(𝒦).flips_iff_of_kind_eq_up (thetaGridCenterSystem_kind_inl l),
    thetaGridCenterSystem_center_inl, not_lt]
  push_cast
  nlinarith [hte, htg', (Nat.cast_nonneg l : (0 : ℤ) ≤ l), (Nat.cast_nonneg l' : (0 : ℤ) ≤ l'),
    (Nat.cast_nonneg o : (0 : ℤ) ≤ o), (Nat.cast_nonneg b : (0 : ℤ) ≤ b)]

/-- A down centre `-κ_{l+1}` other than the centre `-κ_{o+l'+1}` of the block reverses an entry
of the `l'`-th block of the second kind exactly when `l < o + l'`. -/
private theorem flips_inr_downBlock_iff (htg : t < 2 * g) (l' : Fin j) {l : Fin m}
    (hl : (l : ℕ) ≠ o + l') (b : Fin (t - enlarged.toNat)) :
    (𝒦).Flips (.inr l) (-2 * ((κ : ℤ) + (2 * ((o + l' : ℕ) : ℤ) + 3) * g) +
      (t - enlarged.toNat : ℕ) - 1 - 2 * (b : ℤ)) ↔ (l : ℕ) < o + l' := by
  have hb : (b : ℤ) < (t - enlarged.toNat : ℕ) := by exact_mod_cast b.isLt
  have hte : ((t - enlarged.toNat : ℕ) : ℤ) ≤ t := by exact_mod_cast Nat.sub_le _ _
  have htg' : (t : ℤ) < 2 * g := by exact_mod_cast htg
  rw [(𝒦).flips_iff_of_kind_eq_down (thetaGridCenterSystem_kind_inr l),
    thetaGridCenterSystem_center_inr]
  constructor
  · intro h
    by_contra hla
    have hla' : ((o + l' : ℕ) : ℤ) + 1 ≤ l := by omega
    nlinarith [hla', hb, hte, htg', (Nat.cast_nonneg b : (0 : ℤ) ≤ b)]
  · intro hla
    have hla' : (l : ℤ) + 1 ≤ ((o + l' : ℕ) : ℤ) := by omega
    nlinarith [hla', hb, hte, htg', (Nat.cast_nonneg b : (0 : ℤ) ≤ b)]

/-- **The grid signature is the sign of the centre system.** Let `0 < k`,
`k ≤ k / 2 + κ + 2 g`, `t < 2 g`, `o ≤ m`, and `o = 0` or `i = 0`. At every index `x` of the
node `(i, j)` with offset `o`, the grid signature `gridSign k o x` is `(-1) ^ o` times the sign of
`thetaGridCenterSystem k κ g m t enlarged` with the blocks of `gridBlocks m o i j` at the entry
`gridEntry x`. -/
theorem gridSign_eq_mul_sign (htg : t < 2 * g) (hk : k ≤ k / 2 + κ + 2 * g) (hk₀ : 0 < k)
    (ho : o ≤ m) (hoi : o = 0 ∨ i = 0) (x : GridIndex enlarged (k - 1 + m) t i j) :
    gridSign k o x =
      (-1) ^ o * (𝒦).sign (gridBlocks m o i j) (gridEntry enlarged k κ g m t o i j x) := by
  have hg : 0 < g := by omega
  rcases x with n | ⟨l', b⟩ | ⟨l', b⟩
  · -- a base index: the down centres `l < n + 1 - k` outside `[o, o + j)` reverse it
    have ha : (n : ℕ) + 1 - k ≤ m := by have := n.isLt; have := Bool.toNat_le enlarged; omega
    rw [gridSign_inl, gridEntry_inl, sign_eq_neg_one_pow
      (({l : Fin m | (l : ℕ) < n + 1 - k ∧ ¬(o ≤ (l : ℕ) ∧ (l : ℕ) < o + j)} :
        Finset (Fin m)).map Function.Embedding.inr), card_map, card_filter_lt_not_Ico ha,
      neg_one_pow_add_sub (by omega)]
    rintro (l | l)
    · simp [not_flips_inl_base hg hk l n]
    · simp [flips_inr_base_iff hg hk l n, and_comm]
  · -- a block of the first kind: here `o = 0`, and no centre outside `B` reverses it
    obtain rfl : o = 0 := hoi.resolve_right fun h ↦ (h ▸ l').elim0
    rw [gridSign_inr, gridEntry_inr_inl, pow_zero, one_mul, sign_eq_neg_one_pow ∅, card_empty,
      pow_zero]
    intro c
    simp only [notMem_empty, false_iff, not_and]
    exact fun hc ↦ not_flips_upBlock htg hc b
  · -- a block of the second kind: the down centres `l < o` reverse it
    rw [gridSign_inr, gridEntry_inr_inr, sign_eq_neg_one_pow
      (({l : Fin m | (l : ℕ) < o} : Finset (Fin m)).map Function.Embedding.inr), card_map,
      Fin.card_filter_val_lt, min_eq_right (by omega), ← pow_add, ← two_mul, pow_mul]
    · simp
    rintro (l | l)
    · exact iff_of_false (by simp) fun h ↦ not_flips_inl_downBlock htg l' l b h.2
    · have hl' := l'.isLt
      simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.inr_apply,
        Sum.inr.injEq, exists_eq_right, inr_mem_gridBlocks]
      constructor
      · intro hlo
        exact ⟨by omega, (flips_inr_downBlock_iff htg l' (by omega) b).2 (by omega)⟩
      · rintro ⟨hlB, hfl⟩
        by_cases hlo : (l : ℕ) = o + l'
        · exact absurd ⟨by omega, by omega⟩ hlB
        · have := (flips_inr_downBlock_iff htg l' hlo b).1 hfl
          omega

/-- For `0 < k`, `k ≤ k / 2 + κ + 2 g`, `t < 2 g`, `i ≤ m`, `o + j ≤ m`, `o = 0` or `i = 0`, and
`k - 1 + m` odd when `i + j` is odd, the doubled parameter of the node
`(i, j)` with offset `o` is the parameter `λ_B` of `gridBlocks m o i j` with the grid signature
`gridSign k o` and the common sign `(-1) ^ o`. -/
theorem isParam_gridSign_gridParam (htg : t < 2 * g) (hk : k ≤ k / 2 + κ + 2 * g) (hk₀ : 0 < k)
    (hr : Odd (i + j) → Odd (k - 1 + m)) (hi : i ≤ m) (hj : o + j ≤ m) (hoi : o = 0 ∨ i = 0) :
    (𝒦).IsParam (gridBlocks m o i j) ((-1) ^ o) (gridSign k o)
      (gridParam enlarged k κ g m t o i j) :=
  (isParam_gridParam_iff (card_thetaGridCenterSystem_stem (by omega) hk) hr hi hj).2
    (gridSign_eq_mul_sign htg hk hk₀ (by omega) hoi)

/-- For odd `t` and `k - 1 + m`, `0 < k`, `k ≤ k / 2 + κ + 2 g`, `t < 2 g`, `i ≤ m`, `o + j ≤ m`,
and `o = 0` or `i = 0`, the doubled parameter of the node `(i, j)` with offset `o` has the gap
`2 g` for the grid signature: its entries are distinct, have the parity of the rank minus one, and
differ by at least `4 g` where the signs differ. -/
theorem hasGap_gridSign_gridParam (ht : Odd t) (htg : t < 2 * g) (hk : k ≤ k / 2 + κ + 2 * g)
    (hk₀ : 0 < k) (hr : Odd (k - 1 + m)) (hi : i ≤ m) (hj : o + j ≤ m) (hoi : o = 0 ∨ i = 0) :
    HasGap (2 * g) (gridSign (enlarged := enlarged) (r := k - 1 + m) (t := t) (i := i) (j := j)
      k o) (gridParam enlarged k κ g m t o i j) :=
  (isParam_gridSign_gridParam htg hk hk₀ (fun _ ↦ hr) hi hj hoi).hasGap_thetaGridCenterSystem ht
    htg hr hk

end TauCeti.ThetaLift
