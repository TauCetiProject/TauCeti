/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Parameter.Sign

/-!
# The block rule along the steps of the theta-lift grids

Each step of a grid inserts one centre of `thetaGridCenterSystem k κ g m t enlarged`
(`TauCeti.ThetaLift.gridBlocks_succ_left`, `TauCeti.ThetaLift.gridBlocks_succ_right`), and the
doubled parameters of the nodes are the parameters `λ_B` with the grid signature
(`TauCeti.ThetaLift.isParam_gridSign_gridParam`). So along a step `(i, j) → (i, j + 1)` the
parameters at the two ends, and along a step `(i, j) → (i + 1, j)` their negations, satisfy the
block rule `TauCeti.DiscreteSeries.IsBlockRule` for every gap `gap ≤ 2 g`, the gap of every node
(`TauCeti.ThetaLift.hasGap_gridSign_gridParam`). Throughout, `t` and `k - 1 + m`
are odd, `t < 2 g`, `0 < k` and `k ≤ k / 2 + κ + 2 g`:

Write `p(i, j) = gridParam enlarged k κ g m t o i j`. This is `g(i, j)` in the ordinary grid and
`gTilde(i, j)` in the enlarged grid, where the space of the node has the doubled parameter
`-gTilde(i, j)`.

* The step `(i, j) → (i, j + 1)` with offset `o`, for `i ≤ m`, `o + j < m` and `o` even or
  `i = 0`, inserts the down centre `-κ_{o+j+1}`. Then `p(i, j)` and `p(i, j + 1)` satisfy the
  block rule for the weights `⌊N/2⌋ - κ_{o+j+1}`
  (`TauCeti.ThetaLift.isBlockRule_gridParam_succ_right`). In the enlarged grid these are
  `gTilde`, the negated parameters of the spaces.
* The step `(i, j) → (i + 1, j)` with even offset `o`, for `i < m` and `o + j ≤ m`, inserts the
  up centre `κ_{i+1}`. Then `-p(i, j)` and `-p(i + 1, j)` satisfy the block rule for the weights
  `⌈N/2⌉ - κ_{i+1}` (`TauCeti.ThetaLift.isBlockRule_neg_gridParam_succ_left`). In the enlarged
  grid these are `-gTilde`, the parameters of the spaces themselves.
* The left-pair step from `(0, j)` with offset `o + 1` to `(0, j + 1)` with offset `o`, for
  `o + j < m`, inserts the first down centre `-κ_{o+1}` on the negated signature of the smaller
  space; negating gives the block rule for `-p` and the weights `N - (⌊N/2⌋ - κ_{o+1})`
  (`TauCeti.ThetaLift.isBlockRule_neg_gridParam_insert_first`).

Here `N` is the rank of each node and `κ_a = κ + (2 a + 1) g`. For `enlarged = true`, under
these oddness assumptions, the ranks are even, so the weights of the first two steps agree with
`⌈N/2⌉ - κ_{o+j+1}`, resp. `⌊N/2⌋ - κ_{i+1}`, and the enlarged left-pair weight is
`N/2 + κ_{o+1}`; these are the correspondences of the enlarged grid.

## Main results

* `TauCeti.ThetaLift.isBlockRule_gridParam_succ_right`,
  `TauCeti.ThetaLift.isBlockRule_neg_gridParam_succ_left`,
  `TauCeti.ThetaLift.isBlockRule_neg_gridParam_insert_first`: the block rule along the steps.

## Provenance

`New.Data.paramsCorrespond_grid_succ_right`, `New.Data.paramsCorrespond_grid_succ_left` and
`New.Data.paramsCorrespond_neg_gridParam_insert_first` in
[`New/UpperBound/Objects/Parameters.lean`][params] of grh-lean (Apache 2.0, Copyright 2026
Anthropic PBC). There the gap is `500 (N + N') ^ 3`, bounded by the separation through the sizes
of admissible data, and the correspondence is stated at every infinite place; here the gap is any
`gap ≤ 2 g`, the gap of main's `hasGap_gridSign_gridParam`.

[params]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Parameters.lean
-/

public section

open TauCeti.DiscreteSeries TauCeti.OneSidedBound

namespace TauCeti.ThetaLift

variable {enlarged : Bool} {k κ g m t o i j gap : ℕ}

/-- **The block rule along a step `(i, j) → (i, j + 1)`.** For odd `t` and `k - 1 + m`,
`t < 2 g`, `0 < k`, `k ≤ k / 2 + κ + 2 g`, `i ≤ m`, `o + j < m`, and `o` even or `i = 0`, the
doubled parameters of the nodes `(i, j)` and `(i, j + 1)` with offset `o` satisfy the block rule
with the grid signatures, every gap `gap ≤ 2 g`, and the weights `⌊N/2⌋ - κ_{o+j+1}` of the two
nodes. -/
theorem isBlockRule_gridParam_succ_right (ht : Odd t) (htg : t < 2 * g)
    (hk : k ≤ k / 2 + κ + 2 * g) (hk₀ : 0 < k) (hr : Odd (k - 1 + m)) (hi : i ≤ m)
    (hj : o + j < m) (hoi : Even o ∨ i = 0) (hgap : gap ≤ 2 * g) :
    IsBlockRule gap (gridSign k o) (gridSign k o)
      (-((κ : ℤ) + (2 * ((o + j : ℕ) : ℤ) + 3) * g) +
        (Fintype.card (GridIndex enlarged (k - 1 + m) t i j) / 2 : ℕ))
      (-((κ : ℤ) + (2 * ((o + j : ℕ) : ℤ) + 3) * g) +
        (Fintype.card (GridIndex enlarged (k - 1 + m) t i (j + 1)) / 2 : ℕ))
      (gridParam enlarged k κ g m t o i j) (gridParam enlarged k κ g m t o i (j + 1)) := by
  have hl := isParam_gridSign_gridParam (enlarged := enlarged) htg hk hk₀ (fun _ ↦ hr) hi hj.le
    hoi
  have hl' := isParam_gridSign_gridParam (enlarged := enlarged) (j := j + 1) htg hk hk₀
    (fun _ ↦ hr) hi hj hoi
  rw [gridBlocks_succ_right hj] at hl'
  have h := hl.isBlockRule_insert (isSeparated_thetaGridCenterSystem ht htg hr hk)
    (by simp) (thetaGridCenterSystem_kind_inr _) le_rfl hl'
  rw [thetaGridCenterSystem_center_inr] at h
  -- the gap comes from that of each node, which is larger than the separation
  exact { h with toIsValidParams :=
    ⟨(hl.hasGap_thetaGridCenterSystem ht htg hr hk).mono hgap,
      (hl'.hasGap_thetaGridCenterSystem ht htg hr hk).mono hgap⟩ }

/-- **The block rule along a step `(i, j) → (i + 1, j)`.** For odd `t` and `k - 1 + m`,
`t < 2 g`, `0 < k`, `k ≤ k / 2 + κ + 2 g`, `i < m`, `o` even and `o + j ≤ m`, the negated doubled
parameters of the nodes `(i, j)` and `(i + 1, j)` with offset `o` satisfy the block rule with the
grid signatures, every gap `gap ≤ 2 g`, and the weights `⌈N/2⌉ - κ_{i+1}` of the two nodes. -/
theorem isBlockRule_neg_gridParam_succ_left (ht : Odd t) (htg : t < 2 * g)
    (hk : k ≤ k / 2 + κ + 2 * g) (hk₀ : 0 < k) (hr : Odd (k - 1 + m)) (hi : i < m)
    (ho : Even o) (hj : o + j ≤ m) (hgap : gap ≤ 2 * g) :
    IsBlockRule gap (gridSign k o) (gridSign k o)
      (-((κ : ℤ) + (2 * (i : ℤ) + 3) * g) +
        ((Fintype.card (GridIndex enlarged (k - 1 + m) t i j) + 1) / 2 : ℕ))
      (-((κ : ℤ) + (2 * (i : ℤ) + 3) * g) +
        ((Fintype.card (GridIndex enlarged (k - 1 + m) t (i + 1) j) + 1) / 2 : ℕ))
      (-gridParam enlarged k κ g m t o i j) (-gridParam enlarged k κ g m t o (i + 1) j) := by
  have hl := isParam_gridSign_gridParam (enlarged := enlarged) (o := o) (j := j) htg hk hk₀
    (fun _ ↦ hr) hi.le hj (.inl ho)
  have hl' := isParam_gridSign_gridParam (enlarged := enlarged) (o := o) (j := j) htg hk hk₀
    (fun _ ↦ hr) hi hj (.inl ho)
  rw [gridBlocks_succ_left hi] at hl'
  have h := hl.isBlockRule_neg_insert (isSeparated_thetaGridCenterSystem ht htg hr hk)
    (by simp) (thetaGridCenterSystem_kind_inl _) le_rfl hl'
  rw [thetaGridCenterSystem_center_inl] at h
  -- the gap comes from that of each node, which is larger than the separation
  exact { h with toIsValidParams :=
    ⟨(hl.hasGap_thetaGridCenterSystem ht htg hr hk).neg.mono hgap,
      (hl'.hasGap_thetaGridCenterSystem ht htg hr hk).neg.mono hgap⟩ }

/-- **The block rule along a left-pair step `(o + 1, 0, j) → (o, 0, j + 1)`.** For odd `t` and
`k - 1 + m`, `t < 2 g`, `0 < k`, `k ≤ k / 2 + κ + 2 g` and `o + j < m`, the negated doubled
parameters of `(0, j)` with offset `o + 1` and `(0, j + 1)` with offset `o` satisfy the block rule
with the grid signatures, every gap `gap ≤ 2 g`, and the weights `N - (⌊N/2⌋ - κ_{o+1})`. -/
theorem isBlockRule_neg_gridParam_insert_first (ht : Odd t) (htg : t < 2 * g)
    (hk : k ≤ k / 2 + κ + 2 * g) (hk₀ : 0 < k) (hr : Odd (k - 1 + m)) (hj : o + j < m)
    (hgap : gap ≤ 2 * g) :
    IsBlockRule gap (gridSign k (o + 1)) (gridSign k o)
      ((Fintype.card (GridIndex enlarged (k - 1 + m) t 0 j) : ℤ) -
        (-((κ : ℤ) + (2 * (o : ℤ) + 3) * g) +
          (Fintype.card (GridIndex enlarged (k - 1 + m) t 0 j) / 2 : ℕ)))
      ((Fintype.card (GridIndex enlarged (k - 1 + m) t 0 (j + 1)) : ℤ) -
        (-((κ : ℤ) + (2 * (o : ℤ) + 3) * g) +
          (Fintype.card (GridIndex enlarged (k - 1 + m) t 0 (j + 1)) / 2 : ℕ)))
      (-gridParam enlarged k κ g m t (o + 1) 0 j) (-gridParam enlarged k κ g m t o 0 (j + 1)) := by
  have hl₀ := isParam_gridSign_gridParam (enlarged := enlarged) (o := o + 1) (i := 0) (j := j) htg
    hk hk₀ (fun _ ↦ hr) (Nat.zero_le m) (by omega) (.inr rfl)
  -- Negating the signs of `(o + 1, 0, j)` aligns its common sign `(-1) ^ (o + 1)` with `(-1) ^ o`.
  have hl : (thetaGridCenterSystem k κ g m t enlarged).IsParam (gridBlocks m (o + 1) 0 j)
      ((-1) ^ o) (-gridSign k (o + 1)) (gridParam enlarged k κ g m t (o + 1) 0 j) :=
    ⟨hl₀.card_eq, hl₀.image_eq, fun x ↦ by
      rw [Pi.neg_apply, hl₀.sign_eq, pow_succ, mul_neg_one, neg_mul, neg_neg]⟩
  have hl' := isParam_gridSign_gridParam (enlarged := enlarged) (o := o) (i := 0) (j := j + 1) htg
    hk hk₀ (fun _ ↦ hr) (Nat.zero_le m) (by omega) (.inr rfl)
  rw [gridBlocks_succ_right_eq_insert_first (Nat.lt_of_le_of_lt (Nat.le_add_right o j) hj)] at hl'
  have h := hl.isBlockRule_insert (isSeparated_thetaGridCenterSystem ht htg hr hk)
    (by simp) (thetaGridCenterSystem_kind_inr _) le_rfl hl'
  rw [thetaGridCenterSystem_center_inr] at h
  have h' : IsBlockRule gap (-gridSign k (o + 1)) (gridSign k o)
      (-((κ : ℤ) + (2 * (o : ℤ) + 3) * g) +
        (Fintype.card (GridIndex enlarged (k - 1 + m) t 0 j) / 2 : ℕ))
      (-((κ : ℤ) + (2 * (o : ℤ) + 3) * g) +
        (Fintype.card (GridIndex enlarged (k - 1 + m) t 0 (j + 1)) / 2 : ℕ))
      (gridParam enlarged k κ g m t (o + 1) 0 j) (gridParam enlarged k κ g m t o 0 (j + 1)) :=
    { h with toIsValidParams :=
      ⟨(hl.hasGap_thetaGridCenterSystem ht htg hr hk).mono hgap,
        (hl'.hasGap_thetaGridCenterSystem ht htg hr hk).mono hgap⟩ }
  simpa only [neg_neg] using h'.neg

end TauCeti.ThetaLift
