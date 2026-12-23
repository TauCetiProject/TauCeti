/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Combinatorics.Young.Abacus.Basic
import Mathlib.Tactic.Linarith

/-!
# Residue counts, weights and cores of Young diagrams

The residue of the cell `(i, j)` of a Young diagram modulo `p` is the image of its content
`j - i` in `ZMod p`, and `YoungDiagram.residueCount p μ k` counts the cells of `μ` of
residue `k`. In characteristic `p` the central character of a Specht module depends only on
these counts, which is how they enter the block theory of symmetric groups. This file shows
that they are determined by, and determine, the `p`-core and the size.

The bridge is the abacus. With `r` beads covering the rows of `μ`, row `j` of `μ`
contributes the cells of contents `-j, …, μⱼ - 1 - j`. Telescoping along the row, its
contribution to `c(k) - c(k + 1)` only depends on the two ends of the row, and the end
`μⱼ - 1 - j` is the bead `μⱼ + r - 1 - j` shifted by `r`. Summing over the rows, the number of
beads on runner `i` minus the number for the empty diagram is `c(i - r) - c(i - r + 1)`.
For `p ∣ r` this reads `aᵢ - r / p = c(i) - c(i + 1)`.

Two diagrams with the same runner counts therefore have residue counts differing by a constant,
and comparing sizes identifies the constant. As the core keeps the runner counts, the residue
counts of `μ` are those of its core plus the `p`-**weight** `YoungDiagram.weight p μ`, the number
of rim hooks of size `p` removed on the way.

## Main definitions

* `YoungDiagram.residueCount`: the number of cells of each residue modulo `p`.
* `YoungDiagram.weight`: the number of rim hooks of size `p` removed to reach the `p`-core.

## Main results

* `YoungDiagram.card_runnerLevels_sub_card_runnerLevels_bot`,
  `YoungDiagram.card_runnerLevels_sub_div`: runner counts as differences of residue counts.
* `YoungDiagram.RemovesHook.residueCount_eq_add_one`: removing a rim hook of size `p` removes
  one cell of each residue.
* `YoungDiagram.card_eq_card_core_add_mul_weight`,
  `YoungDiagram.residueCount_eq_residueCount_core_add_weight`: size and residue counts of a
  diagram through its core and weight.
* `YoungDiagram.residueCount_eq_iff`: two diagrams have the same residue counts exactly when
  they have the same `p`-core and the same size.
* `YoungDiagram.exists_core_eq_and_card_eq_iff`: the `p`-cores of the diagrams of size `n` are
  the `p`-cores `κ` with `|κ| ≤ n` and `p ∣ n - |κ|`.

## References

* G. James and A. Kerber, *The Representation Theory of the Symmetric Group*, §2.7, for the
  abacus of beads and runners and the `p`-cores.
-/

public section

namespace YoungDiagram

open Finset Relation

variable {μ ν κ : YoungDiagram} {p r n : ℕ}

/-! ### Residue counts -/

/-- The number of cells of `μ` whose content `j - i` is congruent to `k` modulo `p`.
For `p = 0` it counts the cells of content `k`. -/
def residueCount (p : ℕ) (μ : YoungDiagram) (k : ZMod p) : ℕ :=
  #{c ∈ μ.cells | (cellContent c : ZMod p) = k}

theorem residueCount_def (p : ℕ) (μ : YoungDiagram) (k : ZMod p) :
    μ.residueCount p k = #{c ∈ μ.cells | (cellContent c : ZMod p) = k} := (rfl)

/-- The empty diagram has no cells of any residue. -/
@[simp] theorem residueCount_bot (p : ℕ) (k : ZMod p) :
    (⊥ : YoungDiagram).residueCount p k = 0 := by
  simp [residueCount_def]

/-- For `0 < p`, the residue counts add up to the number of cells. -/
theorem sum_residueCount [NeZero p] (μ : YoungDiagram) :
    ∑ k : ZMod p, μ.residueCount p k = μ.card :=
  (card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _).symm

/-- Telescoping along each row: the cells of row `j` contribute to `c(k) - c(k + 1)` only
through the content `μⱼ - (j + 1)` of the last cell and the content `-(j + 1)` just before
the first cell. -/
private theorem residueCount_sub_residueCount_add_one (hμ : μ.colLen 0 ≤ r) (k : ZMod p) :
    (μ.residueCount p k : ℤ) - μ.residueCount p (k + 1) =
      ∑ j ∈ range r, ((if (μ.rowLen j - (j + 1) : ZMod p) = k then 1 else 0) -
        if (-(j + 1) : ZMod p) = k then 1 else 0) := by
  simp only [residueCount_def, natCast_card_filter, ← sum_sub_distrib, sum_cells_eq_sum_range μ hμ]
  refine sum_congr rfl fun j _ ↦ ?_
  have h := sum_range_sub
    (fun m : ℕ ↦ if ((m : ZMod p) - (j + 1) : ZMod p) = k then (1 : ℤ) else 0) (μ.rowLen j)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub, Nat.cast_zero, zero_sub] at h
  rw [← h]
  refine sum_congr rfl fun m _ ↦ ?_
  simp only [cellContent_mk, Int.cast_sub, Int.cast_natCast, ← sub_sub, sub_eq_iff_eq_add]

/-- Reading the last contents of the rows on the abacus: `μⱼ - (j + 1)` is the bead of row `j`
shifted down by `r`. -/
private theorem sum_range_ite_rowLen_eq_card_filter_betaSet (μ : YoungDiagram) (r : ℕ)
    (k : ZMod p) :
    ∑ j ∈ range r, (if (μ.rowLen j - (j + 1) : ZMod p) = k then (1 : ℤ) else 0) =
      #{x ∈ μ.betaSet r | ((x : ℕ) : ZMod p) = k + r} := by
  rw [natCast_card_filter, betaSet_def,
    sum_image fun _ _ _ _ h ↦ (μ.strictAnti_betaNumber r).injective h,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ ↦ ?_
  have hj : ((r - 1 - j : ℕ) : ZMod p) = r - (j + 1) := by
    rw [eq_sub_iff_add_eq]
    simpa only [Nat.cast_add, Nat.cast_one] using
      congrArg (Nat.cast : ℕ → ZMod p) (by omega : r - 1 - (j : ℕ) + (j + 1) = r)
  have hshift : (μ.rowLen j : ZMod p) + (r - (j + 1)) - r = μ.rowLen j - (j + 1) := by
    rw [add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg]
  rw [betaNumber_def, Nat.cast_add, hj]
  exact if_congr (by rw [← sub_eq_iff_eq_add, hshift]) rfl rfl

/-- **Runner counts through residue counts.** If `r` covers the rows of `μ`, the number of
beads of `μ` on runner `i` of the `p`-abacus with `r` beads, minus the number for the empty
diagram, is `c(i - r) - c(i - r + 1)`, where `c` counts the cells of `μ` by residue. -/
theorem card_runnerLevels_sub_card_runnerLevels_bot (hμ : μ.colLen 0 ≤ r) (i : Fin p) :
    ((μ.runnerLevels r i).card : ℤ) - ((⊥ : YoungDiagram).runnerLevels r i).card =
      μ.residueCount p ((i : ℕ) - r) - μ.residueCount p ((i : ℕ) - r + 1) := by
  have hrunner (ν : YoungDiagram) : (ν.runnerLevels r i).card =
      #{x ∈ ν.betaSet r | ((x : ℕ) : ZMod p) = ((i : ℕ) - r : ZMod p) + r} := by
    rw [card_runnerLevels, sub_add_cancel]
    congr 1
    refine filter_congr fun x _ ↦ ?_
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt i.isLt]
  have hbot := sum_range_ite_rowLen_eq_card_filter_betaSet ⊥ r ((i : ℕ) - r : ZMod p)
  simp only [rowLen_bot, Nat.cast_zero, zero_sub] at hbot
  rw [residueCount_sub_residueCount_add_one hμ, sum_sub_distrib,
    sum_range_ite_rowLen_eq_card_filter_betaSet, hbot, hrunner, hrunner]

/-- **Runner counts through residue counts, for `p ∣ r`.** If `r` is a multiple of `p` covering
the rows of `μ`, runner `i` of the `p`-abacus of `μ` with `r` beads holds
`r / p + c(i) - c(i + 1)` beads, where `c` counts the cells of `μ` by residue. -/
theorem card_runnerLevels_sub_div (hμ : μ.colLen 0 ≤ r) (hpr : p ∣ r) (i : Fin p) :
    ((μ.runnerLevels r i).card : ℤ) - (r / p : ℕ) =
      μ.residueCount p (i : ℕ) - μ.residueCount p ((i : ℕ) + 1) := by
  have hr : (r : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff r p).mpr hpr
  simpa [hr, card_runnerLevels_bot hpr] using card_runnerLevels_sub_card_runnerLevels_bot hμ i

/-- **Equal runner counts.** If two diagrams have the same number of beads on each runner of the
`p`-abacus with `r` beads covering both, then at every residue their residue counts differ by
the same amount, `p` times which is the difference of their sizes. -/
theorem mul_residueCount_sub_residueCount [NeZero p] (hμ : μ.colLen 0 ≤ r)
    (hν : ν.colLen 0 ≤ r)
    (h : ∀ i : Fin p, (μ.runnerLevels r i).card = (ν.runnerLevels r i).card) (k : ZMod p) :
    (p : ℤ) * (μ.residueCount p k - ν.residueCount p k) = μ.card - ν.card := by
  -- the difference is invariant under `k ↦ k + 1`, by the runner formula for both diagrams
  have hstep (k : ZMod p) : (μ.residueCount p (k + 1) : ℤ) - ν.residueCount p (k + 1) =
      μ.residueCount p k - ν.residueCount p k := by
    have hi : (((k + r).val : ℕ) : ZMod p) - r = k := by simp
    have h₁ := card_runnerLevels_sub_card_runnerLevels_bot hμ ⟨(k + r).val, ZMod.val_lt _⟩
    have h₂ := card_runnerLevels_sub_card_runnerLevels_bot hν ⟨(k + r).val, ZMod.val_lt _⟩
    rw [h] at h₁
    simp only [hi] at h₁ h₂
    linarith
  -- hence it is constant
  have hconst (k : ZMod p) : (μ.residueCount p k : ℤ) - ν.residueCount p k =
      μ.residueCount p 0 - ν.residueCount p 0 := by
    rw [← ZMod.natCast_zmod_val k]
    induction k.val with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, hstep, ih]
  -- and the sum over all residues compares the sizes
  have hsum : ∑ k : ZMod p, ((μ.residueCount p k : ℤ) - ν.residueCount p k) =
      μ.card - ν.card := by
    rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, sum_residueCount, sum_residueCount]
  rw [← hsum, sum_congr rfl fun k _ ↦ hconst k, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    hconst k]

/-- **Removing a rim hook of size `p` removes one cell of each residue modulo `p`.** -/
theorem RemovesHook.residueCount_eq_add_one (h : RemovesHook p μ ν) (k : ZMod p) :
    μ.residueCount p k = ν.residueCount p k + 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact absurd h not_removesHook_zero
  have : NeZero p := ⟨hp.ne'⟩
  have hmul := mul_residueCount_sub_residueCount le_rfl (colLen_le_of_le h.isRimHook.le 0)
    (h.card_runnerLevels_eq le_rfl) k
  rw [h.card_eq, Nat.cast_add, add_sub_cancel_left] at hmul
  have hd : (μ.residueCount p k : ℤ) - ν.residueCount p k = 1 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne') (hmul.trans (mul_one _).symm)
  omega

/-! ### The weight -/

/-- The `p`-**weight** of `μ`: the number of rim hooks of size `p` removed on the way from `μ`
to its `p`-core (see `YoungDiagram.card_eq_card_core_add_mul_weight`). It is zero for
`p = 0`. -/
noncomputable def weight (p : ℕ) (μ : YoungDiagram) : ℕ :=
  (μ.card - (core p μ).card) / p

theorem weight_def (p : ℕ) (μ : YoungDiagram) :
    weight p μ = (μ.card - (core p μ).card) / p := (rfl)

/-- A diagram has `p` times its weight more cells than its `p`-core. -/
theorem card_eq_card_core_add_mul_weight (p : ℕ) (μ : YoungDiagram) :
    μ.card = (core p μ).card + p * weight p μ := by
  -- every removal of a rim hook of size `p` removes `p` cells
  have h : ∀ ν, ReflTransGen (RemovesHook p) μ ν → ∃ w, μ.card = ν.card + p * w := by
    intro ν hν
    induction hν with
    | refl => exact ⟨0, by simp⟩
    | tail _ step ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨w + 1, by rw [hw, step.card_eq, mul_add_one]; omega⟩
  obtain ⟨w, hw⟩ := h _ (isCoreOf_core p μ).reachable
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  rw [weight_def, hw, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hp]

/-- The residue counts of a diagram are those of its `p`-core, raised by the weight. -/
theorem residueCount_eq_residueCount_core_add_weight (p : ℕ) (μ : YoungDiagram) (k : ZMod p) :
    μ.residueCount p k = (core p μ).residueCount p k + weight p μ := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [weight_def]
  have : NeZero p := ⟨hp.ne'⟩
  have hcore := (isCoreOf_core p μ).reachable
  have hmul := mul_residueCount_sub_residueCount le_rfl
    (colLen_le_of_le hcore.le_of_removesHook 0)
    (fun i ↦ (hcore.card_runnerLevels_eq_of_removesHook le_rfl i).symm) k
  rw [card_eq_card_core_add_mul_weight p μ, Nat.cast_add, add_sub_cancel_left,
    Nat.cast_mul] at hmul
  have hd := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne') hmul
  omega

/-! ### Residue counts determine the core -/

/-- The case `0 < p` of `YoungDiagram.residueCount_eq_iff`, through the abacus. -/
private theorem residueCount_eq_iff_of_neZero [NeZero p] :
    μ.residueCount p = ν.residueCount p ↔ core p μ = core p ν ∧ μ.card = ν.card := by
  constructor
  · intro h
    refine ⟨?_, by rw [← sum_residueCount (p := p) μ, ← sum_residueCount (p := p) ν, h]⟩
    -- equal residue counts give equal runner counts on a common abacus
    have hμ : μ.colLen 0 ≤ max (μ.colLen 0) (ν.colLen 0) := le_max_left ..
    have hν : ν.colLen 0 ≤ max (μ.colLen 0) (ν.colLen 0) := le_max_right ..
    refine (core_eq_iff_card_runnerLevels_eq (NeZero.pos p) hμ hν).mpr fun i ↦ ?_
    have h₁ := card_runnerLevels_sub_card_runnerLevels_bot hμ i
    have h₂ := card_runnerLevels_sub_card_runnerLevels_bot hν i
    rw [h] at h₁
    omega
  · rintro ⟨hc, hcard⟩
    -- equal cores and sizes give equal weights
    have hw : weight p μ = weight p ν := by
      have h₁ := card_eq_card_core_add_mul_weight p μ
      have h₂ := card_eq_card_core_add_mul_weight p ν
      rw [hc, hcard] at h₁
      exact Nat.eq_of_mul_eq_mul_left (NeZero.pos p) (by omega)
    funext k
    rw [residueCount_eq_residueCount_core_add_weight p μ,
      residueCount_eq_residueCount_core_add_weight p ν, hc, hw]

/-- The counts of the contents of the cells determine the counts of their residues modulo
every `q`. -/
private theorem residueCount_eq_of_residueCount_zero_eq
    (h : μ.residueCount 0 = ν.residueCount 0) (q : ℕ) : μ.residueCount q = ν.residueCount q := by
  -- count the cells by their residue modulo `0`, then push the residues to `ZMod q`
  have hfib (z : ZMod 0) : #{c ∈ μ.cells | (Int.cast (cellContent c) : ZMod 0) = z} =
      #{c ∈ ν.cells | (Int.cast (cellContent c) : ZMod 0) = z} := by
    simpa only [residueCount_def] using congrFun h z
  have himage : μ.cells.image (fun c ↦ (Int.cast (cellContent c) : ZMod 0)) =
      ν.cells.image (fun c ↦ (Int.cast (cellContent c) : ZMod 0)) := by
    ext z
    rw [mem_image, mem_image, ← filter_nonempty_iff, ← filter_nonempty_iff, ← card_pos,
      ← card_pos, hfib]
  funext k
  have hcast (c : ℕ × ℕ) :
      (cellContent c : ZMod q) = ZMod.cast (Int.cast (cellContent c) : ZMod 0) :=
    (ZMod.cast_intCast (dvd_zero q) _).symm
  simp only [residueCount_def, hcast, card_filter]
  rw [sum_comp (fun z : ZMod 0 ↦ if (ZMod.cast z : ZMod q) = k then 1 else 0),
    sum_comp (fun z : ZMod 0 ↦ if (ZMod.cast z : ZMod q) = k then 1 else 0), himage]
  simp only [hfib]

/-- **Residue counts and cores.** Two diagrams have the same number of cells of each residue
modulo `p` exactly when they have the same `p`-core and the same size. For `p = 0` this says
that the contents of the cells determine the diagram. -/
theorem residueCount_eq_iff :
    μ.residueCount p = ν.residueCount p ↔ core p μ = core p ν ∧ μ.card = ν.card := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · -- modulo `q > |μ| + |ν|` no rim hook of size `q` fits, so both diagrams are `q`-cores
    simp only [core_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ h.1 ▸ rfl⟩
    have : NeZero (μ.card + ν.card + 1) := ⟨by omega⟩
    have hcore (τ : YoungDiagram) (hτ : τ.card ≤ μ.card + ν.card) :
        core (μ.card + ν.card + 1) τ = τ :=
      core_eq_self_iff.mpr fun _ hrem ↦ by have := hrem.card_eq; omega
    have h' := (residueCount_eq_iff_of_neZero (p := μ.card + ν.card + 1)).mp
      (residueCount_eq_of_residueCount_zero_eq h _)
    rwa [hcore μ (by omega), hcore ν (by omega)] at h'
  · have : NeZero p := ⟨hp.ne'⟩
    exact residueCount_eq_iff_of_neZero

/-- **Residue counts and cores at a fixed size.** Two diagrams of the same size have the same
number of cells of each residue modulo `p` exactly when they have the same `p`-core. -/
theorem residueCount_eq_iff_core_eq (h : μ.card = ν.card) :
    μ.residueCount p = ν.residueCount p ↔ core p μ = core p ν := by
  rw [residueCount_eq_iff, and_iff_left h]

/-- **The cores at a given size.** A diagram `κ` is the `p`-core of a diagram with `n` cells
exactly when `κ` is its own `p`-core, `|κ| ≤ n` and `p ∣ n - |κ|`. -/
theorem exists_core_eq_and_card_eq_iff :
    (∃ μ : YoungDiagram, core p μ = κ ∧ μ.card = n) ↔
      core p κ = κ ∧ κ.card ≤ n ∧ p ∣ n - κ.card := by
  constructor
  · rintro ⟨μ, rfl, rfl⟩
    have h := card_eq_card_core_add_mul_weight p μ
    exact ⟨core_core p μ, by omega, weight p μ, by omega⟩
  · rintro ⟨hκ, hle, w, hw⟩
    -- add `w` rim hooks of size `p`, each ending in the first row
    suffices ∀ w : ℕ, ∃ μ, ReflTransGen (RemovesHook p) μ κ ∧ μ.card = κ.card + p * w by
      obtain ⟨μ, hμ, hcard⟩ := this w
      exact ⟨μ, (IsCoreOf.eq_core ⟨hμ, core_eq_self_iff.mp hκ⟩).symm, by omega⟩
    intro w
    induction w with
    | zero => exact ⟨κ, .refl, by simp⟩
    | succ w ih =>
      obtain ⟨μ, hμ, hcard⟩ := ih
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · exact ⟨μ, hμ, by simpa using hcard⟩
      obtain ⟨τ, hτ, -, hτcard, -⟩ := exists_isRimHook_rimHookRows_eq_Icc (ν := μ) (s := p)
        (r := μ.colLen 0 + 1) (j := 0) (by omega) (by omega) fun i _ he ↦ by
          have := μ.rowLen_anti 0 i (Nat.zero_le i)
          simp only [betaNumber_def] at he
          omega
      exact ⟨τ, .head ⟨hτ, hτcard⟩ hμ, by rw [hτcard, hcard, mul_add_one, add_assoc]⟩

end YoungDiagram
