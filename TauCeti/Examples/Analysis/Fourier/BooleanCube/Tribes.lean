/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Influence
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The tribes functions

Split the coordinates of the cube into `m` blocks of `w` coordinates each, indexed by `β × κ`
with `Fintype.card β = m` and `Fintype.card κ = w`. The *tribes function*
`tribes : (β × κ → ZMod 2) → ℝ` takes the value `-1` when some block has all its entries equal
to `1`, and the value `1` otherwise. With `p = 2⁻ʷ` the probability that a given block is all
ones, `tribes` takes the value `1` on a fraction `(1 - p) ^ m` of the cube. Flipping a coordinate
changes its value exactly when the other entries of that block are all `1` and no other block is
all ones, so every coordinate has the same influence `2 p (1 - p) ^ (m - 1)`.

When `2 m ≤ 2 ^ w ≤ 4 m` and `w ≥ 2`, the variance of `tribes` is at least `16 / 25` and every
influence is at most `5 * variance tribes * log n / n`, where `n = m w` is the dimension of the
cube. The theorem of Kahn, Kalai and Linial, `TauCeti.exists_log_div_le_influence`, gives every
sign-valued `f` a coordinate of influence at least `(1 / 5) * variance f * log n / n`; the tribes
functions show that, up to the constant, this bound cannot be improved. Taking `m = 2 ^ (w - 2)`
gives such a function on a cube of dimension `2 ^ (w - 2) * w` for every `w ≥ 2`.

## Main results

* `TauCeti.Examples.BooleanCube.tribes_ne_tribes_add_single_iff`: when flipping a coordinate
  changes the value of `tribes`.
* `TauCeti.Examples.BooleanCube.dens_tribes_eq_one`, `TauCeti.Examples.BooleanCube.variance_tribes`:
  the fraction of the cube where `tribes = 1`, and the variance of `tribes`.
* `TauCeti.Examples.BooleanCube.influence_tribes`,
  `TauCeti.Examples.BooleanCube.totalInfluence_tribes`: the influences and the total influence.
* `TauCeti.Examples.BooleanCube.influence_tribes_le_five_mul_variance_mul_log_div`: the
  influences of `tribes` are at most `5 * variance tribes * log n / n`.

## References

* M. Ben-Or and N. Linial, *Collective coin flipping, robust voting schemes and minima of
  Banzhaf values*, 26th Annual Symposium on Foundations of Computer Science (1985), where the
  tribes functions are introduced.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), §4.2 (the tribes functions and their influences) and §9.6 (the theorem of
  Kahn, Kalai and Linial, and the tribes functions as the example showing its order is right).
-/

public section

open Finset Real

namespace TauCeti.Examples.BooleanCube

variable {β κ : Type*} [Fintype β] [Fintype κ]

/-- The *tribes function* on the cube with coordinates `β × κ`, made of the blocks `{b} × κ` for
`b : β`: it is `-1` if some block has all its entries equal to `1`, and `1` otherwise. -/
noncomputable def tribes (x : β × κ → ZMod 2) : ℝ :=
  if ∃ b, ∀ j, x (b, j) = 1 then -1 else 1

lemma tribes_apply (x : β × κ → ZMod 2) :
    tribes x = if ∃ b, ∀ j, x (b, j) = 1 then -1 else 1 := (rfl)

@[simp] lemma tribes_eq_neg_one_iff {x : β × κ → ZMod 2} :
    tribes x = -1 ↔ ∃ b, ∀ j, x (b, j) = 1 := by
  rw [tribes_apply]
  split_ifs with h <;> norm_num [h]

@[simp] lemma tribes_eq_one_iff {x : β × κ → ZMod 2} :
    tribes x = 1 ↔ ∀ b, ∃ j, x (b, j) ≠ 1 := by
  rw [tribes_apply]
  split_ifs with h
  · norm_num
    exact h
  · push Not at h
    simpa using h

/-- `tribes` is sign-valued. -/
lemma tribes_eq_one_or_eq_neg_one (x : β × κ → ZMod 2) : tribes x = 1 ∨ tribes x = -1 := by
  rw [tribes_apply]
  split_ifs <;> simp

/-- If `2 m ≤ 2 ^ w ≤ 4 m`, then `m 2⁻ʷ` lies between `1 / 4` and `1 / 2`. -/
private lemma mul_inv_two_pow_mem_Icc (h₁ : 2 ^ Fintype.card κ ≤ 4 * Fintype.card β)
    (h₂ : 2 * Fintype.card β ≤ 2 ^ Fintype.card κ) :
    1 / 4 ≤ (Fintype.card β : ℝ) * (2 ^ Fintype.card κ)⁻¹ ∧
      (Fintype.card β : ℝ) * (2 ^ Fintype.card κ)⁻¹ ≤ 1 / 2 := by
  have hP : (0 : ℝ) < 2 ^ Fintype.card κ := by positivity
  have h₁' : (2 : ℝ) ^ Fintype.card κ ≤ 4 * Fintype.card β := by exact_mod_cast h₁
  have h₂' : 2 * (Fintype.card β : ℝ) ≤ 2 ^ Fintype.card κ := by exact_mod_cast h₂
  rw [← div_eq_mul_inv, le_div_iff₀ hP, div_le_iff₀ hP]
  constructor <;> linarith

variable [DecidableEq β] [DecidableEq κ]

private lemma card_cube :
    Fintype.card (β × κ → ZMod 2) = 2 ^ (Fintype.card β * Fintype.card κ) := by
  simp [ZMod.card]

/-- The number of values of a block that are not all ones is `2 ^ w - 1`. -/
private lemma card_filter_exists_ne_one :
    #({y | ∃ j, y j ≠ 1} : Finset (κ → ZMod 2)) = 2 ^ Fintype.card κ - 1 := by
  have h : ({y | ∃ j, y j ≠ 1} : Finset (κ → ZMod 2)) = univ.erase 1 := by
    ext y
    simp [Function.ne_iff]
  rw [h, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, ZMod.card]

/-- The values of a block whose entries other than `j` are all `1`: there are two of them. -/
private lemma card_filter_forall_ne_eq_one (j : κ) :
    #({y | ∀ j', j' ≠ j → y j' = 1} : Finset (κ → ZMod 2)) = 2 := by
  have h : ({y | ∀ j', j' ≠ j → y j' = 1} : Finset (κ → ZMod 2)) =
      Fintype.piFinset fun j' ↦ if j' = j then univ else {1} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun j' ↦ ?_
    split_ifs with hj <;> simp [hj]
  rw [h, Fintype.card_piFinset]
  simp only [apply_ite card, card_univ, card_singleton, ZMod.card]
  simp [prod_ite_eq']

/-- The number of points of the cube whose block `b` lies in `S b` for every `b`. -/
private lemma card_filter_forall_mem (S : β → Finset (κ → ZMod 2)) :
    #({x | ∀ b, (fun j ↦ x (b, j)) ∈ S b} : Finset (β × κ → ZMod 2)) = ∏ b, #(S b) := by
  rw [← Fintype.card_piFinset]
  exact card_equiv (Equiv.curry β κ (ZMod 2)) fun x ↦ by simp [Fintype.mem_piFinset]; rfl

/-- `tribes` takes the value `1`, meaning that no block is all ones, on a fraction
`(1 - 2⁻ʷ) ^ m` of the cube. -/
theorem dens_tribes_eq_one :
    (({x | tribes x = 1} : Finset (β × κ → ZMod 2)).dens : ℝ) =
      (1 - (2 ^ Fintype.card κ : ℝ)⁻¹) ^ Fintype.card β := by
  have h : ({x | tribes x = 1} : Finset (β × κ → ZMod 2)) =
      ({x | ∀ b, (fun j ↦ x (b, j)) ∈ ({y | ∃ j, y j ≠ 1} : Finset (κ → ZMod 2))} :
        Finset (β × κ → ZMod 2)) := by
    ext x
    simp
  have h1 : 1 ≤ 2 ^ Fintype.card κ := Nat.one_le_two_pow
  rw [nnratCast_dens, h, card_filter_forall_mem, prod_const, card_univ, card_filter_exists_ne_one,
    card_cube, Nat.cast_pow, Nat.cast_sub h1, pow_mul']
  push_cast
  rw [← div_pow, sub_div, div_self (by positivity), one_div]

/-- The variance of `tribes` is `4 B (1 - B)`, where `B = (1 - 2⁻ʷ) ^ m` is the fraction of the
cube on which `tribes = 1`. -/
theorem variance_tribes :
    variance (tribes : (β × κ → ZMod 2) → ℝ) =
      4 * (1 - (2 ^ Fintype.card κ : ℝ)⁻¹) ^ Fintype.card β *
        (1 - (1 - (2 ^ Fintype.card κ : ℝ)⁻¹) ^ Fintype.card β) := by
  rw [variance_eq_four_mul_dens_mul_one_sub tribes_eq_one_or_eq_neg_one]
  have h : ({x | tribes x = -1} : Finset (β × κ → ZMod 2)) =
      ({x | ¬tribes x = 1} : Finset (β × κ → ZMod 2)) := by
    ext x
    rcases tribes_eq_one_or_eq_neg_one x with h | h <;> norm_num [h]
  have hsum := dens_filter_add_dens_filter_not_eq_dens (s := (univ : Finset (β × κ → ZMod 2)))
    fun x ↦ tribes x = 1
  rw [dens_univ] at hsum
  rw [h, ← dens_tribes_eq_one, eq_sub_of_add_eq' (by exact_mod_cast hsum :
    (({x | tribes x = 1} : Finset (β × κ → ZMod 2)).dens : ℝ) +
      ({x | ¬tribes x = 1} : Finset (β × κ → ZMod 2)).dens = 1)]
  ring

/-- If `2 m ≤ 2 ^ w ≤ 4 m`, then `tribes` is nearly balanced: its variance is at least
`16 / 25`. -/
theorem sixteen_div_twentyFive_le_variance_tribes
    (h₁ : 2 ^ Fintype.card κ ≤ 4 * Fintype.card β)
    (h₂ : 2 * Fintype.card β ≤ 2 ^ Fintype.card κ) :
    16 / 25 ≤ variance (tribes : (β × κ → ZMod 2) → ℝ) := by
  obtain ⟨hlo, hhi⟩ := mul_inv_two_pow_mem_Icc (β := β) h₁ h₂
  rw [variance_tribes]
  set m := Fintype.card β
  set t : ℝ := (2 ^ Fintype.card κ)⁻¹
  have ht : 0 ≤ t := by positivity
  have ht₁ : t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  -- Bernoulli's inequality bounds `B = (1 - t) ^ m` below by `1 - m t ≥ 1 / 2`.
  have hB₁ : 1 / 2 ≤ (1 - t) ^ m := by
    have h := one_add_mul_le_pow (a := -t) (by linarith) m
    rw [← sub_eq_add_neg] at h
    linarith
  -- As `B (1 + t) ^ m = (1 - t ^ 2) ^ m ≤ 1` and `(1 + t) ^ m ≥ 1 + m t ≥ 5 / 4`, `B ≤ 4 / 5`.
  have hB₂ : (1 - t) ^ m ≤ 4 / 5 := by
    have h := one_add_mul_le_pow (a := t) (by linarith) m
    have h' : (1 - t) ^ m * (1 + t) ^ m ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    nlinarith [pow_nonneg (sub_nonneg.2 ht₁) m]
  nlinarith

/-- Flipping the coordinate `(b, j)` changes the value of `tribes` exactly when the other entries
of the block `b` are all `1` and no other block has all its entries equal to `1`. -/
theorem tribes_ne_tribes_add_single_iff {x : β × κ → ZMod 2} {b : β} {j : κ} :
    tribes x ≠ tribes (x + Pi.single (b, j) 1) ↔
      (∀ j', j' ≠ j → x (b, j') = 1) ∧ ∀ b', b' ≠ b → ∃ j', x (b', j') ≠ 1 := by
  set y := x + Pi.single (b, j) 1
  -- Some block of `z` is all ones iff the block `b` is, or another block is.
  have hsplit (z : β × κ → ZMod 2) : (∃ b', ∀ j', z (b', j') = 1) ↔
      (∀ j', z (b, j') = 1) ∨ ∃ b', b' ≠ b ∧ ∀ j', z (b', j') = 1 :=
    ⟨fun ⟨b', h⟩ ↦ (eq_or_ne b' b).imp (fun hb : b' = b ↦ hb ▸ h) fun hb ↦ ⟨b', hb, h⟩,
      fun h ↦ h.elim (⟨b, ·⟩) fun ⟨b', _, h⟩ ↦ ⟨b', h⟩⟩
  have hblock (z : β × κ → ZMod 2) :
      (∀ j', z (b, j') = 1) ↔ z (b, j) = 1 ∧ ∀ j', j' ≠ j → z (b, j') = 1 :=
    ⟨fun h ↦ ⟨h j, fun j' _ ↦ h j'⟩,
      fun h j' ↦ (eq_or_ne j' j).elim (fun hj ↦ hj ▸ h.1) (h.2 j')⟩
  -- `y` agrees with `x` away from `(b, j)`.
  have hy (b' : β) (j' : κ) (h : b' ≠ b ∨ j' ≠ j) : y (b', j') = x (b', j') := by
    simp [y, Prod.ext_iff, not_and_or.2 h]
  have hother : (∃ b', b' ≠ b ∧ ∀ j', y (b', j') = 1) ↔ ∃ b', b' ≠ b ∧ ∀ j', x (b', j') = 1 :=
    exists_congr fun b' ↦ and_congr_right fun hb ↦ by simp [hy b' _ (.inl hb)]
  have hrest : (∀ j', j' ≠ j → y (b, j') = 1) ↔ ∀ j', j' ≠ j → x (b, j') = 1 :=
    forall_congr' fun j' ↦ imp_congr_right fun hj ↦ by rw [hy b j' (.inr hj)]
  have hyb : y (b, j) = x (b, j) + 1 := by simp [y]
  have hne (u v : Prop) [Decidable u] [Decidable v] :
      ((if u then (-1 : ℝ) else 1) ≠ if v then -1 else 1) ↔ ¬(u ↔ v) := by
    split_ifs <;> norm_num <;> tauto
  have hO : (∀ b', b' ≠ b → ∃ j', x (b', j') ≠ 1) ↔ ¬∃ b', b' ≠ b ∧ ∀ j', x (b', j') = 1 := by
    simp
  rw [tribes_apply, tribes_apply, hne, hsplit x, hsplit y, hother, hblock x, hblock y, hrest, hyb,
    hO]
  -- The entry `x (b, j)` is `0` or `1`, and exactly one of `x` and `y` has it equal to `1`.
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (x (b, j)) with h | h
  · rw [h, zero_add]
    simp only [h01, false_and, false_or, true_and]
    exact (by tauto : ∀ R O : Prop, ¬(O ↔ R ∨ O) ↔ R ∧ ¬O) _ _
  · rw [h, (by decide : (1 : ZMod 2) + 1 = 0)]
    simp only [h01, false_and, false_or, true_and]
    exact (by tauto : ∀ R O : Prop, ¬(R ∨ O ↔ O) ↔ R ∧ ¬O) _ _

/-- The number of points at which flipping the coordinate `(b, j)` changes the value of `tribes`:
the entry at `(b, j)` is free, the rest of the block `b` is all ones, and each of the other
`m - 1` blocks takes one of its `2 ^ w - 1` values that are not all ones. -/
private lemma card_filter_tribes_ne (b : β) (j : κ) :
    #({x | tribes x ≠ tribes (x + Pi.single (b, j) 1)} : Finset (β × κ → ZMod 2)) =
      2 * (2 ^ Fintype.card κ - 1) ^ (Fintype.card β - 1) := by
  set T : β → Finset (κ → ZMod 2) := fun b' ↦
    if b' = b then ({y | ∀ j', j' ≠ j → y j' = 1} : Finset (κ → ZMod 2))
    else ({y | ∃ j', y j' ≠ 1} : Finset (κ → ZMod 2))
  have h : ({x | tribes x ≠ tribes (x + Pi.single (b, j) 1)} : Finset (β × κ → ZMod 2)) =
      ({x | ∀ b', (fun j' ↦ x (b', j')) ∈ T b'} : Finset (β × κ → ZMod 2)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, tribes_ne_tribes_add_single_iff, T]
    refine ⟨fun ⟨h₁, h₂⟩ b' ↦ ?_,
      fun h ↦ ⟨by simpa using h b, fun b' hb ↦ by simpa [hb] using h b'⟩⟩
    split_ifs with hb
    · subst hb
      simpa using h₁
    · simpa using h₂ b' hb
  have hT (b' : β) (hb' : b' ∈ ({b}ᶜ : Finset β)) :
      T b' = ({y | ∃ j', y j' ≠ 1} : Finset (κ → ZMod 2)) := by
    simp_all [T]
  rw [h, card_filter_forall_mem, Fintype.prod_eq_mul_prod_compl b,
    prod_congr rfl fun b' hb' ↦ congrArg card (hT b' hb'), prod_const, card_compl,
    card_singleton, card_filter_exists_ne_one]
  simp [T, card_filter_forall_ne_eq_one]

/-- Every coordinate has influence `2 p (1 - p) ^ (m - 1)` on `tribes`, where `p = 2⁻ʷ`. -/
theorem influence_tribes (i : β × κ) :
    influence i (tribes : (β × κ → ZMod 2) → ℝ) =
      2 * (2 ^ Fintype.card κ : ℝ)⁻¹ *
        (1 - (2 ^ Fintype.card κ : ℝ)⁻¹) ^ (Fintype.card β - 1) := by
  obtain ⟨b, j⟩ := i
  have h1 : 1 ≤ 2 ^ Fintype.card κ := Nat.one_le_two_pow
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card β = k + 1 :=
    ⟨_, (Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨b⟩)).symm⟩
  rw [influence_eq_dens_ne _ tribes_eq_one_or_eq_neg_one, nnratCast_dens, card_filter_tribes_ne,
    card_cube, hk, Nat.add_sub_cancel]
  push_cast [h1]
  have hP : (2 : ℝ) ^ Fintype.card κ ≠ 0 := by positivity
  rw [pow_mul', show 1 - ((2 : ℝ) ^ Fintype.card κ)⁻¹ =
    (2 ^ Fintype.card κ - 1) / 2 ^ Fintype.card κ by field_simp, div_pow, pow_succ]
  field_simp

/-- The total influence of `tribes` is `m w` times the common influence of its coordinates. -/
theorem totalInfluence_tribes :
    totalInfluence (tribes : (β × κ → ZMod 2) → ℝ) =
      Fintype.card β * Fintype.card κ * (2 * (2 ^ Fintype.card κ : ℝ)⁻¹ *
        (1 - (2 ^ Fintype.card κ : ℝ)⁻¹) ^ (Fintype.card β - 1)) := by
  simp [totalInfluence_def, influence_tribes, Fintype.card_prod]

/-- **The tribes functions show that the theorem of Kahn, Kalai and Linial is sharp up to the
constant.** If the blocks have `w ≥ 2` coordinates and their number `m` satisfies
`2 m ≤ 2 ^ w ≤ 4 m`, every coordinate has influence at most `5 * variance tribes * log n / n` on
`tribes`, where `n = m w` is the dimension of the cube. -/
theorem influence_tribes_le_five_mul_variance_mul_log_div (hw : 2 ≤ Fintype.card κ)
    (h₁ : 2 ^ Fintype.card κ ≤ 4 * Fintype.card β)
    (h₂ : 2 * Fintype.card β ≤ 2 ^ Fintype.card κ) (i : β × κ) :
    influence i (tribes : (β × κ → ZMod 2) → ℝ) ≤
      5 * variance (tribes : (β × κ → ZMod 2) → ℝ) * log (Fintype.card (β × κ)) /
        Fintype.card (β × κ) := by
  obtain ⟨hlo, hhi⟩ := mul_inv_two_pow_mem_Icc (β := β) h₁ h₂
  have hV := sixteen_div_twentyFive_le_variance_tribes h₁ h₂
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hw
  set m := Fintype.card β
  set w := Fintype.card κ
  set t : ℝ := (2 ^ w)⁻¹
  -- With `w = k + 2`, the dimension `n = m w` is at least `2 ^ (k + 1)`.
  have hm : 2 ^ k ≤ m := by
    rw [hk, pow_add] at h₁
    omega
  have hnat : 2 ^ (k + 1) ≤ m * w := by
    rw [pow_succ]
    exact Nat.mul_le_mul hm (by omega)
  have hpos : (0 : ℝ) < m * w := by exact_mod_cast Nat.one_le_two_pow.trans hnat
  have hlog : (k + 1) * log 2 ≤ log (m * w) := by
    have h : log ((2 : ℝ) ^ (k + 1)) = (k + 1) * log 2 := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [← h]
    exact log_le_log (by positivity) (by exact_mod_cast hnat)
  -- Every influence is at most `2 t`, and `2 t n = 2 (m t) w ≤ w`.
  have ht : 0 ≤ t := by positivity
  have ht₁ : t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hinf : influence i (tribes : (β × κ → ZMod 2) → ℝ) ≤ 2 * t := by
    rw [influence_tribes]
    have h := pow_le_one₀ (n := m - 1) (sub_nonneg.2 ht₁) (by linarith)
    nlinarith
  have hw' : (w : ℝ) = k + 2 := by exact_mod_cast hk.trans (add_comm _ _)
  rw [Fintype.card_prod, Nat.cast_mul, le_div_iff₀ hpos]
  have hl2 := Real.log_two_gt_d9
  calc influence i tribes * (m * w) ≤ 2 * t * (m * w) := mul_le_mul_of_nonneg_right hinf hpos.le
    _ = 2 * (m * t) * w := by ring
    _ ≤ w := by nlinarith
    _ ≤ 5 * (16 / 25) * ((k + 1) * log 2) := by rw [hw']; nlinarith
    _ ≤ 5 * variance tribes * log (m * w) := by
        have : 0 ≤ (k + 1) * log 2 := by positivity
        gcongr

/-- For every `w ≥ 2`, the tribes function with `2 ^ (w - 2)` blocks of `w` coordinates has all
its influences at most `5 * variance tribes * log n / n`, where `n = 2 ^ (w - 2) * w`. -/
theorem influence_tribes_fin_le_five_mul_variance_mul_log_div {w : ℕ} (hw : 2 ≤ w)
    (i : Fin (2 ^ (w - 2)) × Fin w) :
    influence i (tribes : (Fin (2 ^ (w - 2)) × Fin w → ZMod 2) → ℝ) ≤
      5 * variance (tribes : (Fin (2 ^ (w - 2)) × Fin w → ZMod 2) → ℝ) *
        log (2 ^ (w - 2) * w) / (2 ^ (w - 2) * w) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hw
  have h : 2 ^ (2 + k) = 4 * 2 ^ k := by rw [pow_add]; norm_num
  have := influence_tribes_le_five_mul_variance_mul_log_div (β := Fin (2 ^ (2 + k - 2)))
    (κ := Fin (2 + k)) (by simp) (by simp [h]) (by simp [h]) i
  simpa [Fintype.card_prod] using this

end TauCeti.Examples.BooleanCube
