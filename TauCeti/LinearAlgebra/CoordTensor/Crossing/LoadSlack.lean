/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.Crossing.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation

/-!
# Load slack in the two-error crossing rule

A square term of load `w + s` is a sum of `4 ^ s` square terms of load `w` and of the same height
(`TauCeti.SquareTerm.exists_sum_coeff_eq_load_le_sub`). The proof fixes bits of the labels:
lowering the width `u` by one fixes the first bit of each of the labels `i` and `j`, which gives
`4` sub-terms, and lowering `v` by one does the same with `a` and `b`. The heights and the exponents do not
change, so a resolution of the crossing tensor by square terms of load at most `L + s` gives one by
`4 ^ s` times as many square terms of load at most `L`
(`TauCeti.HasCloseCrossingResolution.of_load_le_add`).

Hence the two-error crossing rule does not depend on the exact load bound `w`: a slack of `δ w`
in the load, for every `δ > 0`, costs only a factor `2 ^ (2 δ w)` in the number of terms, which the
bound `2 ^ ⌊w / D⌋` absorbs when `D` is doubled and `δ = 1 / (4 D)`
(`TauCeti.twoErrorCrossingRule_of_load_slack`).

## Main results

* `TauCeti.SquareTerm.exists_sum_coeff_eq_load_le_sub`: a square term is the sum of `4 ^ s`
  square terms of its height and of load at most its load minus `s`.
* `TauCeti.HasCloseCrossingResolution.of_load_le_add`: lowering the load bound by `s` multiplies
  the number of terms by `4 ^ s`.
* `TauCeti.twoErrorCrossingRule_of_load_slack`: if the two-error crossing rule holds with loads at
  most `(1 + δ) w` for every `δ > 0`, it holds with loads at most `w`.
-/

public section

open Filter

namespace TauCeti

variable {X : Type*}

namespace SquareTerm

/-- The sub-term of a square term of widths `(u + 1, v)` in which the first bit of the label `i`
is `β` and that of the label `j` is `β'`. -/
private def subU {u v : ℕ} (t : Fin 4 → X → (Fin (u + 1) → Fin 2) → (Fin v → Fin 2) → ℤ)
    (β β' : Fin 2) : SquareTerm ℤ X :=
  ⟨u, v, fun k y i a => t k y (Fin.cons (![β, β, β', β'] k) i) a⟩

/-- The sub-term of a square term of widths `(u, v + 1)` in which the first bit of the label `a`
is `γ` and that of the label `b` is `γ'`. -/
private def subV {u v : ℕ} (t : Fin 4 → X → (Fin u → Fin 2) → (Fin (v + 1) → Fin 2) → ℤ)
    (γ γ' : Fin 2) : SquareTerm ℤ X :=
  ⟨u, v, fun k y i a => t k y i (Fin.cons (![γ', γ, γ, γ'] k) a)⟩

private theorem sum_coeff_subU {u v : ℕ}
    (t : Fin 4 → X → (Fin (u + 1) → Fin 2) → (Fin v → Fin 2) → ℤ) (x : Fin 4 → X) :
    ∑ p : Fin 2 × Fin 2, (subU t p.1 p.2).coeff x = (⟨u + 1, v, t⟩ : SquareTerm ℤ X).coeff x := by
  simp only [coeff_def, subU, Fintype.sum_prod_type]
  simp only [Matrix.cons_val, ← (Fin.consEquiv fun _ : Fin (u + 1) => Fin 2).sum_comp,
    Fintype.sum_prod_type, Fin.consEquiv_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_comm]

private theorem sum_coeff_subV {u v : ℕ}
    (t : Fin 4 → X → (Fin u → Fin 2) → (Fin (v + 1) → Fin 2) → ℤ) (x : Fin 4 → X) :
    ∑ p : Fin 2 × Fin 2, (subV t p.1 p.2).coeff x = (⟨u, v + 1, t⟩ : SquareTerm ℤ X).coeff x := by
  simp only [coeff_def, subV, Fintype.sum_prod_type]
  simp only [Matrix.cons_val, ← (Fin.consEquiv fun _ : Fin (v + 1) => Fin 2).sum_comp,
    Fintype.sum_prod_type, Fin.consEquiv_apply]
  -- Bring the sums over the first bits of `a` and `b` to the outside on the right.
  symm
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun γ _ => Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun γ _ => Finset.sum_comm)).trans ?_
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun γ _ => Finset.sum_comm)

/-- A square term is the sum of four square terms of the same height and of load at most its load
minus one. If its load is `0`, take the term itself and three zero terms. -/
private theorem exists_sum_coeff_eq_load_le_pred (τ : SquareTerm ℤ X) :
    ∃ f : Fin 2 × Fin 2 → SquareTerm ℤ X, (∀ p, (f p).load ≤ τ.load - 1) ∧
      (∀ p h, τ.IsOfHeight h → (f p).IsOfHeight h) ∧ ∀ x, ∑ p, (f p).coeff x = τ.coeff x := by
  obtain ⟨_ | u, v, t⟩ := τ
  · cases v with
    | zero =>
      refine ⟨fun p => if p = (0, 0) then ⟨0, 0, t⟩ else 0, fun p => ?_, fun p h ht => ?_,
        fun x => ?_⟩
      · dsimp only
        split_ifs
        exacts [by simp [load_def], by simp]
      · dsimp only
        split_ifs
        exacts [ht, isOfHeight_zero h]
      · rw [Fintype.sum_eq_single (0, 0) fun p hp => by simp [hp]]
        simp
    | succ v =>
      exact ⟨fun p => subV t p.1 p.2, fun p => by simp [load_def, subV],
        fun p h ht => isOfHeight_iff.2 fun k y i a => isOfHeight_iff.1 ht k y i _,
        sum_coeff_subV t⟩
  · exact ⟨fun p => subU t p.1 p.2, fun p => by simp [load_def, subU],
      fun p h ht => isOfHeight_iff.2 fun k y i a => isOfHeight_iff.1 ht k y _ a,
      sum_coeff_subU t⟩

/-- A square term is the sum of `4 ^ s` square terms, indexed by `Fin s → Fin 2 × Fin 2`, of the
same height and of load at most its load minus `s`. -/
theorem exists_sum_coeff_eq_load_le_sub (τ : SquareTerm ℤ X) (s : ℕ) :
    ∃ f : (Fin s → Fin 2 × Fin 2) → SquareTerm ℤ X, (∀ r, (f r).load ≤ τ.load - s) ∧
      (∀ r h, τ.IsOfHeight h → (f r).IsOfHeight h) ∧ ∀ x, ∑ r, (f r).coeff x = τ.coeff x := by
  -- Fix one bit of the labels at a time (`exists_sum_coeff_eq_load_le_pred`).
  induction s generalizing τ with
  | zero => exact ⟨fun _ => τ, fun _ => by simp, fun _ _ h => h, fun x => by simp⟩
  | succ s ih =>
    obtain ⟨g, hgl, hgh, hgx⟩ := exists_sum_coeff_eq_load_le_pred τ
    choose f hfl hfh hfx using fun p => ih (g p)
    refine ⟨fun r => f (r 0) (Fin.tail r), fun r => ?_, fun r h hh => hfh _ _ _ (hgh _ _ hh),
      fun x => ?_⟩
    · have h₁ := hfl (r 0) (Fin.tail r)
      have h₂ := hgl (r 0)
      dsimp only
      omega
    · rw [← (Fin.consEquiv fun _ => Fin 2 × Fin 2).sum_comp, Fintype.sum_prod_type, ← hgx x]
      simp [hfx]

end SquareTerm

/-- Lowering the load bound of a resolution of the crossing tensor by `s` multiplies the number of
terms by `4 ^ s`, without changing the precision or the height: every square term of load at most
`L + s` is a sum of `4 ^ s` square terms of its height and of load at most `L`. -/
theorem HasCloseCrossingResolution.of_load_le_add [DecidableEq X] {P H L N s : ℕ}
    (h : HasCloseCrossingResolution X P H (L + s) N) :
    HasCloseCrossingResolution X P H L (N * 4 ^ s) := by
  rw [hasCloseCrossingResolution_iff] at h ⊢
  obtain ⟨m, e, τ, hm, hτ, hx⟩ := h
  choose f hfl hfh hfx using fun l => (τ l).exists_sum_coeff_eq_load_le_sub s
  let E : Fin m × (Fin s → Fin 2 × Fin 2) ≃ Fin (m * 4 ^ s) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨m * 4 ^ s, fun k => e (E.symm k).1, fun k => f (E.symm k).1 (E.symm k).2,
    Nat.mul_le_mul_right _ hm, fun k => ?_, fun x => ?_⟩
  · obtain ⟨he, hh, hl⟩ := hτ (E.symm k).1
    exact ⟨he, hfh _ _ _ hh, (hfl _ _).trans (by omega)⟩
  · rw [E.symm.sum_comp fun p => (2 : ℂ) ^ e p.1 * ((f p.1 p.2).coeff x : ℂ),
      Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Int.cast_sum, hfx]
    exact hx x

/-- Load slack: if for all `A`, `D ≥ 1` and `δ > 0` the two-error crossing rule holds with loads at
most `⌊(1 + δ) w⌋` instead of `w`, then it holds as stated. -/
theorem twoErrorCrossingRule_of_load_slack
    (h : ∀ A D : ℕ, 1 ≤ D → ∀ δ : ℝ, 0 < δ → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
      HasCloseCrossingResolution (Fin w → Fin 2) (A * w) (C * w) ⌊(1 + δ) * w⌋₊
        (2 ^ (w / D))) :
    TwoErrorCrossingRule := by
  rw [twoErrorCrossingRule_iff]
  intro A D hD
  -- Apply the hypothesis with `2 D` and `δ = 1 / (4 D)`, and split each term of load at most
  -- `w + ⌊w / (4 D)⌋` into `4 ^ ⌊w / (4 D)⌋` terms of load at most `w`.
  obtain ⟨C, hC⟩ := h A (2 * D) (by omega) (1 / (4 * D)) (by positivity)
  refine ⟨C, hC.mono fun w hw => ?_⟩
  -- The load bound is at most `w + ⌊w / (4 D)⌋`.
  have hfloor : ⌊(1 + 1 / (4 * D : ℝ)) * w⌋₊ ≤ w + w / (4 * D) := by
    have hw : (1 + 1 / (4 * D : ℝ)) * w = ((w : ℕ) : ℝ) / ((4 * D : ℕ) : ℝ) + (w : ℕ) := by
      push_cast
      ring
    rw [hw, Nat.floor_add_natCast (by positivity), Nat.floor_div_eq_div, add_comm]
  -- The number of terms `2 ^ ⌊w / (2 D)⌋ * 4 ^ ⌊w / (4 D)⌋` is at most `2 ^ ⌊w / D⌋`.
  have hcount : 2 ^ (w / (2 * D)) * 4 ^ (w / (4 * D)) ≤ 2 ^ (w / D) := by
    rw [mul_comm 2 D, mul_comm 4 D, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  exact (hw.mono le_rfl le_rfl hfloor le_rfl).of_load_le_add.mono le_rfl le_rfl le_rfl hcount

end TauCeti
