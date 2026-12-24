/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import TauCeti.Combinatorics.Optimization.Hopfield.Energy
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Synchronous dynamics of a binary Hopfield network

The synchronous update `Matrix.syncUpdate W θ` applies the single-unit rule of
`Matrix.asyncUpdate` to every unit at once, all local fields being computed from the current
configuration: a positive field sets the bit to `false` (spin `1`), a negative field sets it to
`true` (spin `-1`), and a vanishing field keeps it (`Matrix.syncUpdate_apply`,
`Matrix.spin_syncUpdate`). Its fixed points are the configurations at which every field vanishes
or has the sign of its spin (`Matrix.syncUpdate_eq_self_iff`).

The main result is the theorem of Goles and Olivos: for symmetric weights, with any diagonal
and any thresholds, every orbit of the synchronous update is eventually periodic with period
`1` or `2` (`Matrix.IsSymm.syncUpdate_eventually_period_two`,
`Matrix.IsSymm.exists_isPeriodicPt_two_syncUpdate`). Period `2` does occur: for two units
coupled by weight `1`, with zero diagonal and thresholds, the spins `(1, -1)` and `(-1, 1)`
alternate. Without symmetry longer periods occur, such as a rotation of three spins.

## Proof sketch

Choose `0 < ε` below every nonzero absolute value of a local field. With the perturbed fields
`h'ᵢ(y) = hᵢ(y) + ε sᵢ(y)`, the synchronous update gives each unit the sign of `h'ᵢ(y)`, which
never vanishes: keeping a unit on a tie is the tie-free rule for the weights `W + ε I`. The
Lyapunov function is the pair energy
`L(x, y) = -⟪s(x), W s(y)⟫ - ⟪θ, s(x) + s(y)⟫ - ε ⟪s(x), s(y)⟫`. For symmetric `W`,
`L(z, y) - L(y, x) = -∑ᵢ (sᵢ(z) - sᵢ(x)) h'ᵢ(y)`, and at `z = syncUpdate W θ y` each term is
`0`, or positive exactly where `z` and `x` differ. Along an orbit `L(x(t + 1), x(t))` therefore
does not increase, and drops whenever `x(t + 2) ≠ x(t)`. It takes finitely many values, so it is
eventually constant, and then `x(t + 2) = x(t)`.

## References

* E. Goles-Chacc and J. Olivos, *Periodic behaviour of generalized threshold functions*,
  Discrete Mathematics 30 (1980), 187–189.
* D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
  University Press (2003), Exercise 42.4 and its solution, for an orbit of period `2`.
-/

noncomputable section

public section

open TauCeti Function

namespace Matrix

variable {ι : Type*} [Fintype ι]

section

variable (W : Matrix ι ι ℝ) (θ : ι → ℝ)

/-- The synchronous update flips, simultaneously, every unit whose spin opposes its local field
in the current configuration, and keeps every other unit. -/
def syncUpdate (x : ι → Bool) (i : ι) : Bool :=
  if spin x i * W.localField θ x i < 0 then !x i else x i

theorem syncUpdate_def (x : ι → Bool) (i : ι) :
    W.syncUpdate θ x i = if spin x i * W.localField θ x i < 0 then !x i else x i :=
  (rfl)

/-- A positive field sets the bit to `false`, a negative field to `true`, and a tie keeps it. -/
@[simp]
theorem syncUpdate_apply (x : ι → Bool) (i : ι) :
    W.syncUpdate θ x i =
      if 0 < W.localField θ x i then false else if W.localField θ x i < 0 then true else x i := by
  rw [syncUpdate_def, spin_def]
  cases x i <;> grind

/-- After a synchronous update the spin of each unit is the sign of its field, or its old spin
when the field vanishes. -/
theorem spin_syncUpdate (x : ι → Bool) (i : ι) :
    spin (W.syncUpdate θ x) i =
      if 0 < W.localField θ x i then 1 else if W.localField θ x i < 0 then -1 else spin x i := by
  rw [spin_def, syncUpdate_apply, spin_def]
  split_ifs <;> simp_all

/-- On a single unit, the synchronous update agrees with the single-unit update of that unit. -/
theorem asyncUpdate_apply_self_eq_syncUpdate [DecidableEq ι] (i : ι) (x : ι → Bool) :
    W.asyncUpdate θ i x i = W.syncUpdate θ x i := by
  rw [asyncUpdate_apply_self, syncUpdate_apply]

/-- A configuration is fixed by the synchronous update exactly when every local field vanishes
or has the sign of the spin. -/
@[simp]
theorem syncUpdate_eq_self_iff (x : ι → Bool) :
    W.syncUpdate θ x = x ↔ ∀ i, 0 ≤ spin x i * W.localField θ x i := by
  simp only [funext_iff, syncUpdate_def, ite_eq_right_iff, Bool.not_ne_self, imp_false, not_lt]

end

section PeriodTwo

variable (W : Matrix ι ι ℝ) (θ : ι → ℝ)

/-- A positive constant below the absolute value of every nonvanishing local field. -/
private theorem exists_pos_lt_abs_localField :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (y : ι → Bool) (i : ι),
      W.localField θ y i ≠ 0 → ε < |W.localField θ y i| := by
  rcases {p : (ι → Bool) × ι | W.localField θ p.1 p.2 ≠ 0}.eq_empty_or_nonempty with hs | hs
  · refine ⟨1, one_pos, fun y i h ↦ ?_⟩
    have : (y, i) ∈ {p : (ι → Bool) × ι | W.localField θ p.1 p.2 ≠ 0} := h
    simp [hs] at this
  · obtain ⟨p, hp, hmin⟩ := Set.exists_min_image _ (fun p : (ι → Bool) × ι ↦
      |W.localField θ p.1 p.2|) (Set.toFinite _) hs
    have hp' : 0 < |W.localField θ p.1 p.2| := abs_pos.2 hp
    exact ⟨_, half_pos hp', fun y i h ↦ (half_lt_self hp').trans_le (hmin (y, i) h)⟩

/-- The pair energy of Goles and Olivos, for the weights `W + ε I`. -/
private def pairEnergy (ε : ℝ) (x y : ι → Bool) : ℝ :=
  -(spin x ⬝ᵥ W *ᵥ spin y) - θ ⬝ᵥ (spin x + spin y) - ε * (spin x ⬝ᵥ spin y)

variable {W}

/-- For symmetric weights, the change of the pair energy from `(y, x)` to `(z, y)` pairs the
spin difference between `z` and `x` with the perturbed field at `y`. -/
private theorem IsSymm.pairEnergy_sub (hW : W.IsSymm) (ε : ℝ) (x y z : ι → Bool) :
    pairEnergy W θ ε z y - pairEnergy W θ ε y x =
      -∑ i, (spin z i - spin x i) * (W.localField θ y i + ε * spin y i) := by
  have hrhs : ∑ i, (spin z i - spin x i) * (W.localField θ y i + ε * spin y i) =
      (spin z - spin x) ⬝ᵥ (W *ᵥ spin y + θ + ε • spin y) := by
    simp [dotProduct, localField_def]
  rw [hrhs, pairEnergy, pairEnergy, hW.dotProduct_mulVec_comm (x := spin y) (y := spin x),
    dotProduct_comm (spin y) (spin x)]
  simp only [sub_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_comm _ θ, dotProduct_sub]
  ring

/-- With `ε` below every nonvanishing field, the new spin of each unit has the sign of its
perturbed field, which does not vanish. -/
private theorem spin_syncUpdate_mul_pos {ε : ℝ} (hε : 0 < ε)
    (hε' : ∀ (y : ι → Bool) (i : ι), W.localField θ y i ≠ 0 → ε < |W.localField θ y i|)
    (y : ι → Bool) (i : ι) :
    0 < spin (W.syncUpdate θ y) i * (W.localField θ y i + ε * spin y i) := by
  have hs := abs_le.1 (abs_spin y i).le
  have hεs := mul_le_mul_of_nonneg_left hs.2 hε.le
  have hεs' := mul_le_mul_of_nonneg_left hs.1 hε.le
  rw [spin_syncUpdate]
  split_ifs with h₁ h₂
  · have := hε' y i h₁.ne'
    rw [abs_of_pos h₁] at this
    linarith
  · have := hε' y i h₂.ne
    rw [abs_of_neg h₂] at this
    linarith
  · rw [le_antisymm (not_lt.1 h₁) (not_lt.1 h₂), zero_add, mul_left_comm, spin_mul_spin]
    linarith

omit [Fintype ι] in
/-- A term with the new spin of `z`: it is nonnegative, and positive when `z` and `x` differ
at the unit. -/
private theorem spin_sub_spin_mul_nonneg {z x : ι → Bool} {i : ι} {c : ℝ}
    (hc : 0 < spin z i * c) :
    0 ≤ (spin z i - spin x i) * c ∧ (z i ≠ x i → 0 < (spin z i - spin x i) * c) := by
  simp only [spin_def] at hc ⊢
  cases hz : z i <;> cases hx : x i <;> simp [hz] at hc ⊢ <;> constructor <;> linarith

/-- Along the synchronous update the perturbed pair energy does not increase, and it strictly
decreases unless the update of `y` returns the predecessor `x`. -/
private theorem IsSymm.pairEnergy_syncUpdate_le (hW : W.IsSymm) {ε : ℝ} (hε : 0 < ε)
    (hε' : ∀ (y : ι → Bool) (i : ι), W.localField θ y i ≠ 0 → ε < |W.localField θ y i|)
    (x y : ι → Bool) :
    pairEnergy W θ ε (W.syncUpdate θ y) y ≤ pairEnergy W θ ε y x ∧
      (W.syncUpdate θ y ≠ x →
        pairEnergy W θ ε (W.syncUpdate θ y) y < pairEnergy W θ ε y x) := by
  have hterm (i : ι) := spin_sub_spin_mul_nonneg (x := x) (spin_syncUpdate_mul_pos θ hε hε' y i)
  rw [← sub_nonpos, ← sub_neg, hW.pairEnergy_sub, neg_nonpos, neg_neg_iff_pos]
  refine ⟨Finset.sum_nonneg fun i _ ↦ (hterm i).1, fun hne ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  exact Finset.sum_pos' (fun i _ ↦ (hterm i).1) ⟨i, Finset.mem_univ i, (hterm i).2 hi⟩

/-- **Goles–Olivos theorem.** For symmetric weights, with any diagonal and any thresholds,
every orbit of the synchronous update is eventually periodic with period `1` or `2`. -/
theorem IsSymm.syncUpdate_eventually_period_two (hW : W.IsSymm) (θ : ι → ℝ) (x : ι → Bool) :
    ∃ T, ∀ t ≥ T, (W.syncUpdate θ)^[t + 2] x = (W.syncUpdate θ)^[t] x := by
  obtain ⟨ε, hε, hε'⟩ := exists_pos_lt_abs_localField W θ
  set f := W.syncUpdate θ
  set P : ℕ → ℝ := fun t ↦ pairEnergy W θ ε (f^[t + 1] x) (f^[t] x) with hP
  have hstep (t : ℕ) : P (t + 1) ≤ P t ∧ (f^[t + 2] x ≠ f^[t] x → P (t + 1) < P t) := by
    simpa only [hP, iterate_succ_apply'] using
      hW.pairEnergy_syncUpdate_le θ hε hε' (f^[t] x) (f^[t + 1] x)
  have hfin : (Set.range P).Finite :=
    (Set.finite_range fun p : (ι → Bool) × (ι → Bool) ↦ pairEnergy W θ ε p.1 p.2).subset
      (by rintro _ ⟨t, rfl⟩; exact ⟨(_, _), rfl⟩)
  obtain ⟨_, ⟨T, rfl⟩, hT⟩ := Set.exists_min_image _ id hfin (Set.range_nonempty P)
  refine ⟨T, fun t ht ↦ by_contra fun hne ↦ ?_⟩
  have hanti : Antitone P := antitone_nat_of_succ_le fun n ↦ (hstep n).1
  exact ((hstep t).2 hne).not_ge ((hanti ht).trans (hT _ ⟨t + 1, rfl⟩))

/-- For symmetric weights, every orbit of the synchronous update reaches a point of period
dividing `2`. -/
theorem IsSymm.exists_isPeriodicPt_two_syncUpdate (hW : W.IsSymm) (θ : ι → ℝ) (x : ι → Bool) :
    ∃ T, IsPeriodicPt (W.syncUpdate θ) 2 ((W.syncUpdate θ)^[T] x) := by
  obtain ⟨T, hT⟩ := hW.syncUpdate_eventually_period_two θ x
  refine ⟨T, ?_⟩
  rw [IsPeriodicPt, IsFixedPt, ← iterate_add_apply, add_comm]
  exact hT T le_rfl

end PeriodTwo

end Matrix
