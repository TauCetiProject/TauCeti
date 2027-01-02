/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Algebra.Order.Floor.Semiring
public import TauCeti.Algebra.Ring.QInteger

import TauCeti.Algebra.Regular.SMul
import TauCeti.Algebra.Ring.GeomSum

/-!
# Factoring q-factorials into blocks

Suppose the q-integers of indices not divisible by `p` are units. In each block of length
`p`, only the final factor contributes to the q-factorial up to a unit. That factor splits
as `[pm]_q = [p]_q [m]_(q^p)`. This gives the two q-factorial identities of Bhatt and
Scholze, *Prisms and prismatic cohomology*, Lemma 12.6, used to calculate the Frobenius
on the q-divided power basis.
-/

public section

namespace TauCeti.QCrys

variable {R : Type*} [CommSemiring R] {p : ℕ} {q : R}

/-- The incomplete block of length `r < p` contributes only units. -/
theorem associated_qFactorial_mul_add (hu : ∀ k : ℕ, ¬p ∣ k → IsUnit (qInteger q k))
    (m : ℕ) {r : ℕ} (hr : r < p) :
    Associated (qFactorial q (m * p + r)) (qFactorial q (m * p)) := by
  induction r with
  | zero => exact Associated.refl _
  | succ r ih =>
    rw [Nat.add_succ, qFactorial_succ, ← qInteger_eq_sum]
    refine (associated_mul_unit_left _ _ (hu _ ?_)).trans (ih (Nat.lt_of_succ_lt hr))
    rw [Nat.add_assoc, Nat.dvd_add_right (Nat.dvd_mul_left p m)]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hr

/-- The factorization `[mp]_q! ∼ [m]_(q^p)! [p]_q^m` of Bhatt and Scholze,
*Prisms and prismatic cohomology*, Lemma 12.6(1). -/
theorem associated_qFactorial_mul (hp : 0 < p)
    (hu : ∀ k : ℕ, ¬p ∣ k → IsUnit (qInteger q k)) (m : ℕ) :
    Associated (qFactorial q (m * p)) (qFactorial (q ^ p) m * qInteger q p ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := (associated_qFactorial_mul_add hu m (Nat.sub_one_lt hp.ne')).trans ih
    have hlast : qInteger q (m * p + (p - 1) + 1) = qInteger q p * qInteger (q ^ p) (m + 1) := by
      rw [Nat.add_assoc, Nat.sub_add_cancel hp, ← Nat.succ_mul, Nat.mul_comm]
      simpa only [qInteger_eq_sum] using geom_sum_range_mul q p (m + 1)
    have he : (m + 1) * p = m * p + (p - 1) + 1 := by
      rw [Nat.add_assoc, Nat.sub_add_cancel hp, Nat.succ_mul]
    rw [he, qFactorial_succ, ← qInteger_eq_sum, hlast, qFactorial_succ, ← qInteger_eq_sum,
      pow_succ]
    convert h.mul_right (qInteger q p * qInteger (q ^ p) (m + 1)) using 1
    ac_rfl

/-- All factors are units if the number of complete blocks is zero. -/
theorem isUnit_qFactorial_of_div_eq_zero (hu : ∀ k : ℕ, ¬p ∣ k → IsUnit (qInteger q k))
    {n : ℕ} (hn : n / p = 0) : IsUnit (qFactorial q n) := by
  rw [isUnit_qFactorial_iff]
  intro k hk
  rw [← qInteger_eq_sum]
  apply hu
  rcases Nat.div_eq_zero_iff.mp hn with rfl | hlt
  · simp
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (lt_of_le_of_lt hk hlt)

/-- Factor a q-factorial up to units by counting its complete blocks of length `p`. -/
theorem associated_qFactorial_div (hu : ∀ k : ℕ, ¬p ∣ k → IsUnit (qInteger q k))
    (n : ℕ) :
    Associated (qFactorial q n) (qFactorial (q ^ p) (n / p) * qInteger q p ^ (n / p)) := by
  obtain rfl | hp := p.eq_zero_or_pos
  · simpa using isUnit_qFactorial_of_div_eq_zero hu (Nat.div_zero n)
  have h := associated_qFactorial_mul_add hu (n / p) (Nat.mod_lt n hp)
  rw [Nat.div_add_mod'] at h
  exact h.trans (associated_qFactorial_mul hp hu _)

/-- The factorization in the form used to calculate the action of Frobenius on a
q-divided power basis. It applies to every ring endomorphism lifting the `p`-th
power on `q`, even when it does not act invertibly on the base. -/
theorem exists_unit_qFactorial_eq_map_mul {F : Type*} [FunLike F R R] [RingHomClass F R R]
    {φ : F} (hq : φ q = q ^ p) (hu : ∀ k : ℕ, ¬p ∣ k → IsUnit (qInteger q k)) (n : ℕ) :
    ∃ u : Rˣ, qFactorial q n = φ (qFactorial q (n / p)) * ((u : R) * qInteger q p ^ (n / p)) := by
  obtain ⟨u, h⟩ := (associated_qFactorial_div hu n).symm
  exact ⟨u, by rw [map_qFactorial, hq, mul_comm (u : R), ← mul_assoc, h]⟩

/-- The floor identity `[⌊i⌋p]_q! ∼ [⌊ip⌋]_q!` of Bhatt and Scholze,
*Prisms and prismatic cohomology*, Lemma 12.6(2). -/
theorem associated_qFactorial_floor_mul {K : Type*} [Semiring K] [LinearOrder K]
    [FloorSemiring K] [IsOrderedAddMonoid K] [AddLeftStrictMono K]
    (hu : ∀ k : ℕ, ¬p ∣ k → IsUnit (qInteger q k)) (i : K) :
    Associated (qFactorial q (⌊i⌋₊ * p)) (qFactorial q ⌊i * p⌋₊) := by
  obtain rfl | hp := p.eq_zero_or_pos
  · simp
  have h := associated_qFactorial_mul_add hu (⌊i * p⌋₊ / p) (Nat.mod_lt ⌊i * p⌋₊ hp)
  rw [Nat.div_add_mod', Nat.mul_cast_floor_div_cancel hp.ne'] at h
  exact h.symm

/-- For an automorphism lifting the p-th power on `q`, regularity of `[p]_q` and
invertibility of q-integers of indices not divisible by `p` give regularity of every
q-factorial. -/
theorem isLeftRegular_qFactorial {φ : R ≃+* R} (hp : p ≠ 1) (hq : φ q = q ^ p)
    (hu : ∀ k : ℕ, ¬p ∣ k → IsUnit (qInteger q k)) (hd : IsLeftRegular (qInteger q p))
    (n : ℕ) : IsLeftRegular (qFactorial q n) := by
  obtain rfl | hpos := p.eq_zero_or_pos
  · exact (isUnit_qFactorial_of_div_eq_zero hu (Nat.div_zero n)).isRegular.left
  have hp' : 1 < p := lt_of_le_of_ne hpos hp.symm
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain rfl | hn := n.eq_zero_or_pos
    · rw [qFactorial_zero]
      exact isRegular_one.left
    obtain ⟨u, h⟩ := exists_unit_qFactorial_eq_map_mul hq hu n
    rw [h]
    exact ((isLeftRegular_map_iff φ _).mpr (ih (n / p) (Nat.div_lt_self hn hp'))).mul
      (u.isRegular.left.mul (hd.pow _))

end TauCeti.QCrys
