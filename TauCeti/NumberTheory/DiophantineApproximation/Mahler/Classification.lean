/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.AlgebraicExponent
import Mathlib.Tactic.FinCases
import TauCeti.NumberTheory.DiophantineApproximation.Wirsing

/-!
# Mahler and Koksma classes

Mahler measures small polynomial values and Koksma measures approximation by algebraic
numbers. In each classification the normalized limsup distinguishes A and S from the
remaining classes. An infinite exponent at a single degree distinguishes U from T.

We prove that each classification partitions the reals, identify Mahler A-numbers with
algebraic numbers, and use Wirsing’s comparison at infinity to identify the two U-classes.
See Bugeaud, *Approximation by Algebraic Numbers*, Chapter 3 (Mahler 1932, Koksma 1939).
-/

public section

noncomputable section

open Filter
open scoped ENNReal

namespace TauCeti

/-- A real number is a Mahler U-number if `mahlerExponent n ξ` is infinite for some `n`.
See Bugeaud, *Approximation by Algebraic Numbers*, Chapter 3. -/
def IsUNumber (ξ : ℝ) : Prop :=
  ∃ n : ℕ, mahlerExponent n ξ = ⊤

/-- Membership in the Mahler class `IsUNumber` is equivalent to having an infinite exponent.
This is deliberately not tagged `@[simp]`: simplification should preserve the named predicate. -/
theorem isUNumber_iff {ξ : ℝ} : IsUNumber ξ ↔ ∃ n : ℕ, mahlerExponent n ξ = ⊤ :=
  (Iff.rfl)

/-- A `Liouville` number is a Mahler `IsUNumber`, witnessed by degree one. -/
theorem _root_.Liouville.isUNumber {ξ : ℝ} (h : Liouville ξ) : IsUNumber ξ :=
  isUNumber_iff.2 ⟨1, (mahlerExponent_one_eq_top_iff ξ).2 h⟩

/-- Mahler's invariant is the upper limit of the Mahler exponents divided by degree. -/
def mahlerInvariant (ξ : ℝ) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ mahlerExponent n ξ / n) atTop

theorem mahlerInvariant_def (ξ : ℝ) :
    mahlerInvariant ξ = limsup (fun n : ℕ ↦ mahlerExponent n ξ / n) atTop :=
  (rfl)

/-- Koksma's invariant uses approximation by algebraic numbers of bounded degree. -/
def koksmaInvariant (ξ : ℝ) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ algebraicApproximationExponent n ξ / n) atTop

theorem koksmaInvariant_def (ξ : ℝ) :
    koksmaInvariant ξ = limsup (fun n : ℕ ↦ algebraicApproximationExponent n ξ / n) atTop :=
  (rfl)

/-- The upper comparison of the exponents persists after normalization and passage to limsup. -/
theorem koksmaInvariant_le_mahlerInvariant (ξ : ℝ) :
    koksmaInvariant ξ ≤ mahlerInvariant ξ := by
  rw [koksmaInvariant_def, mahlerInvariant_def]
  exact limsup_le_limsup (Eventually.of_forall fun n ↦
    ENNReal.div_le_div_right (algebraicApproximationExponent_le_mahlerExponent n ξ) _)

/-- The fixed degree of an algebraic number bounds its exponents uniformly, so its
normalized exponents tend to zero. -/
theorem _root_.IsAlgebraic.mahlerInvariant_eq_zero {ξ : ℝ} (h : IsAlgebraic ℚ ξ) :
    mahlerInvariant ξ = 0 := by
  let d := (minpoly ℚ ξ).natDegree - 1
  have hd := ENNReal.Tendsto.const_mul (a := (d : ℝ≥0∞)) ENNReal.tendsto_inv_nat_nhds_zero
    (.inr (ENNReal.natCast_ne_top d))
  rw [mahlerInvariant_def]
  refine le_antisymm ?_ bot_le
  calc
    _ ≤ limsup (fun n : ℕ ↦ (d : ℝ≥0∞) / n) atTop :=
      limsup_le_limsup (Eventually.of_forall fun n ↦
        ENNReal.div_le_div_right (h.mahlerExponent_le n) _)
    _ = 0 := by simpa only [div_eq_mul_inv, mul_zero] using hd.limsup_eq

/-- For transcendental numbers the box principle gives a normalized lower bound of one. -/
theorem _root_.Transcendental.one_le_mahlerInvariant {ξ : ℝ} (h : Transcendental ℚ ξ) :
    1 ≤ mahlerInvariant ξ := by
  rw [mahlerInvariant_def]
  have hconst := limsup_const (f := atTop (α := ℕ)) (1 : ℝ≥0∞)
  refine hconst.symm.le.trans (limsup_le_limsup ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (ENNReal.div_self (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)).symm.le.trans
    (ENNReal.div_le_div_right (natCast_le_mahlerExponent fun ha ↦ h ha.1) _)

/-- Mahler A-numbers have vanishing invariant. -/
def IsANumber (ξ : ℝ) : Prop :=
  mahlerInvariant ξ = 0

theorem isANumber_iff_mahlerInvariant_eq_zero {ξ : ℝ} :
    IsANumber ξ ↔ mahlerInvariant ξ = 0 :=
  (Iff.rfl)

/-- Mahler S-numbers have positive finite invariant. -/
def IsSNumber (ξ : ℝ) : Prop :=
  0 < mahlerInvariant ξ ∧ mahlerInvariant ξ < ⊤

theorem isSNumber_iff {ξ : ℝ} :
    IsSNumber ξ ↔ 0 < mahlerInvariant ξ ∧ mahlerInvariant ξ < ⊤ :=
  (Iff.rfl)

/-- Mahler T-numbers have infinite invariant but finite exponents at every degree. -/
def IsTNumber (ξ : ℝ) : Prop :=
  mahlerInvariant ξ = ⊤ ∧ ∀ n, mahlerExponent n ξ ≠ ⊤

theorem isTNumber_iff {ξ : ℝ} :
    IsTNumber ξ ↔ mahlerInvariant ξ = ⊤ ∧ ∀ n, mahlerExponent n ξ ≠ ⊤ :=
  (Iff.rfl)

/-- Koksma A*-numbers have vanishing invariant. -/
def IsAStarNumber (ξ : ℝ) : Prop :=
  koksmaInvariant ξ = 0

theorem isAStarNumber_iff {ξ : ℝ} :
    IsAStarNumber ξ ↔ koksmaInvariant ξ = 0 :=
  (Iff.rfl)

/-- Koksma S*-numbers have positive finite invariant. -/
def IsSStarNumber (ξ : ℝ) : Prop :=
  0 < koksmaInvariant ξ ∧ koksmaInvariant ξ < ⊤

theorem isSStarNumber_iff {ξ : ℝ} :
    IsSStarNumber ξ ↔ 0 < koksmaInvariant ξ ∧ koksmaInvariant ξ < ⊤ :=
  (Iff.rfl)

/-- Koksma T*-numbers have infinite invariant but finite exponents at every degree. -/
def IsTStarNumber (ξ : ℝ) : Prop :=
  koksmaInvariant ξ = ⊤ ∧ ∀ n, algebraicApproximationExponent n ξ ≠ ⊤

theorem isTStarNumber_iff {ξ : ℝ} :
    IsTStarNumber ξ ↔ koksmaInvariant ξ = ⊤ ∧ ∀ n, algebraicApproximationExponent n ξ ≠ ⊤ :=
  (Iff.rfl)

/-- Koksma U*-numbers have an infinite exponent at some degree. -/
def IsUStarNumber (ξ : ℝ) : Prop :=
  ∃ n, algebraicApproximationExponent n ξ = ⊤

theorem isUStarNumber_iff {ξ : ℝ} :
    IsUStarNumber ξ ↔ ∃ n, algebraicApproximationExponent n ξ = ⊤ :=
  (Iff.rfl)

/-- Mahler's A-numbers are precisely the real algebraic numbers. -/
theorem isANumber_iff (ξ : ℝ) : IsANumber ξ ↔ IsAlgebraic ℚ ξ := by
  rw [isANumber_iff_mahlerInvariant_eq_zero]
  refine ⟨fun hz ↦ by_contra fun ht ↦ ?_, IsAlgebraic.mahlerInvariant_eq_zero⟩
  exact one_ne_zero (le_antisymm ((Transcendental.one_le_mahlerInvariant ht).trans_eq hz) bot_le)

/-- The upper comparison puts every Mahler A-number in Koksma's A* class. -/
theorem IsANumber.isAStarNumber {ξ : ℝ} (h : IsANumber ξ) : IsAStarNumber ξ :=
  isAStarNumber_iff.2 (le_antisymm ((koksmaInvariant_le_mahlerInvariant ξ).trans_eq
    (isANumber_iff_mahlerInvariant_eq_zero.1 h)) bot_le)

/-- Koksma’s U* class coincides with Mahler’s U class. -/
theorem isUStarNumber_iff_isUNumber {ξ : ℝ} : IsUStarNumber ξ ↔ IsUNumber ξ := by
  rw [isUStarNumber_iff, isUNumber_iff]
  exact exists_congr fun n ↦ algebraicApproximationExponent_eq_top_iff n ξ

/-- Every Koksma U*-number has infinite Koksma invariant. -/
theorem IsUStarNumber.koksmaInvariant_eq_top {ξ : ℝ} (h : IsUStarNumber ξ) :
    koksmaInvariant ξ = ⊤ := by
  obtain ⟨m, hm⟩ := isUStarNumber_iff.mp h
  rw [koksmaInvariant_def]
  refine (limsup_congr ?_).trans (limsup_const ⊤)
  filter_upwards [eventually_ge_atTop m] with n hn
  have hn' := top_unique (hm ▸ algebraicApproximationExponent_mono ξ hn :
    ⊤ ≤ algebraicApproximationExponent n ξ)
  rw [hn', ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]

/-- Every Mahler U-number has infinite Mahler invariant. -/
theorem IsUNumber.mahlerInvariant_eq_top {ξ : ℝ} (h : IsUNumber ξ) :
    mahlerInvariant ξ = ⊤ :=
  top_unique ((isUStarNumber_iff_isUNumber.mpr h).koksmaInvariant_eq_top.ge.trans
    (koksmaInvariant_le_mahlerInvariant ξ))

private theorem existsUnique_class (w : ℝ≥0∞) (u : Prop) (hu : u → w = ⊤) :
    ∃! i : Fin 4, ![w = 0, 0 < w ∧ w < ⊤, w = ⊤ ∧ ¬u, u] i := by
  by_cases h : u
  · refine ⟨3, h, ?_⟩
    intro i
    fin_cases i <;> simp [hu h, h]
  rcases eq_or_ne w 0 with hz | hz
  · refine ⟨0, hz, ?_⟩
    intro i
    fin_cases i <;> simp [hz, h]
  rcases eq_or_lt_of_le (le_top : w ≤ ⊤) with ht | ht
  · refine ⟨2, ⟨ht, h⟩, ?_⟩
    intro i
    fin_cases i <;> simp [ht, h]
  · refine ⟨1, ⟨pos_of_ne_zero hz, ht⟩, ?_⟩
    intro i
    fin_cases i <;> simp [hz, ht.ne, h]

/-- Every real number lies in exactly one of Mahler's classes, ordered A, S, T, U. -/
theorem existsUnique_mahlerClass (ξ : ℝ) :
    ∃! i : Fin 4, ![IsANumber ξ, IsSNumber ξ, IsTNumber ξ, IsUNumber ξ] i := by
  simpa only [isANumber_iff_mahlerInvariant_eq_zero, isSNumber_iff, isTNumber_iff,
    isUNumber_iff, not_exists] using
    existsUnique_class (mahlerInvariant ξ) (IsUNumber ξ) IsUNumber.mahlerInvariant_eq_top

/-- Every real number lies in exactly one of Koksma's classes, ordered A*, S*, T*, U*. -/
theorem existsUnique_koksmaClass (ξ : ℝ) :
    ∃! i : Fin 4, ![IsAStarNumber ξ, IsSStarNumber ξ, IsTStarNumber ξ, IsUStarNumber ξ] i := by
  simpa only [isAStarNumber_iff, isSStarNumber_iff, isTStarNumber_iff, isUStarNumber_iff,
    not_exists] using
    existsUnique_class (koksmaInvariant ξ) (IsUStarNumber ξ) IsUStarNumber.koksmaInvariant_eq_top

end TauCeti
